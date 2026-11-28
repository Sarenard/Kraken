use std::{
    cmp::Reverse,
    io::{self, Write},
};

use crate::error::{Error, GoalDiagnostic, Result};
use crate::kernel::{
    Context, Expr, InductiveType, Term, alpha, application_spine, apply, check_is_type,
    display_term, reduce, register_definition, register_inductive, register_theorem, replace,
    variable_names,
};
use crate::syntax::{Statement, Tactic};

use super::resolve::resolve;
use super::tactic::{ProofGoal, first_goal, handle_tactic, open_goals};

#[derive(serde::Serialize)]
pub(crate) struct ProofState {
    theorem: String,
    goals: Vec<GoalDiagnostic>,
}

pub(crate) fn check_file(
    statements: Vec<Statement>,
    out: &mut impl Write,
    show_witnesses: bool,
) -> Result<()> {
    elaborate_file(statements, out, show_witnesses, false).map(|_| ())
}

pub(crate) fn proof_state(statements: Vec<Statement>) -> Result<Option<ProofState>> {
    elaborate_file(statements, &mut io::sink(), false, true)
}

fn elaborate_file(
    statements: Vec<Statement>,
    out: &mut impl Write,
    show_witnesses: bool,
    prefix: bool,
) -> Result<Option<ProofState>> {
    let mut statements = statements.into_iter();
    let mut ctx = Context::default();

    while let Some(statement) = statements.next() {
        match statement {
            Statement::Theorem(name, ty) => {
                let (tactics, complete) = match statements.next() {
                    Some(Statement::Proof { tactics, complete }) => (tactics, complete),
                    None if prefix => {
                        check_is_type(&ctx, &resolve(&ctx, &ty, None))?;
                        return Ok(None);
                    }
                    _ => return Err(Error::failure("Theorem without proof attached")),
                };
                let ty = resolve(&ctx, &ty, None);
                check_is_type(&ctx, &ty)?;
                let witness = elaborate_proof(&ctx, &ty, &tactics)?;
                let goals = open_goals(&ctx, &witness);
                if !complete {
                    return Ok(Some(ProofState {
                        theorem: name,
                        goals: goals.iter().map(goal_diagnostic).collect(),
                    }));
                }
                if !goals.is_empty() {
                    return Err(Error::UnsolvedGoals {
                        theorem: name,
                        goals: goals.iter().map(goal_diagnostic).collect(),
                    });
                }
                register_theorem(&mut ctx, name.clone(), ty, &witness)?;
                writeln!(out, "ok     {name}")?;
                if show_witnesses {
                    let witness = reduce(&ctx, witness)?;
                    writeln!(out, "  {}", display_term(&witness, ctx.inductives()))?;
                }
            }
            Statement::Proof { .. } => {
                return Err(Error::failure("Proof without theorem attached"));
            }
            Statement::Inductive(inductive) => {
                let name = inductive.name;
                let arity = resolve(&ctx, &inductive.arity, None);
                let constructors = inductive
                    .constructors
                    .into_iter()
                    .map(|(ctor, ty)| (ctor, resolve(&ctx, &ty, Some(&name))))
                    .collect();
                let inductive = InductiveType {
                    name,
                    arity,
                    constructors,
                };
                register_inductive(&mut ctx, inductive)?;
            }
            Statement::Definition(name, ty, value) => {
                let ty = resolve(&ctx, &ty, None);
                let value = resolve(&ctx, &value, None);
                register_definition(&mut ctx, name, ty, value)?;
            }
        }
    }

    Ok(None)
}

fn elaborate_proof(ctx: &Context, theorem: &Expr, tactics: &[Tactic]) -> Result<Expr> {
    let mut witness: Expr = Term::Goal(0, theorem.clone()).into();
    let mut next_id = 1;
    for tactic in tactics {
        let goal = first_goal(ctx, &witness)
            .ok_or_else(|| Error::failure("Tactic when no goal remaining"))?;
        witness = handle_tactic(&goal, &witness, tactic, &mut next_id)?;
    }
    Ok(witness)
}

fn goal_diagnostic(goal: &ProofGoal) -> GoalDiagnostic {
    let ctx = &goal.context;
    let aliases = recursor_aliases(ctx);
    let display = |ty: &Expr| {
        // Contract applications of induction motives while preserving named
        // definitions. Limit reduction so the diagnostic can still be printed.
        let ty = contract_lambdas(ty, &mut 256);
        let names = variable_names(&ty);
        let ty = refold_recursors(&ty, &aliases, &names);
        display_term(&ty, ctx.inductives())
    };
    GoalDiagnostic {
        hypotheses: goal
            .context
            .locals()
            .iter()
            .map(|(name, ty)| (name.clone(), display(ty)))
            .collect(),
        conclusion: display(&goal.ty),
    }
}

struct RecursorAlias<'a> {
    name: &'a str,
    id: usize,
    prefix: Vec<Expr>,
}

fn recursor_aliases(ctx: &Context) -> Vec<RecursorAlias<'_>> {
    let mut aliases: Vec<_> = ctx
        .definitions()
        .filter(|(name, _)| ctx.local_type(name).is_none())
        .filter_map(|(name, value)| {
            let (head, prefix) = application_spine(value);
            let Term::Global(recursor) = head.as_ref() else {
                return None;
            };
            let Term::Recursor(id, args) = ctx.value(recursor)?.as_ref() else {
                return None;
            };
            (args.is_empty() && !prefix.is_empty()).then_some(RecursorAlias {
                name,
                id: *id,
                prefix,
            })
        })
        .collect();
    aliases.sort_by_key(|alias| Reverse(alias.prefix.len()));
    aliases
}

fn refold_recursors(term: &Expr, aliases: &[RecursorAlias<'_>], names: &[&str]) -> Expr {
    if let Term::Recursor(id, args) = term.as_ref() {
        // A recursive call keeps the original motive and constructor branches.
        for alias in aliases {
            if alias.id == *id
                && !names.contains(&alias.name)
                && args.len() >= alias.prefix.len()
                && alias.prefix.iter().zip(args).all(|(a, b)| alpha(a, b))
            {
                return apply(
                    Term::Global(alias.name.to_owned()).into(),
                    args[alias.prefix.len()..]
                        .iter()
                        .map(|arg| refold_recursors(arg, aliases, names)),
                );
            }
        }
    }
    term.map_children(|child| refold_recursors(child, aliases, names))
}

fn contract_lambdas(term: &Expr, remaining: &mut usize) -> Expr {
    if *remaining == 0 || matches!(term.as_ref(), Term::Goal(..)) {
        return term.clone();
    }
    if let Term::App(function, argument) = term.as_ref() {
        let function = contract_lambdas(function, remaining);
        if let Term::Func(name, _, body) = function.as_ref()
            && *remaining > 0
        {
            *remaining -= 1;
            return contract_lambdas(&replace(body, name, argument), remaining);
        }
        return Term::app(function, contract_lambdas(argument, remaining));
    }
    term.map_children(|child| contract_lambdas(child, remaining))
}

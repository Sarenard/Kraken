use std::io::Write;

use crate::error::{Error, Result};
use crate::kernel::{
    Context, Expr, InductiveType, Term, check_is_type, display_term, reduce, register_definition,
    register_inductive, register_theorem,
};
use crate::syntax::{Statement, Tactic};

use super::resolve::resolve;
use super::tactic::{first_goal, handle_tactic};

pub(crate) fn check_file(statements: Vec<Statement>, out: &mut impl Write) -> Result<()> {
    let mut statements = statements.into_iter();
    let mut ctx = Context::default();

    while let Some(statement) = statements.next() {
        match statement {
            Statement::Theorem(name, ty) => {
                let Some(Statement::Proof(proof)) = statements.next() else {
                    return Err(Error::failure("Theorem without proof attached"));
                };
                let ty = resolve(&ctx, &ty, None);
                check_is_type(&ctx, &ty)?;
                let witness = elaborate_proof(&ctx, &ty, &proof)?;
                register_theorem(&mut ctx, name, ty, &witness)?;
                let witness = reduce(&ctx, witness)?;
                writeln!(out, "Witness of the proof :")?;
                writeln!(out, "{}", display_term(&witness, ctx.inductives()))?;
                writeln!(out, "Typechecking...")?;
                writeln!(out, "Typechecking was a success !!")?;
            }
            Statement::Proof(_) => return Err(Error::failure("Proof without theorem attached")),
            Statement::Inductive(inductive) => {
                let name = inductive.name;
                let arity = resolve(&ctx, &inductive.arity, None);
                let constructors = inductive
                    .constructors
                    .into_iter()
                    .map(|(ctor, ty)| (ctor, resolve(&ctx, &ty, Some(&name))))
                    .collect();
                let inductive = InductiveType {
                    name: name.clone(),
                    arity,
                    constructors,
                };
                let recursor = register_inductive(&mut ctx, inductive)?;
                writeln!(out, "Recursor for {name} :")?;
                writeln!(out, "{recursor}")?;
            }
            Statement::Definition(name, ty, value) => {
                let ty = resolve(&ctx, &ty, None);
                let value = resolve(&ctx, &value, None);
                let inferred =
                    register_definition(&mut ctx, name.clone(), ty.clone(), value.clone())?;

                writeln!(out, "DEFINITION !")?;
                writeln!(out, "{name}")?;
                writeln!(out, "{}", display_term(&ty, ctx.inductives()))?;
                writeln!(out, "{}", display_term(&value, ctx.inductives()))?;
                writeln!(out, "{}", display_term(&inferred, ctx.inductives()))?;
            }
        }
    }

    Ok(())
}

fn elaborate_proof(ctx: &Context, theorem: &Expr, tactics: &[Tactic]) -> Result<Expr> {
    let mut witness: Expr = Term::Goal(0, theorem.clone()).into();
    let mut next_id = 1;
    for tactic in tactics {
        let goal = first_goal(ctx, &witness)
            .ok_or_else(|| Error::failure("Tactic when no goal remaining"))?;
        witness = handle_tactic(&goal, &witness, tactic, &mut next_id)?;
    }
    if first_goal(ctx, &witness).is_some() {
        return Err(Error::UnexpectedGoal);
    }
    Ok(witness)
}

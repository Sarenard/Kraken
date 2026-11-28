use std::{collections::HashSet, ops::ControlFlow};

use crate::error::{Error, Result};
use crate::kernel::{
    Context, Expr, Term, apply, beta_step, check_is_type, equiv, fresh_name, reduce, replace,
    typecheck, variable_names, whnf,
};
use crate::syntax::Tactic;

use super::induction::induction_tactic;
use super::resolve::resolve;
use super::rewrite::rewrite_tactic;
use super::unification::Substitution;

use Term::*;

pub struct ProofGoal {
    pub id: usize,
    pub context: Context,
    pub ty: Expr,
}

pub fn first_goal(ctx: &Context, term: &Term) -> Option<ProofGoal> {
    match visit_goals(ctx, term, &mut HashSet::new(), &mut ControlFlow::Break) {
        ControlFlow::Break(goal) => Some(goal),
        ControlFlow::Continue(()) => None,
    }
}

pub(super) fn open_goals(ctx: &Context, term: &Term) -> Vec<ProofGoal> {
    let mut goals = Vec::new();
    let _: ControlFlow<()> = visit_goals(ctx, term, &mut HashSet::new(), &mut |goal| {
        goals.push(goal);
        ControlFlow::Continue(())
    });
    goals
}

fn visit_goals<B>(
    ctx: &Context,
    term: &Term,
    seen: &mut HashSet<usize>,
    visit: &mut impl FnMut(ProofGoal) -> ControlFlow<B>,
) -> ControlFlow<B> {
    match term {
        Goal(id, ty) if seen.insert(*id) => {
            visit_goals(ctx, ty, seen, visit)?;
            visit(ProofGoal {
                id: *id,
                context: ctx.clone(),
                ty: ty.clone(),
            })
        }
        Goal(..) => ControlFlow::Continue(()),
        Pi(name, a, b) | Func(name, a, b) => {
            visit_goals(ctx, a, seen, visit)?;
            if name == "_" {
                visit_goals(ctx, b, seen, visit)
            } else {
                visit_goals(&ctx.bind(name, a), b, seen, visit)
            }
        }
        _ => {
            for child in term.children() {
                visit_goals(ctx, child, seen, visit)?;
            }
            ControlFlow::Continue(())
        }
    }
}

pub(super) fn hole(ty: Expr, next_id: &mut usize) -> Expr {
    let id = *next_id;
    *next_id += 1;
    Goal(id, ty).into()
}

pub fn handle_tactic(
    goal: &ProofGoal,
    term: &Expr,
    tactic: &Tactic,
    next_id: &mut usize,
) -> Result<Expr> {
    let replacement = elaborate_tactic(goal, tactic, next_id)?;
    Ok(replace_goal(term, goal.id, &replacement))
}

fn elaborate_tactic(goal: &ProofGoal, tactic: &Tactic, next_id: &mut usize) -> Result<Expr> {
    let ctx = &goal.context;
    let ty = &goal.ty;
    let next = match tactic {
        Tactic::Intro(name) => {
            if ctx.local_type(name).is_some() {
                return Err(Error::failure(format!(
                    "Cannot intro here, variable {name} already taken"
                )));
            }
            let head = whnf(ctx, ty.clone())?;
            let Pi(binder, a, b) = head.as_ref() else {
                return Err(Error::failure("intro requires a function type"));
            };
            let body = replace(b, binder, &Term::var(name));
            Func(name.clone(), a.clone(), hole(body, next_id)).into()
        }
        Tactic::Trivial => {
            for (hypothesis, hyp_ty) in ctx.hypotheses() {
                if equiv(ctx, hyp_ty, ty)? {
                    return Ok(hypothesis);
                }
            }
            return Err(Error::failure(
                "trivial found no hypothesis for the current goal",
            ));
        }
        Tactic::Exact(witness) => {
            let witness = resolve(ctx, witness, None);
            typecheck(ctx, &witness, ty)?;
            witness
        }
        Tactic::Apply(name) => {
            let fun_ty = ctx
                .lookup(name)
                .ok_or_else(|| Error::UnknownHypothesis(name.to_owned()))?;
            apply_tactic(ctx, name, fun_ty.clone(), ty, next_id)?
                .ok_or_else(|| Error::failure(format!("Cannot apply {name} to the current goal")))?
        }
        Tactic::Cut(assumption) => {
            let assumption = resolve(ctx, assumption, None);
            check_is_type(ctx, &assumption)?;
            Term::app(
                hole(Term::pi("_", assumption.clone(), ty.clone()), next_id),
                hole(assumption, next_id),
            )
        }
        Tactic::Simpl => Goal(goal.id, reduce(ctx, ty.clone())?).into(),
        Tactic::Step => Goal(goal.id, beta_step(ctx, ty)?.unwrap_or_else(|| ty.clone())).into(),
        Tactic::Induction(name) => induction_tactic(ctx, name, ty, next_id)?,
        Tactic::Rewrite(name, lemma) => rewrite_tactic(ctx, name, lemma, ty, next_id)?,
    };
    Ok(next)
}

fn replace_goal(term: &Expr, wanted: usize, replacement: &Expr) -> Expr {
    if matches!(term.as_ref(), Goal(id, _) if *id == wanted) {
        replacement.clone()
    } else {
        term.map_children(|child| replace_goal(child, wanted, replacement))
    }
}

fn apply_tactic(
    ctx: &Context,
    name: &str,
    mut ty: Expr,
    goal: &Expr,
    next_id: &mut usize,
) -> Result<Option<Expr>> {
    let mut subst = Substitution::default();
    let mut meta_types = Vec::new();
    while !subst.unify(ctx, &ty, goal)? {
        ty = whnf(ctx, ty)?;
        let Pi(binder, domain, body) = ty.as_ref() else {
            return Ok(None);
        };
        let meta = Mvar(meta_types.len()).into();
        meta_types.push(domain.clone());
        ty = replace(body, binder, &meta);
    }

    let mut arguments = ApplyArguments {
        ctx,
        solutions: &subst,
        types: &meta_types,
        holes: vec![None; meta_types.len()],
        pending: Vec::new(),
        next_id,
    };
    let args = (0..meta_types.len())
        .map(|id| arguments.materialize(&Mvar(id).into()))
        .collect::<Result<Vec<_>>>()?;
    Ok(Some(apply(ctx.reference(name), args)))
}

struct ApplyArguments<'a> {
    ctx: &'a Context,
    solutions: &'a Substitution,
    types: &'a [Expr],
    holes: Vec<Option<Expr>>,
    pending: Vec<usize>,
    next_id: &'a mut usize,
}

impl ApplyArguments<'_> {
    fn materialize(&mut self, term: &Expr) -> Result<Expr> {
        self.fill(&self.solutions.apply(term))
    }

    fn fill(&mut self, term: &Expr) -> Result<Expr> {
        if let Pi(name, domain, body) | Func(name, domain, body) = term.as_ref()
            && self.ctx.local_type(name).is_some()
        {
            // The same hole can occur beneath a binder in a later argument's
            // type. A solution from the application site keeps its scope.
            let mut taken = variable_names(body);
            taken.extend(self.ctx.names());
            let fresh = fresh_name(name, &taken);
            let body = replace(body, name, &Term::var(&fresh));
            let domain = self.fill(domain)?;
            let body = self.fill(&body)?;
            return Ok(if matches!(term.as_ref(), Pi(..)) {
                Pi(fresh, domain, body).into()
            } else {
                Func(fresh, domain, body).into()
            });
        }

        let Mvar(id) = term.as_ref() else {
            return term.try_map_children(|child| self.fill(child));
        };
        if self.pending.contains(id) {
            return Err(Error::failure(
                "Circular dependency between apply arguments",
            ));
        }
        if let Some(Some(goal)) = self.holes.get(*id) {
            return Ok(goal.clone());
        }
        let ty = self
            .types
            .get(*id)
            .ok_or_else(|| Error::failure(format!("Unknown metavariable ?{id}")))?;
        self.pending.push(*id);
        let ty = self.materialize(ty)?;
        self.pending.pop();
        let goal = hole(ty, self.next_id);
        self.holes[*id] = Some(goal.clone());
        Ok(goal)
    }
}

use crate::error::{Error, Result};
use crate::kernel::{
    Context, Expr, Term, application_spine, apply, equiv, free_and_bound, fresh_name, infer,
    replace, typecheck, variable_names, whnf,
};

use super::{abstraction::abstract_terms, tactic::hole, unification::Substitution};

use Term::*;

pub(super) fn rewrite_tactic(
    ctx: &Context,
    name: &str,
    lemma: &str,
    goal: &Expr,
    next_id: &mut usize,
) -> Result<Expr> {
    let proof_ty = ctx
        .lookup(name)
        .ok_or_else(|| Error::UnknownHypothesis(name.to_owned()))?;
    let proof_ty = whnf(ctx, proof_ty.clone())?;
    let Some((id, lhs, rhs)) = relation_endpoints(&proof_ty) else {
        return Err(Error::failure(format!(
            "{name} is not a proof of an inductive relation with two endpoints"
        )));
    };
    let lemma_ty = ctx
        .lookup(lemma)
        .ok_or_else(|| Error::UnknownHypothesis(lemma.to_owned()))?;
    let signature = Transport::check(ctx, id, lemma, lemma_ty)?;
    let parameters = signature.arguments(ctx, &proof_ty, lemma, name)?;

    let taken: Vec<_> = ctx.names().chain(variable_names(goal)).collect();
    let binder = fresh_name("rewrite", &taken);
    let patterns = [(lhs.clone(), Term::var(&binder))];
    let body = abstract_terms(goal, &patterns, |a, b| equiv(ctx, a, b))?;
    if body == *goal {
        return Err(Error::failure(format!(
            "No occurrence of the left endpoint of {name} in the goal"
        )));
    }

    let new_goal = replace(&body, &binder, &rhs);
    let motive = Func(binder, infer(ctx, &lhs)?, body).into();
    let partial = apply(
        ctx.reference(lemma),
        parameters.into_iter().chain([ctx.reference(name), motive]),
    );
    let expected = Term::pi("_", new_goal.clone(), goal.clone());
    match typecheck(ctx, &partial, &expected) {
        Ok(()) => Ok(Term::app(partial, hole(new_goal, next_id))),
        Err(Error::Type) => Err(Error::failure(format!(
            "Rewriting with {name} does not yield a well-typed transport for the goal"
        ))),
        Err(error) => Err(error),
    }
}

struct Transport {
    premise: Expr,
    parameter_count: usize,
}

impl Transport {
    fn check(ctx: &Context, id: usize, lemma: &str, ty: &Expr) -> Result<Self> {
        let mut scope = ctx.clone();
        let mut tail = ty.clone();
        let mut parameters = Vec::new();
        loop {
            tail = whnf(&scope, tail)?;
            let Pi(name, domain, body) = tail.as_ref() else {
                break;
            };
            let taken: Vec<_> = scope.names().chain(variable_names(&tail)).collect();
            let fresh = fresh_name("transport", &taken);
            let body = replace(body, name, &Term::var(&fresh));
            let premise = whnf(&scope, domain.clone())?;
            let extended = scope.bind(&fresh, domain);
            if let Some((family, lhs, rhs)) = relation_endpoints(&premise)
                && family == id
                && is_transport(&extended, &body, lhs, rhs)?
            {
                let free = free_and_bound(&premise).0;
                if parameters
                    .iter()
                    .all(|name: &String| free.contains(&name.as_str()))
                {
                    let premise = parameters
                        .iter()
                        .enumerate()
                        .fold(premise, |premise, (index, name)| {
                            replace(&premise, name, &Mvar(index).into())
                        });
                    return Ok(Self {
                        premise,
                        parameter_count: parameters.len(),
                    });
                }
            }
            parameters.push(fresh);
            scope = extended;
            tail = body;
        }
        let relation = &ctx.inductive(id)?.name;
        Err(Error::failure(format!(
            "{lemma} is not a rewrite transport for {relation}; expected P rhs -> P lhs with parameters inferred from the relation proof"
        )))
    }

    fn arguments(
        &self,
        ctx: &Context,
        proof_ty: &Expr,
        lemma: &str,
        name: &str,
    ) -> Result<Vec<Expr>> {
        let mut substitution = Substitution::default();
        if !substitution.unify(ctx, &self.premise, proof_ty)? {
            return Err(Error::failure(format!(
                "Transport {lemma} does not match {name}"
            )));
        }
        Ok((0..self.parameter_count)
            .map(|index| substitution.apply(&Mvar(index).into()))
            .collect())
    }
}

fn relation_endpoints(ty: &Expr) -> Option<(usize, Expr, Expr)> {
    let (head, mut args) = application_spine(ty);
    let Inductive(id) = *head.as_ref() else {
        return None;
    };
    let rhs = args.pop()?;
    let lhs = args.pop()?;
    Some((id, lhs, rhs))
}

fn is_transport(ctx: &Context, tail: &Expr, lhs: Expr, rhs: Expr) -> Result<bool> {
    let carrier = infer(ctx, &lhs)?;
    if !equiv(ctx, &carrier, &infer(ctx, &rhs)?)? {
        return Ok(false);
    }
    let taken: Vec<_> = ctx.names().chain(variable_names(tail)).collect();
    let predicate = fresh_name("P", &taken);
    let p = Term::var(&predicate);
    let expected = Term::pi(
        predicate,
        Term::pi("_", carrier, Type.into()),
        Term::pi("_", Term::app(p.clone(), rhs), Term::app(p, lhs)),
    );
    equiv(ctx, tail, &expected)
}

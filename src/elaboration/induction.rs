use crate::error::{Error, Result};
use crate::kernel::{
    Binding, Context, Expr, Term, alpha, application_spine, apply, free_and_bound, fresh_name,
    replace, typecheck, variable_names, whnf,
};

use super::tactic::hole;

use Term::*;

pub(super) fn induction_tactic(
    ctx: &Context,
    name: &str,
    goal: &Expr,
    next_id: &mut usize,
) -> Result<Expr> {
    let ty = ctx
        .lookup(name)
        .ok_or_else(|| Error::UnknownHypothesis(name.to_owned()))?;
    let ty = whnf(ctx, ty.clone())?;
    let (head, indices) = application_spine(&ty);
    let Inductive(id) = *head.as_ref() else {
        return Err(Error::failure(format!(
            "{name} does not have an inductive type"
        )));
    };

    let subject = ctx.reference(name);
    let Pi(predicate, motive_ty, cases) = ctx.recursor_type(id)?.as_ref() else {
        return Err(Error::failure("Malformed induction recursor"));
    };
    let (motive, generalized) = induction_motive(ctx, goal, motive_ty, &indices, &subject)
        .map_err(|error| match error {
            Error::Type => Error::failure(format!(
                "Cannot generalize the goal for induction on {name}"
            )),
            error => error,
        })?;

    let mut cases = replace(cases, predicate, &motive);
    let mut args = vec![motive];
    for _ in &ctx.inductive(id)?.constructors {
        let Pi(_, case_ty, rest) = cases.as_ref() else {
            return Err(Error::failure("Malformed induction recursor"));
        };
        args.push(hole(case_ty.clone(), next_id));
        cases = rest.clone();
    }
    args.extend(indices);
    args.push(subject);
    Ok(apply(Recursor(id, args).into(), generalized))
}

fn induction_motive(
    ctx: &Context,
    goal: &Expr,
    motive_ty: &Expr,
    indices: &[Expr],
    subject: &Expr,
) -> Result<(Expr, Vec<Expr>)> {
    let mut taken: Vec<_> = ctx
        .names()
        .chain(variable_names(goal))
        .chain(variable_names(motive_ty))
        .chain(ctx.locals().iter().flat_map(|(_, ty)| variable_names(ty)))
        .chain(indices.iter().flat_map(|index| variable_names(index)))
        .map(str::to_owned)
        .collect();
    let mut binders = Vec::new();
    let mut ty = motive_ty.clone();
    for _ in 0..=indices.len() {
        let Pi(name, domain, body) = ty.as_ref() else {
            return Err(Error::failure("Malformed induction motive"));
        };
        let fresh = fresh_binder("ind", &mut taken);
        binders.push((fresh.clone(), domain.clone()));
        ty = replace(body, name, &Term::var(fresh));
    }
    let (subject_binder, index_binders) = binders.split_last().expect("motive binds the subject");
    let subject_pattern = (subject.clone(), Term::var(&subject_binder.0));

    let mut index_patterns = Vec::new();
    let mut variable_patterns = Vec::new();
    for (index, (name, _)) in indices.iter().zip(index_binders) {
        let var = Term::var(name);
        let pattern = (index.clone(), var.clone());
        if matches!(index.as_ref(), Var(_)) {
            variable_patterns.push(pattern.clone());
        }
        index_patterns.push(pattern);
        let head = whnf(ctx, index.clone())?;
        if head != *index {
            index_patterns.push((head, var));
        }
    }

    // Prefer keeping fixed indices in the goal. Dependent goals may need to
    // abstract those indices too, or keep all indices fixed to typecheck.
    for patterns in [&variable_patterns[..], &index_patterns[..], &[]] {
        let patterns = [std::slice::from_ref(&subject_pattern), patterns].concat();
        let (body, generalized) = generalize(ctx.locals(), goal, patterns, taken.clone());
        let motive = binders.iter().rev().fold(body, |body, (name, domain)| {
            Func(name.clone(), domain.clone(), body).into()
        });
        match typecheck(ctx, &motive, motive_ty) {
            Ok(()) => return Ok((motive, generalized)),
            Err(Error::Type) => continue,
            Err(error) => return Err(error),
        }
    }
    Err(Error::Type)
}

fn fresh_binder(prefix: &str, taken: &mut Vec<String>) -> String {
    let fresh = fresh_name(
        prefix,
        &taken.iter().map(String::as_str).collect::<Vec<_>>(),
    );
    taken.push(fresh.clone());
    fresh
}

fn generalize(
    locals: &[Binding],
    goal: &Expr,
    mut patterns: Vec<(Expr, Expr)>,
    mut taken: Vec<String>,
) -> (Expr, Vec<Expr>) {
    let mut dependent = Vec::new();
    for (name, ty) in locals {
        let var = Term::var(name);
        if name == "_" || patterns.iter().any(|(original, _)| *original == var) {
            continue;
        }
        let abstracted = abstract_terms(ty, &patterns, &mut Vec::new());
        if abstracted != *ty {
            let fresh = fresh_binder(name, &mut taken);
            patterns.push((var.clone(), Term::var(&fresh)));
            dependent.push((var, fresh, abstracted));
        }
    }

    let body = abstract_terms(goal, &patterns, &mut Vec::new());
    let body = dependent.iter().rev().fold(body, |body, (_, name, ty)| {
        Term::pi(name.clone(), ty.clone(), body)
    });
    let arguments = dependent
        .into_iter()
        .map(|(original, _, _)| original)
        .collect();
    (body, arguments)
}

fn abstract_terms(term: &Expr, patterns: &[(Expr, Expr)], bound: &mut Vec<String>) -> Expr {
    for (original, var) in patterns {
        if alpha(term, original)
            && free_and_bound(original)
                .0
                .iter()
                .all(|name| !bound.iter().any(|binder| binder == name))
        {
            return var.clone();
        }
    }
    if let Pi(name, domain, body) | Func(name, domain, body) = term.as_ref() {
        let domain = abstract_terms(domain, patterns, bound);
        bound.push(name.clone());
        let body = abstract_terms(body, patterns, bound);
        bound.pop();
        return if matches!(term.as_ref(), Pi(..)) {
            Pi(name.clone(), domain, body).into()
        } else {
            Func(name.clone(), domain, body).into()
        };
    }
    term.map_children(|child| abstract_terms(child, patterns, bound))
}

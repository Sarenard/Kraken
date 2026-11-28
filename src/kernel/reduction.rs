use super::context::Context;
use super::inductive::{args as binder_args, recursive_argument};
use super::term::{Expr, Term, alpha, apply, count_pis, fresh_name, replace, variable_names};
use crate::error::{Error, Result};

use Term::*;

fn step_arguments(ctx: &Context, args: &[Expr]) -> Result<Option<Vec<Expr>>> {
    for (index, arg) in args.iter().enumerate() {
        if let Some(next) = beta_step(ctx, arg)? {
            let mut args = args.to_vec();
            args[index] = next;
            return Ok(Some(args));
        }
    }
    Ok(None)
}

fn recursor_step(ctx: &Context, id: usize, args: &[Expr]) -> Result<Option<Expr>> {
    if args.len() != count_pis(ctx.recursor_type(id)?) {
        return Ok(None);
    }

    let inductive = ctx.inductive(id)?;
    let prefix_count = 1 + inductive.constructors.len();
    let Some((scrutinee, _)) = args.split_last() else {
        return Err(Error::failure("Malformed recursor application"));
    };
    let scrutinee = whnf(ctx, scrutinee.clone())?;
    let Constructor(ind, ctor, constructor_args) = scrutinee.as_ref() else {
        return Ok(None);
    };
    if *ind != id {
        return Ok(None);
    }

    let (_, ctor_ty) = ctx.constructor(id, *ctor)?;
    if constructor_args.len() != count_pis(ctor_ty) {
        return Ok(None);
    }
    let prefix = args
        .get(..prefix_count)
        .ok_or_else(|| Error::failure("Malformed recursor application"))?;
    let branch = prefix[*ctor + 1].clone();
    let mut ty = ctor_ty.clone();
    let mut calls = Vec::new();
    for arg in constructor_args {
        let Pi(name, arg_ty, body) = ty.as_ref() else {
            return Err(Error::failure("Malformed constructor type"));
        };
        let mut used: Vec<_> = variable_names(arg_ty)
            .into_iter()
            .chain(variable_names(arg))
            .chain(prefix.iter().flat_map(|term| variable_names(term)))
            .chain(ctx.names())
            .map(str::to_owned)
            .collect();
        if let Some((binders, indices)) = recursive_argument(&inductive.name, arg_ty, &mut used) {
            let instance = apply(arg.clone(), binder_args(&binders));
            let args = prefix
                .iter()
                .cloned()
                .chain(indices)
                .chain([instance])
                .collect();
            let call = binders
                .into_iter()
                .rev()
                .fold(Recursor(id, args).into(), |body, (name, ty)| {
                    Func(name, ty, body).into()
                });
            calls.push(call);
        }
        ty = replace(body, name, arg);
    }

    Ok(Some(apply(
        branch,
        constructor_args.iter().cloned().chain(calls),
    )))
}

fn apply_head(ctx: &Context, head: &Term, arg: &Expr) -> Result<Option<Expr>> {
    match head {
        Func(name, _, body) => Ok(Some(replace(body, name, arg))),
        Recursor(id, args) if args.len() < count_pis(ctx.recursor_type(*id)?) => {
            let mut args = args.clone();
            args.push(arg.clone());
            Ok(Some(Recursor(*id, args).into()))
        }
        Constructor(id, ctor, args) if args.len() < count_pis(&ctx.constructor(*id, *ctor)?.1) => {
            let mut args = args.clone();
            args.push(arg.clone());
            Ok(Some(Constructor(*id, *ctor, args).into()))
        }
        _ => Ok(None),
    }
}

pub fn beta_step(ctx: &Context, term: &Expr) -> Result<Option<Expr>> {
    fn step_two(
        ctx: &Context,
        a: &Expr,
        b: &Expr,
        make: impl Fn(Expr, Expr) -> Term,
    ) -> Result<Option<Expr>> {
        if let Some(next) = beta_step(ctx, a)? {
            return Ok(Some(make(next, b.clone()).into()));
        }
        Ok(beta_step(ctx, b)?.map(|next| make(a.clone(), next).into()))
    }

    let next = match term.as_ref() {
        Global(name) => ctx.value(name).cloned(),
        Var(_) | Type | Mvar(_) | Inductive(_) => None,
        Recursor(id, args) => {
            if let Some(next) = recursor_step(ctx, *id, args)? {
                return Ok(Some(next));
            }
            step_arguments(ctx, args)?.map(|args| Recursor(*id, args).into())
        }
        Constructor(id, ctor, args) => {
            step_arguments(ctx, args)?.map(|args| Constructor(*id, *ctor, args).into())
        }
        Goal(id, ty) => beta_step(ctx, ty)?.map(|ty| Goal(*id, ty).into()),
        Pi(name, a, b) => return step_two(ctx, a, b, |a, b| Pi(name.clone(), a, b)),
        Func(name, a, b) => return step_two(ctx, a, b, |a, b| Func(name.clone(), a, b)),
        App(f, arg) => match apply_head(ctx, f, arg)? {
            Some(next) => Some(next),
            None => return step_two(ctx, f, arg, App),
        },
    };
    Ok(next)
}

pub fn reduce(ctx: &Context, mut term: Expr) -> Result<Expr> {
    while let Some(next) = beta_step(ctx, &term)? {
        term = next;
    }
    Ok(term)
}

pub fn whnf(ctx: &Context, mut term: Expr) -> Result<Expr> {
    loop {
        term = match term.as_ref() {
            Global(name) => match ctx.value(name) {
                Some(value) => value.clone(),
                None => return Ok(term),
            },
            App(f, arg) => {
                let f = whnf(ctx, f.clone())?;
                match apply_head(ctx, &f, arg)? {
                    Some(next) => next,
                    None => return Ok(Term::app(f, arg.clone())),
                }
            }
            Recursor(id, args) => match recursor_step(ctx, *id, args)? {
                Some(next) => next,
                None => return Ok(term),
            },
            _ => return Ok(term),
        };
    }
}

pub fn equiv(ctx: &Context, a: &Expr, b: &Expr) -> Result<bool> {
    let a = whnf(ctx, a.clone())?;
    let b = whnf(ctx, b.clone())?;
    if alpha(&a, &b) {
        return Ok(true);
    }

    let equal = match (a.as_ref(), b.as_ref()) {
        (Pi(x, a1, b1), Pi(y, a2, b2)) | (Func(x, a1, b1), Func(y, a2, b2)) => {
            equiv(ctx, a1, a2)? && {
                let mut taken = variable_names(&a);
                taken.extend(variable_names(&b));
                taken.extend(ctx.names());
                let var = Term::var(fresh_name(x, &taken));
                let b1 = replace(b1, x, &var);
                let b2 = replace(b2, y, &var);
                equiv(ctx, &b1, &b2)?
            }
        }
        (App(f1, t1), App(f2, t2)) => equiv(ctx, f1, f2)? && equiv(ctx, t1, t2)?,
        (Goal(i, a), Goal(j, b)) if i == j => equiv(ctx, a, b)?,
        (Recursor(i, args1), Recursor(j, args2)) if i == j && args1.len() == args2.len() => {
            return equiv_args(ctx, args1, args2);
        }
        (Constructor(i, c, args1), Constructor(j, d, args2))
            if i == j && c == d && args1.len() == args2.len() =>
        {
            return equiv_args(ctx, args1, args2);
        }
        _ => false,
    };
    Ok(equal)
}

fn equiv_args(ctx: &Context, args1: &[Expr], args2: &[Expr]) -> Result<bool> {
    for (a, b) in args1.iter().zip(args2) {
        if !equiv(ctx, a, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

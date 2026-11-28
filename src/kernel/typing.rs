use crate::error::{Error, Result};

use super::context::Context;
use super::reduction::{equiv, whnf};
use super::term::{Expr, Term, replace};

use Term::*;

pub(crate) fn register_definition(
    ctx: &mut Context,
    name: String,
    ty: Expr,
    value: Expr,
) -> Result<Expr> {
    check_is_type(ctx, &ty)?;
    let inferred = infer(ctx, &value)?;
    if !equiv(ctx, &inferred, &ty)? {
        return Err(Error::Type);
    }
    ctx.declare(name, ty, Some(value))?;
    Ok(inferred)
}

pub(crate) fn register_theorem(
    ctx: &mut Context,
    name: String,
    ty: Expr,
    witness: &Expr,
) -> Result<()> {
    check_is_type(ctx, &ty)?;
    typecheck(ctx, witness, &ty)?;
    ctx.declare(name, ty, None)
}

pub(crate) fn check_is_type(ctx: &Context, ty: &Expr) -> Result<()> {
    if matches!(whnf(ctx, infer(ctx, ty)?)?.as_ref(), Type) {
        Ok(())
    } else {
        Err(Error::Type)
    }
}

pub(crate) fn typecheck(ctx: &Context, term: &Expr, ty: &Expr) -> Result<()> {
    if equiv(ctx, &infer(ctx, term)?, ty)? {
        Ok(())
    } else {
        Err(Error::Type)
    }
}

pub(crate) fn infer(ctx: &Context, term: &Expr) -> Result<Expr> {
    // Inspect the term before reducing. Conversion may reduce types after
    // inference, but must not erase arguments or branches before checking them.
    let ty = match term.as_ref() {
        Var(name) => return lookup(ctx.local_type(name), name),
        Global(name) => return lookup(ctx.global_type(name), name),
        // The kernel uses a single universe with Type : Type.
        Type => Type,
        Mvar(id) => return Err(Error::failure(format!("Unresolved metavariable ?{id}"))),
        Goal(..) => return Err(Error::UnexpectedGoal),
        Pi(name, domain, body) => {
            check_is_type(ctx, domain)?;
            let (scope, _, body) = ctx.under_binder(name, domain, body);
            check_is_type(&scope, &body)?;
            Type
        }
        Func(name, domain, body) => {
            check_is_type(ctx, domain)?;
            let (scope, name, body) = ctx.under_binder(name, domain, body);
            let body_ty = infer(&scope, &body)?;
            Pi(name, domain.clone(), body_ty)
        }
        App(f, arg) => return infer_spine(ctx, infer(ctx, f)?, std::slice::from_ref(arg)),
        Inductive(id) => return Ok(ctx.inductive(*id)?.arity.clone()),
        Recursor(id, args) => return infer_spine(ctx, ctx.recursor_type(*id)?.clone(), args),
        Constructor(id, ctor, args) => {
            let (_, ty) = ctx.constructor(*id, *ctor)?;
            return infer_spine(ctx, ty.clone(), args);
        }
    };
    Ok(ty.into())
}

fn lookup(ty: Option<&Expr>, name: &str) -> Result<Expr> {
    ty.cloned().ok_or_else(|| Error::Unbound(name.to_owned()))
}

fn infer_spine(ctx: &Context, mut ty: Expr, args: &[Expr]) -> Result<Expr> {
    for arg in args {
        ty = whnf(ctx, ty)?;
        let Pi(name, domain, body) = ty.as_ref() else {
            return Err(Error::Type);
        };
        typecheck(ctx, arg, domain)?;
        ty = replace(body, name, arg);
    }
    Ok(ty)
}

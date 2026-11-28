use crate::error::{Error, Result};

use super::context::Context;
use super::term::{
    Binding, Expr, InductiveType, Term, application_spine, apply, fresh_name, replace,
    variable_names,
};
use super::typing::check_is_type;

use Term::*;

pub(crate) fn register_inductive(ctx: &mut Context, inductive: InductiveType) -> Result<Expr> {
    check_is_type(ctx, &inductive.arity)?;
    if !matches!(pi_body(&inductive.arity).as_ref(), Type) {
        return Err(Error::failure(
            "Arity of an inductive type must end in Type",
        ));
    }

    let mut extended = ctx.clone();
    let index = ctx.inductives().len();
    let name = &inductive.name;
    extended.declare(
        name.clone(),
        inductive.arity.clone(),
        Some(Inductive(index).into()),
    )?;
    extended.add_inductive(inductive.clone());

    for (_, ty) in &inductive.constructors {
        check_is_type(&extended, ty)?;
        if !is_constructor(name, ty) {
            return Err(Error::failure(format!("Malformed constructor in {name}")));
        }
    }

    for (ctor, (name, ty)) in inductive.constructors.iter().enumerate() {
        extended.declare(
            name.clone(),
            ty.clone(),
            Some(Constructor(index, ctor, Vec::new()).into()),
        )?;
    }

    let recursor = compute_recursor(&inductive);
    check_is_type(&extended, &recursor)?;
    extended.declare(
        format!("{name}_rec"),
        recursor.clone(),
        Some(Recursor(index, Vec::new()).into()),
    )?;
    *ctx = extended;
    Ok(recursor)
}

fn pi_body(mut term: &Expr) -> &Expr {
    while let Pi(_, _, body) = term.as_ref() {
        term = body;
    }
    term
}

fn occurs(name: &str, ty: &Term) -> bool {
    matches!(ty, Global(other) if name == other) || ty.children().any(|child| occurs(name, child))
}

fn is_instance(name: &str, ty: &Expr) -> bool {
    let (head, args) = application_spine(ty);
    matches!(head.as_ref(), Global(other) if name == other)
        && args.iter().all(|arg| !occurs(name, arg))
}

fn is_strict_positive(name: &str, ty: &Expr) -> bool {
    match ty.as_ref() {
        Pi(_, domain, body) => !occurs(name, domain) && is_strict_positive(name, body),
        _ => is_instance(name, ty),
    }
}

fn is_constructor(name: &str, ty: &Expr) -> bool {
    match ty.as_ref() {
        Pi(_, domain, body) => {
            (!occurs(name, domain) || is_strict_positive(name, domain))
                && is_constructor(name, body)
        }
        _ => is_instance(name, ty),
    }
}

fn compute_recursor(inductive: &InductiveType) -> Expr {
    let name = &inductive.name;
    let mut used = vec![name.clone()];
    used.extend(
        variable_names(&inductive.arity)
            .into_iter()
            .map(str::to_owned),
    );
    for (ctor, ty) in &inductive.constructors {
        used.push(ctor.clone());
        used.extend(variable_names(ty).into_iter().map(str::to_owned));
    }

    let predicate = new_name("P", &mut used);
    let (arity, _) = rename_binders(&mut used, &inductive.arity);
    let instance = apply(Global(name.clone()).into(), args(&arity));
    let value = new_name("x", &mut used);
    let result = apply(
        Term::var(&predicate),
        args(&arity).chain([Term::var(&value)]),
    );
    let conclusion = quantify(&arity, Term::pi(value, instance.clone(), result));
    let predicate_type = quantify(&arity, Term::pi("_", instance, Type.into()));

    let mut body = conclusion;
    for (ctor, signature) in inductive.constructors.iter().rev() {
        let (parameters, return_type) = rename_binders(&mut used, signature);
        let ctor_app = apply(Global(ctor.clone()).into(), args(&parameters));
        let result_args = application_spine(&return_type).1;
        let mut branch = apply(
            Term::var(&predicate),
            result_args.into_iter().chain([ctor_app]),
        );

        for (arg, ty) in parameters.iter().rev() {
            if let Some((binders, indices)) = recursive_argument(name, ty, &mut used) {
                let instance = apply(Term::var(arg), args(&binders));
                let hypothesis =
                    apply(Term::var(&predicate), indices.into_iter().chain([instance]));
                branch = Term::pi("_", quantify(&binders, hypothesis), branch);
            }
        }
        body = Term::pi("_", quantify(&parameters, branch), body);
    }

    Term::pi(predicate, predicate_type, body)
}

pub(super) fn recursive_argument(
    name: &str,
    ty: &Expr,
    used: &mut Vec<String>,
) -> Option<(Vec<Binding>, Vec<Expr>)> {
    if !is_instance(name, pi_body(ty)) {
        return None;
    }
    let (binders, result) = rename_binders(used, ty);
    Some((binders, application_spine(&result).1))
}

pub(super) fn args(binders: &[Binding]) -> impl Iterator<Item = Expr> {
    binders.iter().map(|(name, _)| Term::var(name))
}

fn quantify(binders: &[Binding], body: Expr) -> Expr {
    binders
        .iter()
        .rev()
        .fold(body, |body, (name, ty)| Term::pi(name, ty.clone(), body))
}

fn new_name(prefix: &str, used: &mut Vec<String>) -> String {
    let name = fresh_name(prefix, &used.iter().map(String::as_str).collect::<Vec<_>>());
    used.push(name.clone());
    name
}

fn rename_binders(used: &mut Vec<String>, term: &Expr) -> (Vec<Binding>, Expr) {
    let mut ty = term.clone();
    let mut binders = Vec::new();
    while let Pi(name, domain, body) = ty.as_ref() {
        let fresh = new_name("x", used);
        binders.push((fresh.clone(), domain.clone()));
        ty = replace(body, name, &Term::var(fresh));
    }
    (binders, ty)
}

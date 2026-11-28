use std::collections::HashMap;

use crate::error::Result;
use crate::kernel::{
    Context, Expr, Term, free_and_bound, fresh_name, replace, variable_names, whnf,
};
use Term::*;

#[derive(Clone, Default)]
pub struct Substitution(HashMap<usize, Expr>);

impl Substitution {
    pub fn apply(&self, term: &Expr) -> Expr {
        if self.0.is_empty() {
            return term.clone();
        }
        match term.as_ref() {
            Mvar(id) => self
                .0
                .get(id)
                .map_or_else(|| term.clone(), |value| self.apply(value)),
            Pi(name, ty, body) | Func(name, ty, body) => {
                let mut free = Vec::new();
                self.solution_variables(body, &mut free);
                let (name, body) = if free.iter().any(|var| var == name) {
                    let mut taken: Vec<_> = free.iter().map(String::as_str).collect();
                    taken.extend(variable_names(body));
                    let fresh = fresh_name(name, &taken);
                    let body = replace(body, name, &Term::var(&fresh));
                    (fresh, body)
                } else {
                    (name.clone(), body.clone())
                };
                let ty = self.apply(ty);
                let body = self.apply(&body);
                if matches!(term.as_ref(), Pi(..)) {
                    Pi(name, ty, body).into()
                } else {
                    Func(name, ty, body).into()
                }
            }
            _ => term.map_children(|child| self.apply(child)),
        }
    }

    fn solution_variables(&self, term: &Term, free: &mut Vec<String>) {
        if let Mvar(id) = term {
            if let Some(solution) = self.0.get(id) {
                free.extend(
                    free_and_bound(&self.apply(solution))
                        .0
                        .into_iter()
                        .map(str::to_owned),
                );
            }
        } else {
            for child in term.children() {
                self.solution_variables(child, free);
            }
        }
    }

    fn instantiate(&mut self, id: usize, term: &Expr) -> bool {
        let term = self.apply(term);
        if matches!(term.as_ref(), Mvar(other) if *other == id) {
            return true;
        }
        if occurs(id, &term) {
            return false;
        }
        self.0.insert(id, term);
        true
    }

    pub fn unify(&mut self, ctx: &Context, left: &Expr, right: &Expr) -> Result<bool> {
        let mut attempt = self.clone();
        if attempt.unify_terms(ctx, left, right)? {
            *self = attempt;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn unify_terms(&mut self, ctx: &Context, left: &Expr, right: &Expr) -> Result<bool> {
        let left = whnf(ctx, self.apply(left))?;
        let right = whnf(ctx, self.apply(right))?;
        let unified = match (left.as_ref(), right.as_ref()) {
            (Type, Type) => true,
            (Var(x), Var(y)) | (Global(x), Global(y)) => x == y,
            (Pi(x, t1, t2), Pi(y, u1, u2)) | (Func(x, t1, t2), Func(y, u1, u2)) => {
                let mut taken = variable_names(t1);
                taken.extend(variable_names(t2));
                taken.extend(variable_names(u1));
                taken.extend(variable_names(u2));
                taken.extend(ctx.names());
                taken.extend(self.0.values().flat_map(|value| variable_names(value)));
                let fresh = fresh_name("unif", &taken);
                let var = Term::var(&fresh);
                let t2 = replace(t2, x, &var);
                let u2 = replace(u2, y, &var);
                self.unify_terms(ctx, t1, u1)?
                    && self.unify_terms(&ctx.bind(&fresh, t1), &t2, &u2)?
                    && self.0.values().all(|value| {
                        !free_and_bound(&self.apply(value))
                            .0
                            .contains(&fresh.as_str())
                    })
            }
            (Mvar(i), Mvar(j)) if i == j => true,
            (Mvar(id), _) => self.instantiate(*id, &right),
            (_, Mvar(id)) => self.instantiate(*id, &left),
            (Inductive(i), Inductive(j)) => i == j,
            (Recursor(i, args1), Recursor(j, args2)) if i == j && args1.len() == args2.len() => {
                return self.unify_args(ctx, args1, args2);
            }
            (Constructor(i, c, args1), Constructor(j, d, args2))
                if i == j && c == d && args1.len() == args2.len() =>
            {
                return self.unify_args(ctx, args1, args2);
            }
            (Goal(i, a), Goal(j, b)) if i == j => return self.unify_terms(ctx, a, b),
            (App(a1, b1), App(a2, b2)) => {
                self.unify_terms(ctx, a1, a2)? && self.unify_terms(ctx, b1, b2)?
            }
            _ => false,
        };
        Ok(unified)
    }

    fn unify_args(&mut self, ctx: &Context, left: &[Expr], right: &[Expr]) -> Result<bool> {
        for (a, b) in left.iter().zip(right) {
            if !self.unify_terms(ctx, a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn occurs(id: usize, term: &Term) -> bool {
    match term {
        Mvar(other) => *other == id,
        _ => term.children().any(|child| occurs(id, child)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::apply;

    #[test]
    fn failed_unification_leaves_previous_solutions_intact() {
        let mut subst = Substitution::default();
        let ctx = Context::default();
        let first: Expr = Mvar(0).into();
        let second: Expr = Mvar(1).into();
        let value = Term::var("value");
        assert!(subst.unify(&ctx, &first, &value).unwrap());
        let left = Term::app(second.clone(), Term::var("x"));
        let right = Term::app(value.clone(), Term::var("y"));
        assert!(!subst.unify(&ctx, &left, &right).unwrap());
        assert_eq!(subst.apply(&first), value);
        assert_eq!(subst.apply(&second), second);
    }

    #[test]
    fn metavariable_solution_cannot_escape_a_binder() {
        let mut subst = Substitution::default();
        let meta: Expr = Mvar(0).into();
        let left = Term::pi("x", Type.into(), meta.clone());
        let right = Term::pi("y", Type.into(), Term::var("y"));
        assert!(!subst.unify(&Context::default(), &left, &right).unwrap());
        assert_eq!(subst.apply(&meta), meta);
    }

    #[test]
    fn applying_a_solution_preserves_its_free_variables() {
        let mut subst = Substitution::default();
        let meta: Expr = Mvar(0).into();
        let x = Term::var("x");
        assert!(subst.unify(&Context::default(), &meta, &x).unwrap());
        let term = Term::pi("x", Type.into(), meta);
        let result = subst.apply(&term);
        assert_eq!(result, Term::pi("x0", Type.into(), x));
    }

    #[test]
    fn unification_examples() {
        let ty: Expr = Type.into();
        let var = Term::var;
        let ctx = Context::default();
        let check = |left: Expr, right: Expr, expected| {
            let mut subst = Substitution::default();
            assert_eq!(subst.unify(&ctx, &left, &right).unwrap(), expected);
            subst
        };

        check(ty.clone(), ty.clone(), true);
        check(var("x"), var("y"), false);
        check(var("x"), var("x"), true);

        for bind in [Pi, Func] {
            let binder = |name: &str, body: Expr| bind(name.into(), ty.clone(), body).into();
            check(binder("x", var("x")), binder("y", var("y")), true);
            check(binder("x", ty.clone()), binder("y", ty.clone()), true);
            check(binder("x", var("x")), binder("y", var("z")), false);
        }

        let application = |args: &[&str]| apply(var("f"), args.iter().map(|arg| Term::var(*arg)));
        let left = application(&["x1", "x2", "x3"]);
        check(left.clone(), application(&["x1", "x2", "x4"]), false);
        check(left.clone(), application(&["x1", "x2", "x3"]), true);
        check(left, application(&["x1", "x2"]), false);

        let meta = |id| Mvar(id).into();
        let subst = check(meta(0), meta(1), true);
        assert_eq!(subst.apply(&meta(0)), meta(1));
        let fx = Term::app(var("f"), var("x"));
        let subst = check(meta(2), fx.clone(), true);
        assert_eq!(subst.apply(&meta(2)), fx);
        let twice = Term::app(meta(0), meta(0));
        check(twice.clone(), Term::app(var("x"), var("x")), true);
        check(twice, Term::app(var("x"), var("y")), false);

        let subst = check(
            Term::app(
                Term::app(meta(0), Term::app(meta(1), meta(2))),
                Term::app(meta(1), Term::app(meta(2), var("z"))),
            ),
            Term::app(
                Term::app(var("f"), Term::app(var("g"), var("x"))),
                Term::app(var("g"), Term::app(var("x"), var("z"))),
            ),
            true,
        );
        assert_eq!(subst.apply(&meta(0)), var("f"));
        assert_eq!(subst.apply(&meta(1)), var("g"));
        assert_eq!(subst.apply(&meta(2)), var("x"));
    }
}

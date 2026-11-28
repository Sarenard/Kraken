use std::{convert::Infallible, fmt, rc::Rc};

pub type Expr = Rc<Term>;
pub type Binding = (String, Expr);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(String),
    Global(String),
    Type,
    Goal(usize, Expr),
    Pi(String, Expr, Expr),
    Func(String, Expr, Expr),
    App(Expr, Expr),
    Inductive(usize),
    Recursor(usize, Vec<Expr>),
    Constructor(usize, usize, Vec<Expr>),
    Mvar(usize),
}

use Term::*;

impl Term {
    pub fn var(name: impl Into<String>) -> Expr {
        Var(name.into()).into()
    }

    pub fn pi(name: impl Into<String>, domain: Expr, body: Expr) -> Expr {
        Pi(name.into(), domain, body).into()
    }

    pub fn app(function: Expr, argument: Expr) -> Expr {
        App(function, argument).into()
    }

    pub fn children(&self) -> impl Iterator<Item = &Expr> {
        let (fields, args) = match self {
            Goal(_, a) => ([Some(a), None, None], &[][..]),
            Pi(_, a, b) | Func(_, a, b) | App(a, b) => ([Some(a), Some(b), None], &[][..]),
            Recursor(_, args) | Constructor(_, _, args) => ([None; 3], args.as_slice()),
            Var(_) | Global(_) | Type | Inductive(_) | Mvar(_) => ([None; 3], &[][..]),
        };
        fields.into_iter().flatten().chain(args)
    }

    pub fn map_children(&self, mut visit: impl FnMut(&Expr) -> Expr) -> Expr {
        match self.try_map_children(|child| Ok::<_, Infallible>(visit(child))) {
            Ok(term) => term,
            Err(impossible) => match impossible {},
        }
    }

    pub fn try_map_children<E>(
        &self,
        mut visit: impl FnMut(&Expr) -> std::result::Result<Expr, E>,
    ) -> std::result::Result<Expr, E> {
        let term = match self {
            Var(_) | Global(_) | Type | Inductive(_) | Mvar(_) => self.clone(),
            Goal(id, ty) => Goal(*id, visit(ty)?),
            Recursor(id, args) => Recursor(
                *id,
                args.iter()
                    .map(visit)
                    .collect::<std::result::Result<_, _>>()?,
            ),
            Constructor(id, ctor, args) => Constructor(
                *id,
                *ctor,
                args.iter()
                    .map(visit)
                    .collect::<std::result::Result<_, _>>()?,
            ),
            Pi(name, a, b) => Pi(name.clone(), visit(a)?, visit(b)?),
            Func(name, a, b) => Func(name.clone(), visit(a)?, visit(b)?),
            App(a, b) => App(visit(a)?, visit(b)?),
        };
        Ok(term.into())
    }
}

#[derive(Clone, Debug)]
pub struct InductiveType {
    pub name: String,
    pub arity: Expr,
    pub constructors: Vec<Binding>,
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", display_term(self, &[]))
    }
}

pub fn display_term(term: &Term, inductives: &[InductiveType]) -> String {
    fn precedence(term: &Term) -> u8 {
        match term {
            Recursor(_, args) | Constructor(_, _, args) if !args.is_empty() => 5,
            Var(_) | Global(_) | Type | Inductive(_) | Recursor(..) | Constructor(..)
            | Goal(..) | Mvar(_) => 10,
            App(..) => 5,
            Pi(..) => 3,
            Func(..) => 1,
        }
    }

    let show = |term: &Term| display_term(term, inductives);
    let parenthesize = |child: &Term, equal: bool| {
        let text = show(child);
        let child_prec = precedence(child);
        let parent_prec = precedence(term);
        if child_prec < parent_prec || (equal && child_prec == parent_prec) {
            format!("({text})")
        } else {
            text
        }
    };
    let show_args = |mut name: String, args: &[Expr]| {
        for arg in args {
            name.push(' ');
            name.push_str(&parenthesize(arg, true));
        }
        name
    };
    let show_list = |args: &[Expr]| {
        args.iter()
            .map(|arg| show(arg))
            .collect::<Vec<_>>()
            .join("; ")
    };

    match term {
        Var(name) | Global(name) => name.clone(),
        Mvar(id) => format!("(?{id})"),
        Type => "Type".into(),
        Goal(..) => "[?]".into(),
        Inductive(id) => inductives
            .get(*id)
            .map_or_else(|| format!("<Inductive({id})>"), |ind| ind.name.clone()),
        Recursor(id, args) => inductives.get(*id).map_or_else(
            || format!("<Recursor({id}, [{}])>", show_list(args)),
            |ind| show_args(format!("{}_rec", ind.name), args),
        ),
        Constructor(id, ctor, args) => inductives
            .get(*id)
            .and_then(|ind| ind.constructors.get(*ctor))
            .map_or_else(
                || format!("<Constructor({id}, {ctor}, [{}])>", show_list(args)),
                |(name, _)| show_args(name.clone(), args),
            ),
        Pi(name, a, b) if name == "_" => {
            format!("{} -> {}", parenthesize(a, true), parenthesize(b, false))
        }
        Pi(name, a, b) => format!("forall {name} : {}, {}", show(a), parenthesize(b, false)),
        Func(name, a, b) => format!("fun ({name} : {}) => {}", show(a), show(b)),
        App(a, b) => format!("{} {}", parenthesize(a, false), parenthesize(b, true)),
    }
}

pub fn alpha(a: &Term, b: &Term) -> bool {
    fn compare<'a>(a: &'a Term, b: &'a Term, binders: &mut Vec<(&'a str, &'a str)>) -> bool {
        match (a, b) {
            (Var(x), Var(y)) => {
                let right = binders.iter().rev().find(|(left, _)| *left == x);
                let left = binders.iter().rev().find(|(_, right)| *right == y);
                match (right, left) {
                    (Some((_, right)), Some((left, _))) => *left == x && *right == y,
                    (None, None) => x == y,
                    _ => false,
                }
            }
            (Global(x), Global(y)) => x == y,
            (Mvar(x), Mvar(y)) => x == y,
            (Type, Type) => true,
            (Goal(i, a), Goal(j, b)) => i == j && compare(a, b, binders),
            (Pi(x, a1, b1), Pi(y, a2, b2)) | (Func(x, a1, b1), Func(y, a2, b2)) => {
                if !compare(a1, a2, binders) {
                    return false;
                }
                binders.push((x, y));
                let equal = compare(b1, b2, binders);
                binders.pop();
                equal
            }
            (App(a1, b1), App(a2, b2)) => compare(a1, a2, binders) && compare(b1, b2, binders),
            (Inductive(i), Inductive(j)) => i == j,
            (Recursor(i, xs), Recursor(j, ys)) => {
                i == j
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|(x, y)| compare(x, y, binders))
            }
            (Constructor(i, c, xs), Constructor(j, d, ys)) => {
                i == j
                    && c == d
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|(x, y)| compare(x, y, binders))
            }
            _ => false,
        }
    }

    compare(a, b, &mut Vec::new())
}

pub fn free_and_bound(term: &Term) -> (Vec<&str>, Vec<&str>) {
    fn visit<'a>(
        term: &'a Term,
        scope: &mut Vec<&'a str>,
        free: &mut Vec<&'a str>,
        bound: &mut Vec<&'a str>,
    ) {
        match term {
            Var(name) if !scope.contains(&name.as_str()) => free.push(name),
            Func(name, ty, body) | Pi(name, ty, body) => {
                visit(ty, scope, free, bound);
                bound.push(name);
                scope.push(name);
                visit(body, scope, free, bound);
                scope.pop();
            }
            _ => {
                for child in term.children() {
                    visit(child, scope, free, bound);
                }
            }
        }
    }

    let mut free = Vec::new();
    let mut bound = Vec::new();
    visit(term, &mut Vec::new(), &mut free, &mut bound);
    (free, bound)
}

pub fn variable_names(term: &Term) -> Vec<&str> {
    let (mut free, bound) = free_and_bound(term);
    free.extend(bound);
    free
}

pub fn fresh_name(name: &str, taken: &[&str]) -> String {
    let stem = name.trim_end_matches(|c: char| c.is_ascii_digit());
    let (stem, start) = match name[stem.len()..].parse::<usize>() {
        Ok(index) if index <= usize::MAX - taken.len() => (stem, index),
        _ => (name, 0),
    };
    (start..=start + taken.len())
        .map(|index| format!("{stem}{index}"))
        .find(|candidate| !taken.contains(&candidate.as_str()))
        .expect("at least one candidate is fresh")
}

pub fn replace(term: &Expr, name: &str, replacement: &Expr) -> Expr {
    match term.as_ref() {
        Var(var) if var == name => replacement.clone(),
        Pi(binder, ty, body) | Func(binder, ty, body) => {
            let make = if matches!(term.as_ref(), Pi(..)) {
                Pi
            } else {
                Func
            };
            if binder == name {
                return make(binder.clone(), replace(ty, name, replacement), body.clone()).into();
            }
            let (mut free, _) = free_and_bound(replacement);
            if free.contains(&binder.as_str()) {
                free.push(name);
                free.extend(variable_names(body));
                free.extend(variable_names(ty));
                let fresh = fresh_name(binder, &free);
                let var = Term::var(&fresh);
                let ty = replace(ty, name, replacement);
                let body = replace(&replace(body, binder, &var), name, replacement);
                make(fresh, ty, body).into()
            } else {
                make(
                    binder.clone(),
                    replace(ty, name, replacement),
                    replace(body, name, replacement),
                )
                .into()
            }
        }
        Var(_) | Global(_) | Type | Inductive(_) | Mvar(_) => term.clone(),
        _ => term.map_children(|child| replace(child, name, replacement)),
    }
}

pub fn count_pis(mut term: &Term) -> usize {
    let mut count = 0;
    while let Pi(_, _, body) = term {
        count += 1;
        term = body;
    }
    count
}

pub fn application_spine(mut term: &Expr) -> (&Expr, Vec<Expr>) {
    let mut args = Vec::new();
    while let App(head, arg) = term.as_ref() {
        args.push(arg.clone());
        term = head;
    }
    args.reverse();
    (term, args)
}

pub fn apply(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Term::app)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitution_preserves_free_names_in_a_binder_annotation() {
        let x = Term::var("x");
        let y = Term::var("y");
        let term = Func("y".into(), y.clone(), x).into();
        let substituted = replace(&term, "x", &y);
        assert_eq!(substituted.as_ref(), &Func("y0".into(), y.clone(), y));
    }
}

pub(crate) type Expr = Box<Term>;

#[derive(Debug)]
pub(crate) enum Term {
    Var(String),
    Type,
    Goal(Expr),
    Pi(String, Expr, Expr),
    Func(String, Expr, Expr),
    App(Expr, Expr),
}

impl Term {
    pub fn var(name: impl Into<String>) -> Expr {
        Self::Var(name.into()).into()
    }

    pub fn pi(name: impl Into<String>, domain: Expr, body: Expr) -> Expr {
        Self::Pi(name.into(), domain, body).into()
    }

    pub fn app(function: Expr, argument: Expr) -> Expr {
        Self::App(function, argument).into()
    }
}

#[derive(Debug)]
pub(crate) struct Inductive {
    pub name: String,
    pub arity: Expr,
    pub constructors: Vec<(String, Expr)>,
}

#[derive(Debug)]
pub(crate) enum Tactic {
    Intro(String),
    Trivial,
    Exact(Expr),
    Apply(String),
    Cut(Expr),
    Simpl,
    Step,
    Induction(String),
    Rewrite(String, String),
}

#[derive(Debug)]
pub(crate) enum Statement {
    Theorem(String, Expr),
    Proof {
        tactics: Vec<Tactic>,
        complete: bool,
    },
    Inductive(Inductive),
    Definition(String, Expr, Expr),
}

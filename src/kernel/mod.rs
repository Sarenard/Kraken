mod context;
mod inductive;
mod reduction;
mod term;
mod typing;

pub(crate) use context::Context;
pub(crate) use inductive::register_inductive;
pub(crate) use reduction::{beta_step, equiv, reduce, whnf};
pub(crate) use term::{
    Binding, Expr, InductiveType, Term, alpha, application_spine, apply, display_term,
    free_and_bound, fresh_name, replace, variable_names,
};
pub(crate) use typing::{check_is_type, infer, register_definition, register_theorem, typecheck};

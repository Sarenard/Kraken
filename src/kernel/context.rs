use std::rc::Rc;

use crate::error::{Error, Result};

use super::term::{Binding, Expr, InductiveType, Term, fresh_name, replace, variable_names};

#[derive(Clone)]
struct Declaration {
    name: String,
    ty: Expr,
    value: Option<Expr>,
}

#[derive(Clone, Default)]
struct Globals {
    declarations: Vec<Declaration>,
    inductives: Vec<InductiveType>,
}

#[derive(Clone, Default)]
pub(crate) struct Context {
    globals: Rc<Globals>,
    locals: Vec<Binding>,
}

impl Context {
    pub fn locals(&self) -> &[Binding] {
        &self.locals
    }

    pub fn local_type(&self, name: &str) -> Option<&Expr> {
        self.locals
            .iter()
            .rev()
            .find(|(key, _)| key == name)
            .map(|(_, ty)| ty)
    }

    fn global(&self, name: &str) -> Option<&Declaration> {
        self.globals
            .declarations
            .iter()
            .find(|decl| decl.name == name)
    }

    pub fn global_type(&self, name: &str) -> Option<&Expr> {
        self.global(name).map(|decl| &decl.ty)
    }

    pub fn value(&self, name: &str) -> Option<&Expr> {
        self.global(name)?.value.as_ref()
    }

    pub fn definitions(&self) -> impl Iterator<Item = (&str, &Expr)> {
        self.globals
            .declarations
            .iter()
            .filter_map(|decl| Some((decl.name.as_str(), decl.value.as_ref()?)))
    }

    pub fn lookup(&self, name: &str) -> Option<&Expr> {
        self.local_type(name).or_else(|| self.global_type(name))
    }

    pub fn reference(&self, name: &str) -> Expr {
        if self.local_type(name).is_none() && self.global_type(name).is_some() {
            Term::Global(name.to_owned()).into()
        } else {
            Term::var(name)
        }
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.locals.iter().map(|(name, _)| name.as_str()).chain(
            self.globals
                .declarations
                .iter()
                .map(|decl| decl.name.as_str()),
        )
    }

    pub fn hypotheses(&self) -> impl Iterator<Item = (Expr, &Expr)> {
        self.locals
            .iter()
            .rev()
            .map(|(name, ty)| (Term::var(name), ty))
            .chain(
                self.globals
                    .declarations
                    .iter()
                    .rev()
                    .filter(|decl| self.local_type(&decl.name).is_none())
                    .map(|decl| (Term::Global(decl.name.clone()).into(), &decl.ty)),
            )
    }

    pub fn bind(&self, name: &str, ty: &Expr) -> Self {
        let mut ctx = self.clone();
        ctx.locals.push((name.to_owned(), ty.clone()));
        ctx
    }

    // Give shadowed binders a distinct name so types already stored in the
    // local context keep referring to the binding they were checked with.
    pub fn under_binder(&self, name: &str, ty: &Expr, body: &Expr) -> (Self, String, Expr) {
        if name == "_" {
            return (self.clone(), name.to_owned(), body.clone());
        }
        if self.local_type(name).is_none() {
            return (self.bind(name, ty), name.to_owned(), body.clone());
        }
        let mut taken = variable_names(body);
        taken.extend(self.names());
        let fresh = fresh_name(name, &taken);
        let body = replace(body, name, &Term::var(&fresh));
        (self.bind(&fresh, ty), fresh, body)
    }

    pub(super) fn declare(&mut self, name: String, ty: Expr, value: Option<Expr>) -> Result<()> {
        if self.global_type(&name).is_some() {
            return Err(Error::failure(format!("Duplicate declaration of {name}")));
        }
        Rc::make_mut(&mut self.globals)
            .declarations
            .push(Declaration { name, ty, value });
        Ok(())
    }

    pub fn inductives(&self) -> &[InductiveType] {
        &self.globals.inductives
    }

    pub fn add_inductive(&mut self, inductive: InductiveType) {
        Rc::make_mut(&mut self.globals).inductives.push(inductive);
    }

    pub fn inductive(&self, id: usize) -> Result<&InductiveType> {
        self.inductives()
            .get(id)
            .ok_or_else(|| Error::failure(format!("Unknown inductive index {id}")))
    }

    pub fn constructor(&self, id: usize, index: usize) -> Result<&Binding> {
        self.inductive(id)?.constructors.get(index).ok_or_else(|| {
            Error::failure(format!("Unknown constructor {index} for inductive {id}"))
        })
    }

    pub fn recursor_type(&self, index: usize) -> Result<&Expr> {
        let name = &self.inductive(index)?.name;
        self.global_type(&format!("{name}_rec"))
            .ok_or_else(|| Error::failure(format!("Missing recursor type for {name}")))
    }
}

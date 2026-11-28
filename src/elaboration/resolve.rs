use crate::kernel::{Context, Expr, Term};
use crate::syntax;

pub(super) fn resolve(ctx: &Context, term: &syntax::Term, inductive: Option<&str>) -> Expr {
    Resolver {
        ctx,
        inductive,
        scope: Vec::new(),
    }
    .term(term)
}

struct Resolver<'a, 'b> {
    ctx: &'a Context,
    inductive: Option<&'a str>,
    scope: Vec<&'b str>,
}

impl<'b> Resolver<'_, 'b> {
    fn term(&mut self, term: &'b syntax::Term) -> Expr {
        use syntax::Term::*;
        let term = match term {
            Var(name) => {
                if self.scope.contains(&name.as_str()) {
                    return Term::var(name);
                }
                if self.inductive == Some(name) {
                    return Term::Global(name.clone()).into();
                }
                return self.ctx.reference(name);
            }
            Type => Term::Type,
            Goal(ty) => Term::Goal(0, self.term(ty)),
            Pi(name, domain, body) => {
                let (domain, body) = self.binder(name, domain, body);
                Term::Pi(name.clone(), domain, body)
            }
            Func(name, domain, body) => {
                let (domain, body) = self.binder(name, domain, body);
                Term::Func(name.clone(), domain, body)
            }
            App(f, a) => Term::App(self.term(f), self.term(a)),
        };
        term.into()
    }

    fn binder(
        &mut self,
        name: &'b str,
        domain: &'b syntax::Term,
        body: &'b syntax::Term,
    ) -> (Expr, Expr) {
        let domain = self.term(domain);
        self.scope.push(name);
        let body = self.term(body);
        self.scope.pop();
        (domain, body)
    }
}

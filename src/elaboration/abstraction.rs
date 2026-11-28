use crate::error::Result;
use crate::kernel::{Expr, Term, free_and_bound};

struct Pattern<'a> {
    original: &'a Expr,
    replacement: &'a Expr,
    free: Vec<&'a str>,
}

pub(super) fn abstract_terms(
    term: &Expr,
    patterns: &[(Expr, Expr)],
    equivalent: impl Fn(&Expr, &Expr) -> Result<bool>,
) -> Result<Expr> {
    let patterns: Vec<_> = patterns
        .iter()
        .map(|(original, replacement)| Pattern {
            original,
            replacement,
            free: free_and_bound(original).0,
        })
        .collect();
    abstract_under_binders(term, &patterns, &equivalent, &mut Vec::new())
}

fn abstract_under_binders(
    term: &Expr,
    patterns: &[Pattern<'_>],
    equivalent: &impl Fn(&Expr, &Expr) -> Result<bool>,
    bound: &mut Vec<String>,
) -> Result<Expr> {
    for pattern in patterns {
        if !bound
            .iter()
            .any(|name| pattern.free.contains(&name.as_str()))
            && equivalent(term, pattern.original)?
        {
            return Ok(pattern.replacement.clone());
        }
    }

    if let Term::Pi(name, domain, body) | Term::Func(name, domain, body) = term.as_ref() {
        let domain = abstract_under_binders(domain, patterns, equivalent, bound)?;
        bound.push(name.clone());
        let body = abstract_under_binders(body, patterns, equivalent, bound)?;
        bound.pop();
        let binder = if matches!(term.as_ref(), Term::Pi(..)) {
            Term::Pi
        } else {
            Term::Func
        };
        return Ok(binder(name.clone(), domain, body).into());
    }
    term.try_map_children(|child| abstract_under_binders(child, patterns, equivalent, bound))
}

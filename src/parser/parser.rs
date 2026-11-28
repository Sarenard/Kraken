use pest::{
    Parser,
    error::LineColLocation,
    iterators::{Pair, Pairs},
};

use crate::{
    error::{Error, Result},
    syntax::{Expr, Inductive, Statement, Tactic, Term},
};

#[derive(pest_derive::Parser)]
#[grammar = "parser/grammar.pest"]
struct ProofParser;

pub(crate) fn parse_statements(input: &str) -> Result<Vec<Statement>> {
    parse(Rule::file, input)
}

pub(crate) fn parse_prefix(input: &str) -> Result<Vec<Statement>> {
    parse(Rule::file_prefix, input)
}

fn parse(rule: Rule, input: &str) -> Result<Vec<Statement>> {
    let pairs = ProofParser::parse(rule, input).map_err(|error| {
        let (line, column) = match error.line_col {
            LineColLocation::Pos(start) | LineColLocation::Span(start, _) => start,
        };
        Error::Syntax {
            line,
            column,
            message: error.variant.message().into_owned(),
        }
    })?;
    Ok(pairs
        .filter(|pair| !matches!(pair.as_rule(), Rule::EOI | Rule::unfinished))
        .map(statement)
        .collect())
}

fn statement(pair: Pair<'_, Rule>) -> Statement {
    let rule = pair.as_rule();
    let mut parts = pair.into_inner();
    if matches!(rule, Rule::proof | Rule::open_proof) {
        return Statement::Proof {
            tactics: parts.map(tactic).collect(),
            complete: rule == Rule::proof,
        };
    }
    take(&mut parts); // Declaration keyword.
    let (name, ty) = binding(take(&mut parts));
    match rule {
        Rule::theorem => Statement::Theorem(name, ty),
        Rule::definition => Statement::Definition(name, ty, term(take(&mut parts))),
        Rule::inductive => Statement::Inductive(Inductive {
            name,
            arity: ty,
            constructors: parts.map(binding).collect(),
        }),
        _ => unreachable!("expected a declaration"),
    }
}

fn tactic(pair: Pair<'_, Rule>) -> Tactic {
    let mut parts = pair.into_inner();
    match take(&mut parts).as_str() {
        "intro" => Tactic::Intro(take(&mut parts).as_str().to_owned()),
        "apply" => Tactic::Apply(take(&mut parts).as_str().to_owned()),
        "induction" => Tactic::Induction(take(&mut parts).as_str().to_owned()),
        "rewrite" => {
            let proof = take(&mut parts).as_str().to_owned();
            take(&mut parts); // with keyword.
            let transport = take(&mut parts).as_str().to_owned();
            Tactic::Rewrite(proof, transport)
        }
        "exact" => Tactic::Exact(term(take(&mut parts))),
        "cut" => Tactic::Cut(term(take(&mut parts))),
        "trivial" => Tactic::Trivial,
        "simpl" => Tactic::Simpl,
        "step" => Tactic::Step,
        _ => unreachable!("expected a tactic"),
    }
}

fn binding(pair: Pair<'_, Rule>) -> (String, Expr) {
    let mut parts = pair.into_inner();
    let name = take(&mut parts).as_str().to_owned();
    (name, term(take(&mut parts)))
}

fn term(pair: Pair<'_, Rule>) -> Expr {
    let rule = pair.as_rule();
    if rule == Rule::identifier {
        return Term::var(pair.as_str());
    }

    let mut parts = pair.into_inner();
    match rule {
        Rule::universe => Term::Type.into(),
        Rule::goal => Term::Goal(term(take(&mut parts))).into(),
        Rule::lambda => {
            let body = term(parts.next_back().expect("lambda body"));
            parts
                .rev()
                .map(binding)
                .fold(body, |body, (name, ty)| Term::Func(name, ty, body).into())
        }
        Rule::forall => {
            take(&mut parts); // forall keyword.
            let (name, ty) = binding(take(&mut parts));
            Term::pi(name, ty, term(take(&mut parts)))
        }
        Rule::arrow => {
            let domain = term(take(&mut parts));
            match parts.next() {
                Some(body) => Term::pi("_", domain, term(body)),
                None => domain,
            }
        }
        Rule::application => {
            let head = term(take(&mut parts));
            parts.map(term).fold(head, Term::app)
        }
        _ => unreachable!("expected a term"),
    }
}

fn take<'i>(parts: &mut Pairs<'i, Rule>) -> Pair<'i, Rule> {
    parts.next().expect("required part of the grammar rule")
}

#[cfg(test)]
mod tests {
    use super::parse_statements;
    use crate::{
        error::Error,
        syntax::{Statement, Tactic, Term},
    };

    #[test]
    fn accepts_crlf_line_endings() {
        let source =
            "Theorem id : forall A : Type, A -> A.\r\nProof. intro A. intro x. exact x. Qed.\r\n";
        assert_eq!(parse_statements(source).unwrap().len(), 2);
    }

    #[test]
    fn reports_the_position_of_a_syntax_error() {
        let source = "Theorem id : Type.\nProof.\n  exact .\nQed.";
        assert!(matches!(
            parse_statements(source),
            Err(Error::Syntax {
                line: 3,
                column: 9,
                ..
            })
        ));
    }

    #[test]
    fn accepts_nested_comments_and_proof_endings() {
        let source =
            "(* outer (* nested *) *) Theorem id : Type.\nProof. (* comment *) exact Type. Meow.";
        assert!(matches!(
            parse_statements(source).unwrap().as_slice(),
            [Statement::Theorem(..), Statement::Proof { tactics, complete: true }]
                if matches!(tactics.as_slice(), [Tactic::Exact(term)] if matches!(term.as_ref(), Term::Type))
        ));
        assert!(parse_statements("(* outer (* nested *)").is_err());
    }

    #[test]
    fn applications_bind_tighter_than_right_associative_arrows() {
        let statements = parse_statements("Theorem test : TypeName a b -> c -> d.").unwrap();
        let [Statement::Theorem(_, ty)] = statements.as_slice() else {
            panic!("expected a theorem");
        };
        let Term::Pi(_, domain, body) = ty.as_ref() else {
            panic!("expected an outer arrow");
        };
        let Term::App(head, _) = domain.as_ref() else {
            panic!("expected an application in the arrow domain");
        };
        let Term::App(function, _) = head.as_ref() else {
            panic!("expected a left-associated application");
        };
        assert!(matches!(function.as_ref(), Term::Var(name) if name == "TypeName"));
        assert!(matches!(body.as_ref(), Term::Pi(..)));
    }
}

use crate::error::Result;
use crate::syntax::{self, Expr, Statement, Tactic, Term};

use super::lexer::{Lexer, Token, Token::*};

struct Parser<'a> {
    lexer: Lexer<'a>,
    lookahead: Option<Token<'a>>,
}

impl<'a> Parser<'a> {
    fn new(input: &'a [u8]) -> Self {
        Self {
            lexer: Lexer::new(input),
            lookahead: None,
        }
    }

    fn peek(&mut self) -> Result<Token<'a>> {
        if let Some(token) = self.lookahead {
            return Ok(token);
        }
        let token = self.lexer.next()?;
        self.lookahead = Some(token);
        Ok(token)
    }

    fn take(&mut self) -> Result<Token<'a>> {
        match self.lookahead.take() {
            Some(token) => Ok(token),
            None => self.lexer.next(),
        }
    }

    fn accept(&mut self, token: Token<'_>) -> Result<bool> {
        if self.peek()? == token {
            self.lookahead = None;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn expect(&mut self, token: Token<'_>) -> Result<()> {
        if self.accept(token)? {
            Ok(())
        } else {
            Err(self.lexer.error(format!("expected {token:?}")))
        }
    }

    fn name(&mut self) -> Result<String> {
        match self.take()? {
            Name(name) => Ok(name.into()),
            _ => Err(self.lexer.error("expected an identifier")),
        }
    }

    fn term(&mut self) -> Result<Expr> {
        if !self.accept(Fun)? {
            return self.pi();
        }

        let mut binders = Vec::new();
        loop {
            self.expect(Open)?;
            let name = self.name()?;
            self.expect(Colon)?;
            let ty = self.term()?;
            self.expect(Close)?;
            binders.push((name, ty));
            if self.accept(FatArrow)? {
                break;
            }
        }
        let body = self.term()?;
        Ok(binders
            .into_iter()
            .rev()
            .fold(body, |body, (name, ty)| Term::Func(name, ty, body).into()))
    }

    fn pi(&mut self) -> Result<Expr> {
        if self.accept(Forall)? {
            let name = self.name()?;
            self.expect(Colon)?;
            let ty = self.term()?;
            self.expect(Comma)?;
            return Ok(Term::pi(name, ty, self.pi()?));
        }

        let lhs = self.application()?;
        if self.accept(Arrow)? {
            Ok(Term::pi("_", lhs, self.pi()?))
        } else {
            Ok(lhs)
        }
    }

    fn application(&mut self) -> Result<Expr> {
        let mut head = self.atom()?;
        while matches!(self.peek()?, Type | Name(_) | Goal | Open) {
            head = Term::app(head, self.atom()?);
        }
        Ok(head)
    }

    fn atom(&mut self) -> Result<Expr> {
        let token = self.take()?;
        let term = match token {
            Type => Term::Type,
            Name(name) => return Ok(Term::var(name)),
            Goal => {
                self.expect(Open)?;
                let term = self.term()?;
                self.expect(Close)?;
                Term::Goal(term)
            }
            Open => {
                let term = self.term()?;
                self.expect(Close)?;
                return Ok(term);
            }
            _ => return Err(self.lexer.error("expected a term")),
        };
        Ok(term.into())
    }

    fn tactic_dot(&mut self) -> Result<Tactic> {
        let tactic = match self.take()? {
            Intro => Tactic::Intro(self.name()?),
            Trivial => Tactic::Trivial,
            Apply => Tactic::Apply(self.name()?),
            Exact => Tactic::Exact(self.term()?),
            Cut => Tactic::Cut(self.term()?),
            Induction => Tactic::Induction(self.name()?),
            Simpl => Tactic::Simpl,
            Step => Tactic::Step,
            _ => return Err(self.lexer.error("expected a tactic")),
        };
        self.expect(Dot)?;
        Ok(tactic)
    }

    fn statement(&mut self) -> Result<Statement> {
        let kind = self.take()?;
        let statement = match kind {
            Theorem | Definition | Inductive => {
                let name = self.name()?;
                self.expect(Colon)?;
                let ty = self.term()?;
                match kind {
                    Theorem => Statement::Theorem(name, ty),
                    Definition => {
                        self.expect(Define)?;
                        Statement::Definition(name, ty, self.term()?)
                    }
                    _ => {
                        self.expect(Define)?;
                        let mut constructors = Vec::new();
                        while self.accept(Pipe)? {
                            let name = self.name()?;
                            self.expect(Colon)?;
                            constructors.push((name, self.term()?));
                        }
                        Statement::Inductive(syntax::Inductive {
                            name,
                            arity: ty,
                            constructors,
                        })
                    }
                }
            }
            Proof => {
                self.expect(Dot)?;
                let mut tactics = Vec::new();
                while !self.accept(Qed)? {
                    tactics.push(self.tactic_dot()?);
                }
                Statement::Proof(tactics)
            }
            _ => return Err(self.lexer.error("expected a declaration")),
        };
        self.expect(Dot)?;
        Ok(statement)
    }
}

pub fn parse_statements(input: &[u8]) -> Result<Vec<Statement>> {
    let mut parser = Parser::new(input);
    let mut statements = Vec::new();
    while !parser.accept(Eof)? {
        statements.push(parser.statement()?);
    }
    Ok(statements)
}

#[cfg(test)]
mod tests {
    use super::parse_statements;
    use crate::error::Error;

    #[test]
    fn accepts_crlf_line_endings() {
        let source =
            b"Theorem id : forall A : Type, A -> A.\r\nProof. intro A. intro x. exact x. Qed.\r\n";
        assert_eq!(parse_statements(source).unwrap().len(), 2);
    }

    #[test]
    fn reports_the_position_of_a_syntax_error() {
        let source = b"Theorem id : Type.\nProof.\n  exact .\nQed.";
        assert!(matches!(
            parse_statements(source),
            Err(Error::Syntax {
                line: 3,
                column: 9,
                ..
            })
        ));
    }
}

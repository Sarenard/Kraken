use crate::error::{Error, Result};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Token<'a> {
    Name(&'a str),
    Fun,
    Forall,
    Type,
    Goal,
    Theorem,
    Proof,
    Inductive,
    Definition,
    Intro,
    Trivial,
    Exact,
    Apply,
    Cut,
    Induction,
    Simpl,
    Step,
    Qed,
    Colon,
    Open,
    Close,
    FatArrow,
    Arrow,
    Comma,
    Define,
    Pipe,
    Dot,
    Eof,
}

use Token::*;

pub(super) struct Lexer<'a> {
    rest: &'a [u8],
    position: Position,
    token_start: Position,
}

#[derive(Clone, Copy)]
struct Position {
    line: usize,
    column: usize,
}

impl Position {
    fn error(self, message: impl Into<String>) -> Error {
        Error::Syntax {
            line: self.line,
            column: self.column,
            message: message.into(),
        }
    }
}

impl<'a> Lexer<'a> {
    pub(super) fn new(input: &'a [u8]) -> Self {
        let start = Position { line: 1, column: 1 };
        Self {
            rest: input,
            position: start,
            token_start: start,
        }
    }

    pub(super) fn error(&self, message: impl Into<String>) -> Error {
        self.token_start.error(message)
    }

    fn advance(&mut self, count: usize) {
        let (consumed, rest) = self.rest.split_at(count);
        for byte in consumed {
            if *byte == b'\n' {
                self.position.line += 1;
                self.position.column = 1;
            } else {
                self.position.column += 1;
            }
        }
        self.rest = rest;
    }

    pub(super) fn next(&mut self) -> Result<Token<'a>> {
        loop {
            match self.rest {
                [b' ' | b'\n' | b'\t' | b'\r', ..] => self.advance(1),
                [b'(', b'*', ..] => {
                    let start = self.position;
                    self.advance(2);
                    self.comment(start)?;
                }
                _ => break,
            }
        }
        self.token_start = self.position;

        let (token, width) = match self.rest {
            [] => (Eof, 0),
            [b'=', b'>', ..] => (FatArrow, 2),
            [b'-', b'>', ..] => (Arrow, 2),
            [b':', b'=', ..] => (Define, 2),
            [b':', ..] => (Colon, 1),
            [b'(', ..] => (Open, 1),
            [b')', ..] => (Close, 1),
            [b',', ..] => (Comma, 1),
            [b'|', ..] => (Pipe, 1),
            [b'.', ..] => (Dot, 1),
            [first, ..] if first.is_ascii_alphabetic() => {
                let width = self
                    .rest
                    .iter()
                    .take_while(|c| c.is_ascii_alphanumeric() || **c == b'_')
                    .count();
                let word = std::str::from_utf8(&self.rest[..width]).expect("ASCII identifier");
                let token = match word {
                    "fun" => Fun,
                    "forall" => Forall,
                    "Type" => Type,
                    "Goal" => Goal,
                    "Theorem" => Theorem,
                    "Proof" => Proof,
                    "Inductive" => Inductive,
                    "Definition" => Definition,
                    "intro" => Intro,
                    "trivial" => Trivial,
                    "exact" => Exact,
                    "apply" => Apply,
                    "cut" => Cut,
                    "induction" => Induction,
                    "simpl" => Simpl,
                    "step" => Step,
                    "Qed" | "Meow" => Qed,
                    _ => Name(word),
                };
                (token, width)
            }
            [byte, ..] => {
                return Err(self.error(format!("unexpected byte {byte:#04x}")));
            }
        };

        self.advance(width);
        Ok(token)
    }

    fn comment(&mut self, start: Position) -> Result<()> {
        let mut depth = 1;
        while depth > 0 {
            match self.rest {
                [b'(', b'*', ..] => {
                    depth += 1;
                    self.advance(2);
                }
                [b'*', b')', ..] => {
                    depth -= 1;
                    self.advance(2);
                }
                [_, ..] => self.advance(1),
                [] => return Err(start.error("unterminated comment")),
            }
        }
        Ok(())
    }
}

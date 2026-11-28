use std::{fmt, io, path::PathBuf};

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, serde::Serialize)]
pub struct GoalDiagnostic {
    pub hypotheses: Vec<(String, String)>,
    pub conclusion: String,
}

#[derive(Debug)]
pub enum Error {
    Syntax {
        line: usize,
        column: usize,
        message: String,
    },
    Failure(String),
    Type,
    UnexpectedGoal,
    UnsolvedGoals {
        theorem: String,
        goals: Vec<GoalDiagnostic>,
    },
    Unbound(String),
    UnknownHypothesis(String),
    File {
        path: PathBuf,
        source: io::Error,
    },
    Io(io::Error),
}

impl Error {
    pub fn failure(message: impl Into<String>) -> Self {
        Self::Failure(message.into())
    }
}

impl From<io::Error> for Error {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax {
                line,
                column,
                message,
            } => {
                write!(
                    f,
                    "Invalid proof syntax at line {line}, column {column}: {message}"
                )
            }
            Self::Failure(message) => f.write_str(message),
            Self::Type => f.write_str("Type mismatch"),
            Self::UnexpectedGoal => f.write_str("Proof contains an unresolved goal"),
            Self::UnsolvedGoals { theorem, goals } => {
                let count = goals.len();
                let noun = if count == 1 { "goal" } else { "goals" };
                write!(f, "{theorem} has {count} unsolved {noun}")?;
                for (index, goal) in goals.iter().enumerate() {
                    write!(f, "\n\nGoal {} of {count}\n\n", index + 1)?;
                    for (name, ty) in &goal.hypotheses {
                        writeln!(f, "  {name} : {ty}")?;
                    }
                    writeln!(f, "  ============================")?;
                    write!(f, "  {}", goal.conclusion)?;
                }
                Ok(())
            }
            Self::Unbound(name) => write!(f, "Unbound variable {name}"),
            Self::UnknownHypothesis(name) => write!(f, "Unknown hypothesis {name}"),
            Self::File { path, source } => {
                write!(f, "Could not read {}: {source}", path.display())
            }
            Self::Io(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::File { source, .. } | Self::Io(source) => Some(source),
            _ => None,
        }
    }
}

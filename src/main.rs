mod elaboration;
mod error;
mod kernel;
mod parser;
mod syntax;

use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use error::{Error, Result};

const HELP: &str = concat!(
    "\nUsage: ",
    env!("CARGO_PKG_NAME"),
    " <file>\n\n  -help, --help  Display this help\n",
);

enum Command {
    Run(OsString),
    Help,
}

fn parse_args(args: impl IntoIterator<Item = OsString>) -> Result<Command> {
    let mut filename = None;
    for arg in args {
        match arg.to_str() {
            Some("-help" | "--help") => return Ok(Command::Help),
            _ if arg.as_encoded_bytes().starts_with(b"-") => {
                return Err(Error::failure(format!("unknown option {arg:?}")));
            }
            _ if arg.is_empty() => return Err(Error::failure("Please input a file.")),
            _ if filename.is_some() => return Err(Error::failure("Expected a single proof file.")),
            _ => filename = Some(arg),
        }
    }
    filename
        .map(Command::Run)
        .ok_or_else(|| Error::failure("Please input a file."))
}

fn run(filename: OsString, out: &mut impl Write) -> Result<()> {
    let path = PathBuf::from(filename);
    let content = fs::read(&path).map_err(|source| Error::File { path, source })?;
    elaboration::check_file(parser::parse_statements(&content)?, out)?;
    out.flush()?;
    Ok(())
}

fn main() -> ExitCode {
    let mut args = std::env::args_os();
    let program = args.next().unwrap_or_else(|| env!("CARGO_PKG_NAME").into());
    match parse_args(args) {
        Ok(Command::Help) => {
            print!("{HELP}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprint!("{}: {error}\n{HELP}", program.to_string_lossy());
            ExitCode::from(2)
        }
        Ok(Command::Run(filename)) => {
            let mut out = io::stdout().lock();
            match run(filename, &mut out) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    let _ = out.flush();
                    eprintln!("Error: {error}");
                    ExitCode::from(2)
                }
            }
        }
    }
}

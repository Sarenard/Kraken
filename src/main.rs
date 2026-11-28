mod elaboration;
mod error;
mod kernel;
mod parser;
mod syntax;

use std::fs;
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;

use error::{Error, Result};

#[derive(Parser)]
#[command(about = "Check a Kraken proof file")]
struct Cli {
    /// Path to the proof file (use - for stdin with --proof-state)
    file: PathBuf,
    /// Print the proof term for each checked theorem
    #[arg(long)]
    show_witnesses: bool,
    /// Output the proof state as JSON, allowing the input to end within a proof
    #[arg(long, conflicts_with = "show_witnesses")]
    proof_state: bool,
}

fn run(cli: Cli, out: &mut impl Write) -> Result<()> {
    let content = if cli.proof_state && cli.file.as_os_str() == "-" {
        let mut content = String::new();
        io::stdin().read_to_string(&mut content)?;
        content
    } else {
        fs::read_to_string(&cli.file).map_err(|source| Error::File {
            path: cli.file,
            source,
        })?
    };
    if cli.proof_state {
        let state = elaboration::proof_state(parser::parse_prefix(&content)?)?;
        serde_json::to_writer(&mut *out, &state).map_err(io::Error::other)?;
        writeln!(out)?;
    } else {
        elaboration::check_file(parser::parse_statements(&content)?, out, cli.show_witnesses)?;
    }
    out.flush()?;
    Ok(())
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let mut out = io::stdout().lock();
    match run(cli, &mut out) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            let _ = out.flush();
            eprintln!("Error: {error}");
            ExitCode::from(2)
        }
    }
}

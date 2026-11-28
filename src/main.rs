mod elaboration;
mod error;
mod kernel;
mod parser;
mod syntax;

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;

use error::{Error, Result};

#[derive(Parser)]
#[command(about = "Check a Kraken proof file")]
struct Cli {
    /// Path to the proof file
    file: PathBuf,
    /// Print the proof term for each checked theorem
    #[arg(long)]
    show_witnesses: bool,
}

fn run(cli: Cli, out: &mut impl Write) -> Result<()> {
    let content = fs::read_to_string(&cli.file).map_err(|source| Error::File {
        path: cli.file,
        source,
    })?;
    elaboration::check_file(parser::parse_statements(&content)?, out, cli.show_witnesses)?;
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

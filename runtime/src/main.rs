use anyhow::{Context, Result, bail};
use clap::{Args, Parser};
use pts_rk_runtime::{serial::SerialMachine, xpr7};
use std::{
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

const COMPACT: &[u8] = include_bytes!("../../inet/compact.polarized.json.gz");
const TREE: &[u8] = include_bytes!("../../inet/tree.polarized.json.gz");

/// Check and convert Explicit PTS-rk certificates.
#[derive(Parser)]
#[command(
    version,
    after_help = "Omit FILE or use '-' to read stdin.\nExit codes: 0 accepted or converted, 1 rejected, 2 input or execution error."
)]
enum Cli {
    /// Check an XPR7 certificate with the compact machine.
    Check(Input),
    /// Write an XPR7 certificate as head-first ASCII bits.
    Convert(Input),
    /// Check ASCII bits with the compact machine.
    CheckBits(Input),
    /// Check ASCII bits with the tree machine.
    CheckTreeBits(Input),
}

#[derive(Args)]
struct Input {
    /// Input file, or '-' for stdin.
    #[arg(default_value = "-")]
    file: PathBuf,
}

impl Input {
    fn read(self) -> Result<Vec<u8>> {
        if self.file == Path::new("-") {
            let mut data = Vec::new();
            io::stdin().read_to_end(&mut data)?;
            Ok(data)
        } else {
            fs::read(&self.file).with_context(|| format!("cannot read {}", self.file.display()))
        }
    }

    fn bits(self) -> Result<Vec<bool>> {
        self.read()?
            .into_iter()
            .filter(|b| !b.is_ascii_whitespace())
            .map(|b| match b {
                b'0' => Ok(false),
                b'1' => Ok(true),
                _ => bail!("expected ASCII 0 or 1, found byte {b:#04x}"),
            })
            .collect()
    }
}

fn run(command: Cli) -> Result<ExitCode> {
    let (bits, table) = match command {
        Cli::Check(input) => (xpr7::to_bits(&input.read()?)?, COMPACT),
        Cli::CheckBits(input) => (input.bits()?, COMPACT),
        Cli::CheckTreeBits(input) => (input.bits()?, TREE),
        Cli::Convert(input) => {
            let bits = xpr7::to_bits(&input.read()?)?;
            let mut line: Vec<_> = bits.into_iter().map(|b| b'0' + u8::from(b)).collect();
            line.push(b'\n');
            io::stdout().lock().write_all(&line)?;
            return Ok(ExitCode::SUCCESS);
        }
    };
    let machine = SerialMachine::from_gzip(table)?;
    let start = Instant::now();
    let (accept, stats) = machine.check(&bits)?;
    eprintln!(
        "{} bits, {} interactions, {} rounds, {:.3?} elapsed",
        bits.len(),
        stats.total_interactions,
        stats.rounds,
        start.elapsed()
    );
    println!("{}", if accept { "accept" } else { "reject" });
    Ok(if accept {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn main() -> ExitCode {
    run(Cli::parse()).unwrap_or_else(|err| {
        eprintln!("error: {err:#}");
        ExitCode::from(2)
    })
}

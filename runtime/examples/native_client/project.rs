use anyhow::{Result, anyhow};
use futures::executor::block_on;
use noctium_runtime::localnet::journal::live_project::{self, Request};
use serde_json::{Value as Json, json};
use std::io::{BufRead, Write};
use zeroize::Zeroizing;

fn say(message: &Json) -> std::io::Result<()> {
    let mut output = std::io::stdout().lock();
    writeln!(output, "{message}")?;
    output.flush()
}

fn approved(quote: &Json) -> bool {
    let mut answer = String::new();
    say(&json!({"quote": quote})).is_ok()
        && std::io::stdin().lock().read_line(&mut answer).is_ok()
        && answer == "approve\n"
}

pub(super) fn command() -> Result<()> {
    let mut line = Zeroizing::new(String::new());
    std::io::stdin().lock().read_line(&mut line)?;
    let request: Request =
        serde_json::from_str(&line).map_err(|_| anyhow!("invalid project request"))?;
    match block_on(live_project::run(request, approved)) {
        Ok(view) => say(&json!({"view": view}))?,
        Err(refusal) => {
            say(&json!({"refusal": refusal}))?;
            std::process::exit(1);
        }
    }
    Ok(())
}

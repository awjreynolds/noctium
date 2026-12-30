use anyhow::anyhow;
use futures::executor::block_on;
use noctium_runtime::localnet::journal::live_project::{
    self, BuiltBundle, NodeIdentity, ProjectHost, Request,
};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value as Json, json};
use std::{
    io::{BufRead, Write},
    path::Path,
};
use zeroize::Zeroizing;

fn say(message: &Json) -> std::io::Result<()> {
    let mut output = std::io::stdout().lock();
    writeln!(output, "{message}")?;
    output.flush()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    approved: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Build {
    bundles: Vec<BuiltBundle>,
    #[serde(default)]
    failed: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
enum Supervisor {
    Identity(NodeIdentity),
    Unmanaged(String),
}

struct Pipes;

fn ask<Answer: DeserializeOwned>(question: &Json) -> Option<Answer> {
    let mut answer = String::new();
    say(question).ok()?;
    std::io::stdin().lock().read_line(&mut answer).ok()?;
    serde_json::from_str(&answer).ok()
}

impl ProjectHost for Pipes {
    fn node(&self) -> Result<NodeIdentity, String> {
        match ask(&json!({"identify": true})) {
            Some(Supervisor::Identity(identity)) => Ok(identity),
            Some(Supervisor::Unmanaged(reason)) => Err(reason),
            None => Err("The supervisor did not identify the local node.".into()),
        }
    }
    fn approve(&self, quote: &Json) -> bool {
        ask(&json!({"quote": quote})).is_some_and(|answer: Approval| answer.approved)
    }
    fn build(&self) -> Option<Vec<BuiltBundle>> {
        ask(&json!({"build": true})).map_or(Some(Vec::new()), |answer: Build| {
            (!answer.failed).then_some(answer.bundles)
        })
    }
}

fn finish(result: Result<Option<Json>, String>) -> anyhow::Result<()> {
    match result {
        Ok(None) => Ok(()),
        Ok(Some(view)) => Ok(say(&json!({"view": view}))?),
        Err(refusal) => {
            say(&json!({"refusal": refusal}))?;
            std::process::exit(1);
        }
    }
}

pub(super) fn network(project: &Path) -> anyhow::Result<()> {
    finish(live_project::check_network(project).map(|()| None))
}

pub(super) fn source(session: &Path, project: &Path) -> anyhow::Result<()> {
    let mut line = String::new();
    std::io::stdin().lock().read_line(&mut line)?;
    let build: Build = serde_json::from_str(&line).map_err(|_| anyhow!("invalid build"))?;
    let answer = match live_project::compared_source(session, project, build.bundles) {
        Ok(equal) => json!({"equal": equal}),
        Err(refusal) => json!({"refusal": refusal}),
    };
    Ok(say(&answer)?)
}

pub(super) fn command() -> anyhow::Result<()> {
    let mut line = Zeroizing::new(String::new());
    std::io::stdin().lock().read_line(&mut line)?;
    let request: Request =
        serde_json::from_str(&line).map_err(|_| anyhow!("invalid project request"))?;
    finish(block_on(live_project::run(request, Pipes)).map(Some))
}

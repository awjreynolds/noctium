use super::limits::{MAX_JSON_NODES, MAX_TRANSPORT_BYTES};
use anyhow::{Result, anyhow, bail, ensure};
use std::collections::BTreeSet;
use zeroize::Zeroize;

#[derive(Debug)]
pub(super) enum JsonNode {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<usize>),
    Object(Vec<(String, usize)>),
}
pub(super) struct JsonTree {
    pub(super) nodes: Vec<JsonNode>,
    pub(super) root: usize,
}
impl Drop for JsonTree {
    fn drop(&mut self) {
        for node in &mut self.nodes {
            match node {
                JsonNode::Number(s) | JsonNode::String(s) => s.zeroize(),
                JsonNode::Bool(b) => *b = false,
                JsonNode::Object(fields) => {
                    for (name, _) in fields {
                        name.zeroize();
                    }
                }
                _ => {}
            }
        }
    }
}
struct JsonFrame {
    index: usize,
    state: u8,
    key: Option<String>,
    keys: BTreeSet<String>,
}
struct Parser<'a> {
    bytes: &'a [u8],
    at: usize,
    nodes: Vec<JsonNode>,
}
impl Parser<'_> {
    fn ws(&mut self) {
        while self.at < self.bytes.len()
            && matches!(self.bytes[self.at], b' ' | b'\n' | b'\r' | b'\t')
        {
            self.at += 1;
        }
    }
    fn string(&mut self) -> Result<String> {
        ensure!(
            self.bytes.get(self.at) == Some(&b'"'),
            "expected JSON string"
        );
        let start = self.at;
        self.at += 1;
        loop {
            match self.bytes.get(self.at).copied() {
                Some(b'"') => {
                    self.at += 1;
                    return serde_json::from_slice(&self.bytes[start..self.at])
                        .map_err(|_| anyhow!("invalid JSON string"));
                }
                Some(b'\\') => {
                    self.at += 2;
                }
                Some(_) => {
                    self.at += 1;
                }
                None => bail!("unterminated JSON string"),
            }
        }
    }
    fn value(&mut self) -> Result<(usize, bool)> {
        self.ws();
        let (node, compound) = match self.bytes.get(self.at).copied() {
            Some(b'{') => {
                self.at += 1;
                (JsonNode::Object(vec![]), true)
            }
            Some(b'[') => {
                self.at += 1;
                (JsonNode::Array(vec![]), true)
            }
            Some(b'"') => (JsonNode::String(self.string()?), false),
            Some(b't') if self.bytes.get(self.at..self.at + 4) == Some(b"true") => {
                self.at += 4;
                (JsonNode::Bool(true), false)
            }
            Some(b'f') if self.bytes.get(self.at..self.at + 5) == Some(b"false") => {
                self.at += 5;
                (JsonNode::Bool(false), false)
            }
            Some(b'n') if self.bytes.get(self.at..self.at + 4) == Some(b"null") => {
                self.at += 4;
                (JsonNode::Null, false)
            }
            Some(b'0'..=b'9') => {
                let start = self.at;
                while self.bytes.get(self.at).is_some_and(u8::is_ascii_digit) {
                    self.at += 1;
                }
                let text = std::str::from_utf8(&self.bytes[start..self.at])
                    .map_err(|_| anyhow!("invalid JSON integer"))?;
                ensure!(
                    text == "0" || !text.starts_with('0'),
                    "noncanonical JSON integer"
                );
                (JsonNode::Number(text.into()), false)
            }
            _ => bail!("unsupported or malformed JSON value"),
        };
        ensure!(
            self.nodes.len() < MAX_JSON_NODES,
            "aggregate JSON syntax resource limit exceeded"
        );
        let index = self.nodes.len();
        self.nodes.push(node);
        Ok((index, compound))
    }

    fn array_frame(&mut self, stack: &mut Vec<JsonFrame>) -> Result<()> {
        self.ws();
        let frame = stack.last().expect("array frame is present");
        let index = frame.index;
        match frame.state {
            0 | 1 => {
                if frame.state == 0 && self.bytes.get(self.at) == Some(&b']') {
                    self.at += 1;
                    stack.pop();
                    return Ok(());
                }
                let (child, compound) = self.value()?;
                if let JsonNode::Array(items) = &mut self.nodes[index] {
                    items.push(child);
                }
                stack.last_mut().expect("array frame is present").state = 2;
                if compound {
                    stack.push(JsonFrame {
                        index: child,
                        state: 0,
                        key: None,
                        keys: BTreeSet::new(),
                    });
                }
            }
            2 => match self.bytes.get(self.at) {
                Some(b',') => {
                    self.at += 1;
                    stack.last_mut().expect("array frame is present").state = 1;
                }
                Some(b']') => {
                    self.at += 1;
                    stack.pop();
                }
                _ => bail!("malformed JSON array"),
            },
            _ => unreachable!(),
        }
        Ok(())
    }

    fn object_frame(&mut self, stack: &mut Vec<JsonFrame>) -> Result<()> {
        self.ws();
        let frame = stack.last().expect("object frame is present");
        let index = frame.index;
        match frame.state {
            0 | 1 => {
                if frame.state == 0 && self.bytes.get(self.at) == Some(&b'}') {
                    self.at += 1;
                    stack.pop();
                    return Ok(());
                }
                let key = self.string()?;
                let frame = stack.last_mut().expect("object frame is present");
                ensure!(frame.keys.insert(key.clone()), "duplicate JSON field");
                frame.key = Some(key);
                frame.state = 2;
            }
            2 => {
                ensure!(
                    self.bytes.get(self.at) == Some(&b':'),
                    "malformed JSON object"
                );
                self.at += 1;
                stack.last_mut().expect("object frame is present").state = 3;
            }
            3 => {
                let (child, compound) = self.value()?;
                if let JsonNode::Object(fields) = &mut self.nodes[index] {
                    fields.push((
                        stack
                            .last_mut()
                            .expect("object frame is present")
                            .key
                            .take()
                            .ok_or_else(|| anyhow!("missing JSON key"))?,
                        child,
                    ));
                }
                stack.last_mut().expect("object frame is present").state = 4;
                if compound {
                    stack.push(JsonFrame {
                        index: child,
                        state: 0,
                        key: None,
                        keys: BTreeSet::new(),
                    });
                }
            }
            4 => match self.bytes.get(self.at) {
                Some(b',') => {
                    self.at += 1;
                    stack.last_mut().expect("object frame is present").state = 1;
                }
                Some(b'}') => {
                    self.at += 1;
                    stack.pop();
                }
                _ => bail!("malformed JSON object"),
            },
            _ => unreachable!(),
        }
        Ok(())
    }
}
#[cfg(feature = "localnet")]
pub(crate) fn validate_call_arguments(bytes: &[u8]) -> Result<()> {
    JsonTree::parse(bytes).map(drop)
}

impl JsonTree {
    pub(super) fn parse(bytes: &[u8]) -> Result<Self> {
        ensure!(
            !bytes.is_empty() && bytes.len() <= MAX_TRANSPORT_BYTES,
            "aggregate transport limit exceeded"
        );
        let mut parser = Parser {
            bytes,
            at: 0,
            nodes: vec![],
        };
        let (root, compound) = parser.value()?;
        let mut stack = vec![];
        if compound {
            stack.push(JsonFrame {
                index: root,
                state: 0,
                key: None,
                keys: BTreeSet::new(),
            });
        }
        while let Some(frame) = stack.last() {
            let is_array = matches!(parser.nodes[frame.index], JsonNode::Array(_));
            if is_array {
                parser.array_frame(&mut stack)?;
            } else {
                parser.object_frame(&mut stack)?;
            }
        }
        parser.ws();
        ensure!(parser.at == bytes.len(), "trailing JSON data");
        Ok(Self {
            nodes: parser.nodes,
            root,
        })
    }
    pub(super) fn value_json(&self, root: usize) -> Result<serde_json::Value> {
        enum Task {
            Visit(usize),
            Text(String),
        }
        let mut pending = vec![Task::Visit(root)];
        let mut output = String::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::Text(text) => output.push_str(&text),
                Task::Visit(index) => match &self.nodes[index] {
                    JsonNode::Null => output.push_str("null"),
                    JsonNode::Bool(value) => output.push_str(if *value { "true" } else { "false" }),
                    JsonNode::Number(value) => output.push_str(value),
                    JsonNode::String(value) => output.push_str(&serde_json::to_string(value)?),
                    JsonNode::Array(items) => {
                        output.push('[');
                        pending.push(Task::Text("]".into()));
                        for (at, item) in items.iter().enumerate().rev() {
                            pending.push(Task::Visit(*item));
                            if at != 0 {
                                pending.push(Task::Text(",".into()));
                            }
                        }
                    }
                    JsonNode::Object(fields) => {
                        output.push('{');
                        pending.push(Task::Text("}".into()));
                        for (at, (name, value)) in fields.iter().enumerate().rev() {
                            pending.push(Task::Visit(*value));
                            pending.push(Task::Text(format!("{}:", serde_json::to_string(name)?)));
                            if at != 0 {
                                pending.push(Task::Text(",".into()));
                            }
                        }
                    }
                },
            }
            ensure!(
                output.len() <= MAX_TRANSPORT_BYTES,
                "aggregate subtree exceeds transport limit"
            );
        }
        Ok(serde_json::from_str(&output)?)
    }
    fn object(&self, index: usize) -> Result<&[(String, usize)]> {
        match self.nodes.get(index) {
            Some(JsonNode::Object(fields)) => Ok(fields),
            _ => bail!("expected aggregate object"),
        }
    }
    pub(super) fn exact(&self, index: usize, expected: &[&str]) -> Result<()> {
        let fields = self.object(index)?;
        ensure!(
            fields.len() == expected.len()
                && fields
                    .iter()
                    .all(|(name, _)| expected.contains(&name.as_str())),
            "unknown or missing aggregate field"
        );
        Ok(())
    }
    pub(super) fn field(&self, index: usize, name: &str) -> Result<usize> {
        self.object(index)?
            .iter()
            .find_map(|(key, value)| (key == name).then_some(*value))
            .ok_or_else(|| anyhow!("missing aggregate field"))
    }
    fn string(&self, index: usize) -> Result<&str> {
        match self.nodes.get(index) {
            Some(JsonNode::String(value)) => Ok(value),
            _ => bail!("expected aggregate string"),
        }
    }
    pub(super) fn text(&self, index: usize, name: &str) -> Result<&str> {
        self.string(self.field(index, name)?)
    }
    fn array(&self, index: usize) -> Result<&[usize]> {
        match self.nodes.get(index) {
            Some(JsonNode::Array(items)) => Ok(items),
            _ => bail!("expected aggregate array"),
        }
    }
    pub(super) fn items(&self, index: usize, name: &str) -> Result<&[usize]> {
        self.array(self.field(index, name)?)
    }
    pub(super) fn number(&self, index: usize) -> Result<usize> {
        match self.nodes.get(index) {
            Some(JsonNode::Number(value)) => value
                .parse()
                .map_err(|_| anyhow!("aggregate integer outside supported size")),
            _ => bail!("expected aggregate natural number"),
        }
    }
    pub(super) fn natural(&self, index: usize, name: &str) -> Result<usize> {
        self.number(self.field(index, name)?)
    }
}

use super::{
    CAS, Capability, Context, Error, Limits, MAX_TYPED_REQUESTS, Operation, Provider, READ, Result,
    STAGE,
};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const COMMIT: &str = "session.commit";
const KEY_PREFIX: &str = "noctium/";

fn text(row: &Json, field: &str) -> Result<String> {
    row[field]
        .as_str()
        .map(str::to_owned)
        .ok_or(Error::Descriptor)
}

fn rows<'a>(row: &'a Json, field: &str) -> Result<&'a [Json]> {
    row[field]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(Error::Descriptor)
}

pub(crate) struct PrivateStage {
    pub capability: String,
    pub cell: (String, String),
}

pub(crate) fn private_stages(control: &Json) -> Result<Vec<PrivateStage>> {
    let mut stages = Vec::new();
    for function in rows(control, "functions")? {
        let mut blocks = vec![rows(function, "body")?];
        while let Some(block) = blocks.pop() {
            for statement in block {
                match statement["tag"].as_str() {
                    Some("if") => {
                        blocks.push(rows(statement, "no")?);
                        blocks.push(rows(statement, "yes")?);
                    }
                    Some("stage") => stages.push(PrivateStage {
                        capability: text(statement, "capability")?,
                        cell: (text(statement, "key")?, text(statement, "type")?),
                    }),
                    _ => (),
                }
            }
        }
    }
    Ok(stages)
}

fn key_prefix(keys: &BTreeSet<String>) -> Result<String> {
    let Some(first) = keys.first() else {
        return Ok(KEY_PREFIX.into());
    };
    if !first.starts_with(KEY_PREFIX) {
        return Err(Error::Descriptor);
    }
    if keys.len() == 1 {
        return Ok(first.clone());
    }
    let (schema, _) = first.rsplit_once('/').ok_or(Error::Descriptor)?;
    let prefix = format!("{schema}/");
    if prefix == KEY_PREFIX || !keys.iter().all(|key| key.starts_with(&prefix)) {
        return Err(Error::Descriptor);
    }
    Ok(prefix)
}

impl Context {
    pub fn for_control_plan(
        control: &Json,
        namespace: &str,
        base_revision: &str,
        attempt_id: &str,
    ) -> Result<Self> {
        let mut operations = BTreeMap::<String, Operation>::new();
        let mut providers = Vec::new();
        let mut grants = BTreeMap::<String, BTreeSet<String>>::new();
        let mut keys = BTreeMap::<String, BTreeSet<String>>::new();
        for witness in rows(control, "witnesses")? {
            let operation = text(witness, "operation")?;
            let capability = text(witness, "capability")?;
            let mut arguments = BTreeMap::new();
            let mut argument_schema = BTreeMap::new();
            for parameter in rows(witness, "parameters")? {
                argument_schema.insert(text(parameter, "name")?, text(parameter, "type")?);
            }
            let grant = grants.entry(capability.clone()).or_default();
            grant.insert(operation.clone());
            if operation == READ {
                argument_schema.insert("key".into(), "Key".into());
                let key = text(witness, "privateKey")?;
                keys.entry(capability.clone())
                    .or_default()
                    .insert(key.clone());
                arguments.insert("key".into(), json!(key));
            }
            let mut result_schema = text(witness, "resultType")?;
            if operation == READ
                && operations
                    .get(READ)
                    .is_some_and(|prior| prior.result_schema != result_schema)
            {
                result_schema = super::SOURCE_CELL_TYPE.into();
            }
            operations.insert(
                operation.clone(),
                Operation {
                    operation: operation.clone(),
                    argument_schema,
                    result_schema,
                },
            );
            providers.push(Provider {
                input: text(witness, "name")?,
                operation,
                capability,
                arguments,
            });
        }
        for stage in private_stages(control)? {
            grants
                .entry(stage.capability.clone())
                .or_default()
                .insert(STAGE.into());
            keys.entry(stage.capability)
                .or_default()
                .insert(stage.cell.0);
        }
        let mut context =
            Self::with_commit_grant(namespace, base_revision, attempt_id, vec![CAS.into()]);
        for (id, granted) in grants {
            context.capabilities.push(Capability {
                key_prefix: key_prefix(keys.entry(id.clone()).or_default())?,
                id,
                namespace: namespace.into(),
                operations: granted.into_iter().collect(),
            });
        }
        context.operations = operations.into_values().collect();
        context.providers = providers;
        if control["schemaVersion"] == 2 {
            context.limits.requests = MAX_TYPED_REQUESTS;
        }
        Ok(context)
    }

    pub fn for_initial_writes(namespace: &str, base_revision: &str, attempt_id: &str) -> Self {
        Self::with_commit_grant(
            namespace,
            base_revision,
            attempt_id,
            vec![STAGE.into(), CAS.into()],
        )
    }

    fn with_commit_grant(
        namespace: &str,
        base_revision: &str,
        attempt_id: &str,
        operations: Vec<String>,
    ) -> Self {
        Self {
            protocol_version: 1,
            namespace: namespace.into(),
            base_revision: base_revision.into(),
            attempt_id: attempt_id.into(),
            capabilities: vec![Capability {
                id: COMMIT.into(),
                namespace: namespace.into(),
                key_prefix: KEY_PREFIX.into(),
                operations,
            }],
            operations: Vec::new(),
            providers: Vec::new(),
            commit_capability: COMMIT.into(),
            limits: Limits::default(),
        }
    }
}

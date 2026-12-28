use super::{CAS, Capability, Context, Error, Limits, Operation, Provider, READ, Result, STAGE};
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

impl Context {
    pub fn for_control_plan(
        control: &Json,
        namespace: &str,
        base_revision: &str,
        attempt_id: &str,
    ) -> Result<Self> {
        let mut operations = BTreeMap::new();
        let mut providers = Vec::new();
        let mut grants = BTreeMap::<String, BTreeSet<String>>::new();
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
                arguments.insert("key".into(), json!(text(witness, "privateKey")?));
                grant.insert(STAGE.into());
            }
            operations.insert(
                operation.clone(),
                Operation {
                    operation: operation.clone(),
                    argument_schema,
                    result_schema: text(witness, "resultType")?,
                },
            );
            providers.push(Provider {
                input: text(witness, "name")?,
                operation,
                capability,
                arguments,
            });
        }
        let mut context = Self::for_initial_writes(namespace, base_revision, attempt_id);
        for (id, granted) in grants {
            context.capabilities.push(Capability {
                id,
                namespace: namespace.into(),
                key_prefix: KEY_PREFIX.into(),
                operations: granted.into_iter().collect(),
            });
        }
        context.operations = operations.into_values().collect();
        context.providers = providers;
        Ok(context)
    }

    pub fn for_initial_writes(namespace: &str, base_revision: &str, attempt_id: &str) -> Self {
        Self {
            protocol_version: 1,
            namespace: namespace.into(),
            base_revision: base_revision.into(),
            attempt_id: attempt_id.into(),
            capabilities: vec![Capability {
                id: COMMIT.into(),
                namespace: namespace.into(),
                key_prefix: KEY_PREFIX.into(),
                operations: vec![STAGE.into(), CAS.into()],
            }],
            operations: Vec::new(),
            providers: Vec::new(),
            commit_capability: COMMIT.into(),
            limits: Limits::default(),
        }
    }
}

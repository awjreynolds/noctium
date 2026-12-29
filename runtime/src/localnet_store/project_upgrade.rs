use super::*;
use project_session::Authority;

pub(super) fn refusal(reason: impl Into<String>) -> Refusal {
    Refusal::Assertion(reason.into())
}

fn compare_plans(old: &[u8], new: &[u8]) -> Result<(), String> {
    fn fields(bytes: &[u8]) -> Result<BTreeMap<String, &serde_json::value::RawValue>, String> {
        serde_json::from_slice(bytes)
            .map_err(|_| "Invalid compiled plan. Rebuild both versions.".into())
    }
    let prior = fields(old)?;
    let next = fields(new)?;
    for field in [
        "contractName",
        "target",
        "targetProfile",
        "stateLayout",
        "state",
        "constructor",
        "opaqueBytesCodec",
    ] {
        if prior.get(field).map(|v| v.get()) != next.get(field).map(|v| v.get()) {
            return Err(format!(
                "{field} changed. Restore the recorded declaration or use deploy --new."
            ));
        }
    }
    Ok(())
}

fn compatible(prior: &Contract, next: &Contract) -> Result<(), String> {
    for (left, right, action) in [(prior, next, "removed"), (next, prior, "added")] {
        for name in left.operations.keys() {
            if !right.operations.contains_key(name) {
                return Err(format!(
                    "Operation {name} {action}. Restore the operation list or use deploy --new."
                ));
            }
        }
    }
    for (name, old) in prior.bundles.iter() {
        let new = next
            .bundles
            .operation(name)
            .ok_or("Missing operation. Rebuild the project.")?;
        let invalid = |_| "Missing compiled plan. Rebuild the project.";
        for role in [Role::Plan, Role::Metadata] {
            compare_plans(
                old.file(role).map_err(invalid)?,
                new.file(role).map_err(invalid)?,
            )?;
        }
        if old.file(Role::Profile).map_err(invalid)? != new.file(Role::Profile).map_err(invalid)? {
            return Err("Target profile changed. Restore the target or use deploy --new.".into());
        }
    }
    if prior.private_cells()? != next.private_cells()? {
        return Err(
            "Private names or types changed. Restore the private declarations or use deploy --new."
                .into(),
        );
    }
    Ok(())
}

pub(super) fn checked_bundles(prepared: &Prepared) -> Result<ContractBundleSet, Refusal> {
    let bundles = prepared.contract.reload(&prepared.sources)?;
    for (name, bundle) in bundles.iter() {
        let k = prepared.contract.operation(name).map_err(internal)?.k;
        bundle
            .check_keys(prepared.proving.circuit(k)?)
            .map_err(|_| refusal("Verifier differs from its circuit. Rebuild the project."))?;
    }
    Ok(bundles)
}

impl<Host> LiveProject<Host> {
    pub(super) async fn upgrade(
        &self,
        prepared: &Prepared,
        deployment: &Deployment,
        journal: &PrivateState<'_>,
    ) -> Result<(SubmissionAttempt, host::Runtime), Refusal> {
        let revision = deployment.revisions.last().ok_or(Refusal::Internal)?;
        let prior = Contract::new(
            retained_bundles::load(&self.session, &revision.bundle).map_err(refusal)?,
        )
        .map_err(refusal)?;
        compatible(&prior, &prepared.contract).map_err(refusal)?;
        let next = checked_bundles(prepared)?;
        let original = journal
            .attempt(&deployment.attempt)
            .await
            .map_err(internal)?;
        let latest = journal
            .attempt(&deployment.last_attempt)
            .await
            .map_err(internal)?;
        let mut rng = StdRng::from_entropy();
        let snapshot = self.node.sync().map_err(internal)?;
        let ttl = Self::expires(&snapshot);
        let target = WitnessContractTarget::project_revision(
            prior.bundles,
            &revision.bundle,
            &original,
            &latest,
            revision.authority.native().map_err(refusal)?,
            ttl,
            &mut rng,
        )
        .map_err(refusal)?;
        let current = committed_state(&target, &latest, &deployment.latest, &snapshot)?;
        let (intent, expected, changes) = target
            .project_update(
                current,
                &snapshot,
                &next,
                ttl,
                &Authority::owner(),
                &mut rng,
            )
            .map_err(refusal)?;
        let action = crate::native_client::proofless_maintenance(&intent).map_err(internal)?;
        let bound = self
            .bind(TransactionSource::Action(&action), &prepared.proving)
            .await?;
        if bound.expected_state() != expected {
            return Err(refusal(
                "The predicted update changed. Check the deployment and retry.",
            ));
        }
        self.changes.set(changes).map_err(internal)?;
        let id = attempt_id();
        let namespace = namespace(&deployment.address);
        let base = journal.revision(&namespace).map_err(internal)?;
        let runtime = host::Runtime::new(
            Context::for_initial_writes(&namespace, &base, &id),
            &BTreeMap::new(),
            deployment.address.clone(),
            "__noctium_maintenance".into(),
        )
        .map_err(internal)?;
        finish(bound, &id, runtime)
    }
}

pub(super) async fn verify_report(
    request: &Request,
    host: &impl ProjectHost,
    network: &Network,
    address: &str,
    owner: &str,
    connect: impl FnOnce(&Network) -> Result<Node, String>,
) -> Result<Json, String> {
    if !crate::client::canonical_hash(address) {
        return Err("Invalid contract address. Check the report.".into());
    }
    let authority: Authority =
        serde_json::from_str(owner).map_err(|_| "Invalid report authority.")?;
    let authority = authority.native()?;
    let (contract, sources) = built_contract(&request.bundles)?;
    let prepared = Prepared::new(contract, &Command::Upgrade, request, sources).await?;
    let bundles = checked_bundles(&prepared)
        .map_err(|_| "Cannot derive the reported verifier keys. Rebuild the project.")?;
    host.node()?.check(network)?;
    let node = connect(network)?;
    wait_for_current_block(&node)?;
    let head = node
        .finalized_contract_state(address)
        .map_err(node_message)?;
    WitnessContractTarget::check_revision(&bundles, &head.bytes, &authority)?;
    Ok(json!({"height":head.height.to_string(),"hash":head.block_hash}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bundles::Fixture;

    const CHANGED: &str = " changed. Restore the recorded declaration or use deploy --new.";

    #[test]
    fn project_upgrade_checks_each_declaration_byte() {
        let plan = json!({
            "contractName":"Test","target":"local","targetProfile":{"ledger":10,"zkir":4},
            "stateLayout":{"kind":"array","width":2},
            "state":[{"name":"x","type":"UInt","sealed":true},{"name":"y","type":"UInt"}],
            "constructor":{"params":["x"],"body":[{"value":1}]},"opaqueBytesCodec":"bytes"
        });
        let bytes = serde_json::to_vec(&plan).unwrap();
        let check = |fault: Json| {
            let altered = serde_json::to_vec(&fault).unwrap();
            for (old, new) in [(&bytes, &altered), (&altered, &bytes)] {
                let refused = compare_plans(old, new).unwrap_err();
                assert!(refused.ends_with(CHANGED), "{refused}");
            }
        };
        fn faults(value: &Json, emit: &mut dyn FnMut(Json)) {
            match value {
                Json::Object(fields) => {
                    let mut added = value.clone();
                    added["added"] = json!(1);
                    emit(added);
                    for (name, child) in fields {
                        let mut removed = value.clone();
                        removed.as_object_mut().unwrap().remove(name);
                        emit(removed);
                        faults(child, &mut |changed| {
                            let mut copy = value.clone();
                            copy[name] = changed;
                            emit(copy)
                        });
                    }
                }
                Json::Array(items) => {
                    let mut added = value.clone();
                    added.as_array_mut().unwrap().push(Json::Null);
                    emit(added);
                    for (index, child) in items.iter().enumerate() {
                        let mut removed = value.clone();
                        removed.as_array_mut().unwrap().remove(index);
                        emit(removed);
                        faults(child, &mut |changed| {
                            let mut copy = value.clone();
                            copy[index] = changed;
                            emit(copy)
                        });
                    }
                }
                _ => emit(Json::Null),
            }
        }
        for (key, value) in plan.as_object().unwrap() {
            let mut removed = plan.clone();
            removed.as_object_mut().unwrap().remove(key);
            check(removed);
            faults(value, &mut |changed| {
                let mut copy = plan.clone();
                copy[key] = changed;
                check(copy)
            });
        }
        let mut reordered = plan.clone();
        reordered["state"].as_array_mut().unwrap().reverse();
        check(reordered);
        let spaced = plan.to_string().replace("[{", "[ {");
        let refused = compare_plans(&bytes, spaced.as_bytes()).unwrap_err();
        assert!(refused.ends_with(CHANGED), "{refused}");
        let mut body = plan.clone();
        body["guards"] = json!([false]);
        compare_plans(&bytes, &serde_json::to_vec(&body).unwrap()).unwrap();
    }

    #[test]
    fn project_upgrade_refuses_added_removed_or_private_fields() {
        let make = |names: &[(&str, usize)]| {
            let fixture = Fixture::new();
            fixture.assemble_with_conditions(names);
            Contract::new(
                ContractBundleSet::new(names.iter().map(|(n, _)| fixture.verified(n)).collect())
                    .unwrap(),
            )
            .unwrap()
        };
        let one = make(&[("a", 1)]);
        let two = make(&[("a", 1), ("b", 1)]);
        assert!(compatible(&one, &two).unwrap_err().contains("b added"));
        assert!(compatible(&two, &one).unwrap_err().contains("b removed"));
        let mut changed = make(&[("a", 2)]);
        compatible(&one, &changed).unwrap();
        changed.operations.get_mut("a").unwrap().control = Some(
            json!({"witnesses":[],"functions":[{"body":[{"tag":"stage","capability":"Test",
                "key":"noctium/Test/x","type":"UInt"}]}]}),
        );
        assert_eq!(
            compatible(&one, &changed),
            Err("Private names or types changed. Restore the private declarations or use deploy --new.".into())
        );
    }
}

// The temporary token driver embeds the same fresh artifacts used by this test.
#[test]
fn delegated_burn_checks_spender_escrow_and_supply() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "burnFrom");
    let circuit = generated_circuit(&dir, "burnFrom");
    let control = generated_control(&dir, "burnFrom");
    let owner_secret = [17u8; 32];
    let spender_secret = [18u8; 32];
    let owner_encryption = [7u8; 32];
    let spender_encryption = [8u8; 32];
    let owner = account_id(&owner_secret);
    let spender = account_id(&spender_secret);
    let owner_scalar = encryption_scalar(&owner_encryption);
    let spender_scalar = encryption_scalar(&spender_encryption);
    let owner_pk = EmbeddedGroupAffine::generator() * owner_scalar;
    let spender_pk = EmbeddedGroupAffine::generator() * spender_scalar;
    let ready = approval_start(
        &dir,
        &owner_secret,
        &spender_secret,
        &owner_encryption,
        &spender_encryption,
    )?;
    let owner_balance = |snapshot: &ChargedState<Db>| {
        ciphertext_from_fields(&map_record(&plan, snapshot, "balances", &owner), 0)
    };
    let (state, _) = run_entry(
        "approve",
        approve_inputs(&plan, &ready, &owner, &spender, spender_pk, 5, false),
        &owner_secret,
        &owner_encryption,
        &[[0x35; 32]],
        Some(owner_balance(&ready)),
        5,
        &ready,
    )
    .map_err(anyhow::Error::msg)?;
    let balance = owner_balance(&state);
    let escrow = |snapshot: &ChargedState<Db>| {
        escrow_ciphertexts(&escrow_record(&plan, snapshot, &owner, &spender))
    };
    let (spender_ct, owner_ct, memo) = escrow(&state);
    assert_eq!(decrypt_small(balance, owner_scalar, 64), 7);
    assert_eq!(decrypt_small(spender_ct, spender_scalar, 64), 5);
    assert_eq!(decrypt_small(owner_ct, owner_scalar, 64), 5);
    assert_eq!(decrypt_owner_memo(memo, owner_scalar, 64), 5);
    assert_eq!(view("totalSupply", None, &state)["supply"], "12");

    let mut fixture = std::env::var_os("NOCTIUM_BURN_FROM_FIXTURE").map(|path| {
        let initial = escrow_record(&plan, &state, &owner, &spender);
        (
            path,
            burn_fixture::Trace::new(owner, spender, owner_pk, spender_pk, initial),
        )
    });
    let seed = [0x39; 32];
    let inputs = |amount, epoch| {
        collect_native_inputs_result(
            "burnFrom",
            &control,
            escrow_spend_inputs(&plan, &state, &owner, &spender, owner_pk, amount, epoch),
            &spender_secret,
            &spender_encryption,
            &[seed],
            Some(spender_ct),
            6,
        )
    };
    let execute = |candidate: &Plan, args: &BTreeMap<String, Json>, snapshot: &ChargedState<Db>| {
        prepare(
            candidate,
            args,
            snapshot,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    // Supply and the owner's liquid balance both exceed the escrow limit.
    let failure = inputs(6, 1).expect_err("escrow overspend passed witness collection");
    let status: Json = serde_json::from_str(&failure)?;
    assert_eq!(status["status"], "failed");
    assert_eq!(status["error"]["code"], "execution_rejected");
    for amount in [0, 2, 5] {
        let args = inputs(amount, 1).map_err(anyhow::Error::msg)?;
        let execution = execute(&plan, &args, &state)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["caller"], bytes(&spender));
        if let Some((_, trace)) = &mut fixture {
            trace.record(&plan, &state, &args, &execution)?;
        }
        let after = &execution.after.state;
        let (spent, owned, memo) = escrow(after);
        assert_eq!(decrypt_small(spent, spender_scalar, 64), 5 - amount);
        assert_eq!(decrypt_small(owned, owner_scalar, 64), 5 - amount);
        assert_eq!(decrypt_owner_memo(memo, owner_scalar, 64), 5 - amount);
        assert_eq!(
            view("totalSupply", None, after)["supply"],
            (12 - amount).to_string()
        );
        assert_eq!(
            escrow_spend_epoch_record(&plan, after, &owner, &spender),
            vec![Fr::from(1u64)]
        );
        for map in ["balances", "pending"] {
            for account in [&owner, &spender] {
                assert_eq!(
                    map_record(&plan, after, map, account),
                    map_record(&plan, &state, map, account)
                );
            }
        }
        if amount == 2 {
            assert_rejects_spend_overspend(&plan, &circuit, &args, &state, 6);
            let reject = |candidate: &noctium_runtime::Execution, reason: &str| {
                let error = check(candidate, &circuit).expect_err(reason);
                assert_eq!(
                    error.to_string(),
                    "native circuit assertion or preimage check failed",
                    "{reason} failed at an unrelated boundary"
                );
            };
            // Each mutation starts from the accepted spender witness.
            for (input, expected, replacement) in [
                ("$helper9", spender_secret, owner_secret),
                ("$helper11", spender_encryption, owner_encryption),
            ] {
                let mut changed = args.clone();
                assert_eq!(
                    changed.insert(input.into(), bytes(&replacement)),
                    Some(bytes(&expected))
                );
                reject(&execute(&plan, &changed, &state)?, input);
            }

            assert_escrow_key_binding(
                &plan, &circuit, &state, &args, owner, spender, owner_pk, spender_pk,
            )?;
            let StateValue::Array(root) = state.get_ref() else {
                panic!("expected root array")
            };
            // Keep the approved witness and both map keys. Replace one stored
            // point at a time with its counterpart from the other ciphertext.
            let escrow_slot = plan
                .state
                .iter()
                .position(|slot| slot.name == "escrow")
                .unwrap();
            let StateValue::Map(owners) = root.get(escrow_slot).unwrap() else {
                panic!("expected escrow owner map")
            };
            let StateValue::Map(spenders) = &*owners.get(&AlignedValue::from(owner)).unwrap()
            else {
                panic!("expected escrow spender map")
            };
            let StateValue::Cell(record) = &*spenders.get(&AlignedValue::from(spender)).unwrap()
            else {
                panic!("expected escrow cell")
            };
            let original = escrow_record(&plan, &state, &owner, &spender);
            for (offset, source, reason) in [
                (0, 4, "mismatched spender C1"),
                (2, 6, "mismatched spender C2"),
                (4, 0, "mismatched owner C1"),
                (6, 2, "mismatched owner C2"),
            ] {
                let mut replaced = (**record).clone();
                replaced.value.0[offset..offset + 2]
                    .clone_from_slice(&record.value.0[source..source + 2]);
                let cell = StateValue::Cell(storage::arena::Sp::new(replaced));
                let child = StateValue::Map(spenders.insert(spender.into(), cell));
                let tree = StateValue::Map(owners.insert(owner.into(), child));
                let changed =
                    ChargedState::new(StateValue::Array(root.insert(escrow_slot, tree).unwrap()));
                let mut expected = original.clone();
                expected.copy_within(source..source + 2, offset);
                assert_ne!(original, expected);
                assert_eq!(escrow_record(&plan, &changed, &owner, &spender), expected);
                reject(&execute(&plan, &args, &changed)?, reason);
            }

            let mut owner_return = plan.clone();
            owner_return.returns[0].expression = noctium_runtime::Expr::Reference {
                name: "fromAddress".into(),
            };
            let changed = execute(&owner_return, &args, &state)?;
            assert_ne!(owner, spender);
            assert_eq!(changed.returns_json()["caller"], bytes(&owner));
            reject(&changed, "owner returned instead of spender");

            let skipped = inputs(amount, 2).map_err(anyhow::Error::msg)?;
            reject(&execute(&plan, &skipped, &state)?, "skipped spend epoch");

            // Continue from the actual post-burn ledger. Supply is still 10,
            // but the spender has only 3 left under the same approval.
            let second = collect_native_inputs_result(
                "burnFrom",
                &control,
                escrow_spend_inputs(&plan, after, &owner, &spender, owner_pk, 3, 2),
                &spender_secret,
                &spender_encryption,
                &[[0x3a; 32]],
                Some(spent),
                7,
            )
            .map_err(anyhow::Error::msg)?;
            let final_run = execute(&plan, &second, after)?;
            assert_eq!(check(&final_run, &circuit)?, final_run.activity_schedule);
            assert_eq!(final_run.returns_json()["caller"], bytes(&spender));
            if let Some((_, trace)) = &mut fixture {
                trace.record(&plan, after, &second, &final_run)?;
            }
            let srs = std::env::var_os("NOCTIUM_BURN_FROM_PROOF_SRS").ok_or_else(|| {
                anyhow::anyhow!(
                    "missing input: set NOCTIUM_BURN_FROM_PROOF_SRS to the K16 parameter file bls_midnight_2p16"
                )
            })?;
            prove_burn_history(
                &circuit,
                &state,
                &execution,
                &final_run,
                std::path::Path::new(&srs),
            )?;
            let end = &final_run.after.state;
            let (spent_end, owned_end, memo_end) = escrow(end);
            assert_eq!(decrypt_small(spent_end, spender_scalar, 64), 0);
            assert_eq!(decrypt_small(owned_end, owner_scalar, 64), 0);
            assert_eq!(decrypt_owner_memo(memo_end, owner_scalar, 64), 0);
            assert_eq!(view("totalSupply", None, end)["supply"], "7");
            assert_eq!(
                escrow_spend_epoch_record(&plan, end, &owner, &spender),
                vec![Fr::from(2u64)]
            );
            assert_rejects_spend_overspend(&plan, &circuit, &second, after, 4);
            let mut stale = second.clone();
            assert_eq!(
                stale.insert("$helper18".into(), json!("5")),
                Some(json!("3"))
            );
            reject(&execute(&plan, &stale, after)?, "stale pre-burn allowance");
        }
    }
    if let Some((path, trace)) = fixture {
        serde_json::to_writer(std::fs::File::create_new(path)?, &trace)?;
    }
    Ok(())
}

// Finite Midnight oracle calls for the Lean replay of this synthetic history.
// No provider logs or arbitrary witness inputs enter the export.
mod burn_fixture {
    use super::*;
    use transient_crypto::curve::EmbeddedGroupAffine as Point;
    use transient_crypto::repr::FieldRepr;

    type Pair = [String; 2];

    #[derive(Default, serde::Serialize)]
    #[serde(rename_all = "camelCase")]
    pub(super) struct Trace {
        owner: [u8; 32],
        spender: [u8; 32],
        owner_key: Pair,
        spender_key: Pair,
        initial: Vec<String>,
        cases: Vec<Json>,
        hashes: BTreeSet<(Vec<u8>, [u8; 32])>,
        generator: BTreeSet<(String, Pair)>,
        mul: BTreeSet<(Pair, String, Pair)>,
        add: BTreeSet<(Pair, Pair, Pair)>,
        neg: BTreeSet<(Pair, Pair)>,
        points: BTreeSet<Pair>,
    }

    fn pair(p: Point) -> Pair {
        coordinates(p).map(field_decimal)
    }

    fn decimal(n: EmbeddedFr) -> String {
        field_decimal(Fr::try_from(n).expect("Jubjub scalar fits Native"))
    }

    impl Trace {
        pub(super) fn new(
            owner: [u8; 32],
            spender: [u8; 32],
            owner_pk: Point,
            spender_pk: Point,
            initial: Vec<Fr>,
        ) -> Self {
            assert_eq!(initial.len(), 11);
            Self {
                owner,
                spender,
                owner_key: pair(owner_pk),
                spender_key: pair(spender_pk),
                initial: initial.into_iter().map(field_decimal).collect(),
                ..Self::default()
            }
        }

        fn hash(&mut self, parts: &[&[u8]]) -> [u8; 32] {
            let input = parts.concat();
            let digest = base_crypto::hash::persistent_hash(&input).0;
            self.hashes.insert((input, digest));
            digest
        }

        fn scalar(&mut self, parts: &[&[u8]]) -> EmbeddedFr {
            EmbeddedFr::from_le_bytes(&self.hash(parts)[..31]).unwrap()
        }

        fn point(&mut self, p: Point) -> Pair {
            let [x, y] = coordinates(p);
            assert_eq!(Point::new(x, y), Some(p));
            let result = [x, y].map(field_decimal);
            self.points.insert(result.clone());
            result
        }

        fn generator(&mut self, n: EmbeddedFr) -> Point {
            let p = Point::generator() * n;
            let out = self.point(p);
            self.generator.insert((decimal(n), out));
            p
        }

        fn mul(&mut self, p: Point, n: EmbeddedFr) -> Point {
            let result = p * n;
            let out = self.point(result);
            self.mul.insert((pair(p), decimal(n), out));
            result
        }

        fn add(&mut self, a: Point, b: Point) -> Point {
            let result = a + b;
            let out = self.point(result);
            self.add.insert((pair(a), pair(b), out));
            result
        }

        fn neg(&mut self, p: Point) -> Point {
            let result = -p;
            let out = self.point(result);
            self.neg.insert((pair(p), out));
            result
        }

        fn check_opening(&mut self, ct: Ciphertext, secret: EmbeddedFr, amount: u64) {
            let shared = self.mul(ct.c1, secret);
            let inverse = self.neg(shared);
            let plain = self.add(ct.c2, inverse);
            assert_eq!(plain, self.generator(EmbeddedFr::from(amount)));
        }

        fn debit(&mut self, ct: Ciphertext, pk: Point, amount: Point, r: EmbeddedFr) -> Ciphertext {
            let mask = self.generator(r);
            let inverse = self.neg(mask);
            let c1 = self.add(ct.c1, inverse);
            let shared = self.mul(pk, r);
            let masked = self.add(amount, shared);
            let negative = self.neg(masked);
            let c2 = self.add(ct.c2, negative);
            Ciphertext { c1, c2 }
        }

        // Keep each call separate so a later settlement cannot supply a
        // missing answer when Lean replays the earlier call.
        pub(super) fn direct(
            plan: &Plan,
            before: &ChargedState<Db>,
            args: &BTreeMap<String, Json>,
            after: &ChargedState<Db>,
        ) -> anyhow::Result<Json> {
            let mut trace = Self::default();
            let octets = |name: &str| -> serde_json::Result<[u8; 32]> {
                serde_json::from_value(args[name]["values"].clone())
            };
            let account = octets("accountId")?;
            let identity = octets("$helper6")?;
            let opening = octets("$helper8")?;
            let seed = octets("$helper10")?;
            let amount: u64 = args["value"].as_str().unwrap().parse()?;
            let balance: u64 = args["$helper14"].as_str().unwrap().parse()?;
            let remaining = balance
                .checked_sub(amount)
                .ok_or_else(|| anyhow::anyhow!("negative direct burn balance"))?;
            anyhow::ensure!(identity == [17; 32] && opening == [7; 32]);
            assert_eq!(trace.hash(&[&identity]), account);
            let secret = trace.scalar(&[&tag("ElGamal:secretToScalar"), &opening]);
            let randomizer = trace.scalar(&[&seed, &tag("debit_balance")]);
            let key = map_record(plan, before, "encryptionKeys", &account);
            let pk = point_from_coordinates(key[0], key[1]);
            let zero = point_from_coordinates(Fr::from(0u64), Fr::from(1u64));
            trace.point(zero);
            assert_eq!(trace.generator(secret), pk);
            assert_ne!(pk, zero);
            assert_ne!(randomizer, EmbeddedFr::from(0u64));
            let prior = ciphertext_from_fields(&map_record(plan, before, "balances", &account), 0);
            let mut coordinates = BTreeMap::new();
            insert_ciphertext_inputs(&mut coordinates, "balance", prior);
            for (name, value) in coordinates {
                assert_eq!(args[&name], value, "direct burn {name}");
            }
            trace.point(prior.c1);
            trace.point(prior.c2);
            trace.check_opening(prior, secret, balance);
            let value = trace.generator(EmbeddedFr::from(amount));
            let next = trace.debit(prior, pk, value, randomizer);
            trace.check_opening(next, secret, remaining);
            assert_ciphertext(plan, after, "balances", &account, next);
            Ok(json!({
                "hashes": trace.hashes,
                "generator": trace.generator,
                "mul": trace.mul,
                "neg": trace.neg,
                "add": trace.add,
                "points": trace.points
            }))
        }

        pub(super) fn record(
            &mut self,
            plan: &Plan,
            before: &ChargedState<Db>,
            args: &BTreeMap<String, Json>,
            execution: &noctium_runtime::Execution,
        ) -> anyhow::Result<()> {
            let number = |name: &str| -> anyhow::Result<u64> {
                Ok(args[name]
                    .as_str()
                    .ok_or_else(|| anyhow::anyhow!("missing {name}"))?
                    .parse()?)
            };
            let octets = |name: &str| -> serde_json::Result<[u8; 32]> {
                serde_json::from_value(args[name]["values"].clone())
            };
            let owner = octets("fromAddress")?;
            let spender = octets("spenderId")?;
            let amount = number("value")?;
            let epoch = number("spendEpoch")?;
            let balance = number("$helper18")?;
            let seed = octets("$helper21")?;
            let identity = octets("$helper9")?;
            let opening = octets("$helper11")?;
            anyhow::ensure!(identity == [18; 32] && opening == [8; 32]);
            anyhow::ensure!(owner == self.owner && spender == self.spender);
            anyhow::ensure!(self.hash(&[&identity]) == spender);
            let secret = self.scalar(&[&tag("ElGamal:secretToScalar"), &opening]);
            let spender_pk = self.generator(secret);
            let key = map_record(plan, before, "encryptionKeys", &owner);
            let owner_pk = point_from_coordinates(key[0], key[1]);
            assert_eq!(self.point(owner_pk), self.owner_key);
            assert_eq!(pair(spender_pk), self.spender_key);
            assert_record(
                plan,
                before,
                "encryptionKeys",
                &spender,
                &coordinates(spender_pk),
            );
            let (spent, owned, prior_memo) =
                escrow_ciphertexts(&escrow_record(plan, before, &owner, &spender));
            for p in [spent.c1, spent.c2, owned.c1, owned.c2, prior_memo.ephemeral] {
                self.point(p);
            }
            let epoch_bytes = Fr::from(epoch).as_le_bytes();
            let [spender_r, owner_r, memo_r] = [
                "spend_escrow_spender",
                "spend_escrow_owner",
                "spend_owner_memo",
            ]
            .map(|label| self.scalar(&[&seed, &tag(label), &owner, &spender, &epoch_bytes]));
            self.check_opening(spent, secret, balance);
            let value = self.generator(EmbeddedFr::from(amount));
            let spent = self.debit(spent, spender_pk, value, spender_r);
            let owned = self.debit(owned, owner_pk, value, owner_r);
            let ephemeral = self.generator(memo_r);
            let shared = self.mul(owner_pk, memo_r);
            let [x, y] = coordinates(shared);
            let first = self.hash(&[&x.as_le_bytes(), &y.as_le_bytes()]);
            let digest = self.hash(&[&first, &tag("OZ_CFT_escrow_owner_v1")]);
            let remaining = balance
                .checked_sub(amount)
                .ok_or_else(|| anyhow::anyhow!("negative escrow"))?;
            let memo = Memo {
                ephemeral,
                amount: Fr::from(remaining) + Fr::from_le_bytes(&digest[..31]).unwrap(),
            };
            self.check_opening(spent, secret, remaining);
            let after = &execution.after.state;
            assert_escrow(plan, after, &owner, &spender, spent, owned, memo);
            let record: Vec<_> = escrow_record(plan, after, &owner, &spender)
                .into_iter()
                .map(field_decimal)
                .collect();
            let supply: u64 = view("totalSupply", None, after)["supply"]
                .as_str()
                .unwrap()
                .parse()?;
            let caller: [u8; 32] =
                serde_json::from_value(execution.returns_json()["caller"]["values"].clone())?;
            // Only the deterministic test identities, amounts and seeds above
            // enter these temporary tapes. Never collect an external preimage.
            let fields = |values: &[Fr]| {
                values
                    .iter()
                    .copied()
                    .map(field_decimal)
                    .collect::<Vec<_>>()
            };
            let groups: Vec<Vec<Fr>> = execution
                .program
                .iter()
                .map(|op| {
                    let mut group = Vec::new();
                    op.field_repr(&mut group);
                    group
                })
                .collect();
            assert!(groups
                .iter()
                .flatten()
                .eq(execution.preimage.public_transcript_inputs.iter()));
            self.cases.push(json!({
                "activeGroups":groups.iter().map(|g| fields(g)).collect::<Vec<_>>(),
                "skips":execution.activity_schedule,
                "publicTape":fields(&execution.preimage.public_transcript_outputs),
                "privateTape":fields(&execution.preimage.private_transcript),
                "amount":amount, "epoch":epoch, "balance":balance, "seed":seed,
                "after":record, "supply":supply, "caller":caller
            }));
            Ok(())
        }
    }
}

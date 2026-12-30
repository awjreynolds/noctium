/// One event row in the shape that the runtime metadata decodes to.
fn event_row(phase: (&str, u128), pallet: &str, name: &str) -> ScaleValue<u32> {
    let variant = |name: &str, value| {
        ScaleValue::unnamed_variant(name.to_owned(), [value]).map_context(|()| 0)
    };
    let number = ScaleValue::u128(phase.1);
    let nested = ScaleValue::unnamed_variant(name.to_owned(), []);
    ScaleValue {
        value: ValueDef::Composite(Composite::Named(vec![
            ("phase".into(), variant(phase.0, number)),
            ("event".into(), variant(pallet, nested)),
        ])),
        context: 0,
    }
}

#[test]
fn only_an_applied_transaction_of_the_same_extrinsic_took_effect() {
    let apply = |index| ("ApplyExtrinsic", index);
    let events = ScaleValue {
        value: ValueDef::Composite(Composite::Unnamed(vec![
            event_row(("Initialization", 4), "Midnight", "TxApplied"),
            event_row(apply(4), "Midnight", "ContractCall"),
            event_row(apply(4), "Midnight", "TxApplied"),
            event_row(apply(5), "Midnight", "TxPartialSuccess"),
            event_row(apply(6), "Midnight", "TxRejected"),
            event_row(apply(7), "System", "TxApplied"),
            event_row(("Initialization", 8), "Midnight", "TxApplied"),
        ])),
        context: 0,
    };
    let expected = [
        (3, false),
        (4, true),
        (5, true),
        (6, false),
        (7, false),
        (8, false),
    ];
    for (index, applied) in expected {
        assert_eq!(took_effect(&events, index).unwrap(), applied, "{index}");
    }
    assert_eq!(midnight_events(&events, 4).unwrap().len(), 2);
    assert_eq!(
        took_effect(&ScaleValue::u128(1).map_context(|()| 0), 0),
        Err(Error::Metadata)
    );
}

#[test]
fn header_number_reads_hex_and_refuses_invalid_heights() {
    use super::headers::block_number;

    assert_eq!(block_number(&json!({"number":"0x2a"})), Ok(42));
    for header in [
        json!({}),
        json!({"number":"0x10000000000000000"}),
        json!({"number":"0xzz"}),
    ] {
        assert_eq!(block_number(&header), Err(Error::Response));
    }
}

#[test]
fn a_node_behind_the_replayed_snapshot_is_refused() {
    let known = Some((10, "a".to_owned()));
    refused(check_observed_head(known.clone(), 9, "b"), "Replay");
    refused(check_observed_head(known.clone(), 10, "b"), "Replay");
    check_observed_head(known.clone(), 10, "a").unwrap();
    check_observed_head(known, 11, "b").unwrap();
    check_observed_head(None, 1, "b").unwrap();
}

#[test]
fn only_an_applied_exact_copy_is_an_inclusion() {
    let apply = |index| ("ApplyExtrinsic", index);
    let events = ScaleValue {
        value: ValueDef::Composite(Composite::Unnamed(vec![
            event_row(apply(1), "Midnight", "TxRejected"),
            event_row(apply(2), "Midnight", "TxPartialSuccess"),
            event_row(apply(4), "Midnight", "TxApplied"),
        ])),
        context: 0,
    };
    let encoded = |text: &str| json!(format!("0x{}", hex::encode(text)));
    let block = [encoded("other"), encoded("same"), encoded("same"), json!(7)];
    assert_eq!(exact_copies(&block, b"same"), [1, 2]);
    assert!(exact_copies(&block, b"absent").is_empty());
    // A rejected copy, or one without any outcome event, leaves the attempt pending.
    assert_eq!(applied_copy(&events, &[1]).unwrap(), None);
    assert_eq!(applied_copy(&events, &[3]).unwrap(), None);
    assert_eq!(applied_copy(&events, &[1, 2, 3]).unwrap(), Some(2));
    // The ledger cannot apply the same transaction twice.
    assert_eq!(applied_copy(&events, &[2, 4]), Err(Error::Replay));
}

#[test]
fn an_unrelated_undecodable_transaction_matters_only_without_an_exact_match() {
    use CarriedIntent::{No, NotApplied};
    let chain = || ChainIdentity {
        network_id: "undeployed".into(),
        genesis: "1".repeat(64),
        spec_version: 1,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
    };
    let applied = || {
        Ok(CarriedIntent::Applied(Box::new(OutcomeEvidence::Merged {
            transaction: String::new(),
            inclusion: Inclusion {
                chain: chain(),
                block_hash: "2".repeat(64),
                height: 21,
                finalized_hash: "3".repeat(64),
                finalized_height: 22,
            },
        })))
    };
    let absence = || Absence {
        chain: chain(),
        after_height: 20,
        finalized_hash: "3".repeat(64),
        finalized_height: 22,
        block_time: 1,
    };
    let merged = |settled| {
        matches!(
            settled,
            Ok(ObservationReport::Outcome(OutcomeEvidence::Merged { .. }))
        )
    };
    let search = |results: Vec<Result<CarriedIntent>>| {
        let mut search = IntentSearch::default();
        for next in results {
            search.note(next);
        }
        search
    };
    let undecodable = || Err(Error::Response);
    let exact = settle_scan(None, search(vec![applied()]), None).unwrap();
    assert!(merged(settle_scan(
        Some(exact),
        search(vec![undecodable()]),
        Some(absence()),
    )));
    for conclusive in [
        vec![Ok(No), applied(), Ok(No)],
        vec![undecodable(), applied()],
        vec![applied(), undecodable()],
        vec![Ok(NotApplied), applied()],
    ] {
        assert!(merged(settle_scan(
            None,
            search(conclusive),
            Some(absence())
        )));
    }
    assert!(matches!(
        settle_scan(None, search(vec![Ok(No), Ok(No)]), None),
        Ok(ObservationReport::Pending)
    ));
    for expired in [None, Some(absence())] {
        let undecided = search(vec![undecodable(), Ok(No), Err(Error::Replay)]);
        assert!(matches!(
            settle_scan(None, undecided, expired),
            Err(Error::Response)
        ));
    }
    // An intent on the chain without a known outcome is no proof of absence.
    for (seen, rejected) in [(No, true), (NotApplied, false)] {
        let settled = settle_scan(None, search(vec![Ok(seen)]), Some(absence())).unwrap();
        let expired = matches!(
            settled,
            ObservationReport::Outcome(OutcomeEvidence::Expired { .. })
        );
        assert_eq!(expired, rejected);
        assert_eq!(matches!(settled, ObservationReport::Pending), !rejected);
    }
}

#[test]
fn ancestry_and_funding_snapshot_mismatches_fail_closed() {
    assert_eq!(validate_parent(Some("a"), "b"), Err(Error::Replay));
    validate_parent(Some("a"), "a").unwrap();
    assert_eq!(
        validate_finalized_tip(Some("branch"), "finalized"),
        Err(Error::Replay)
    );
    validate_finalized_tip(Some("finalized"), "finalized").unwrap();
    let state = LedgerState::<Db>::new("undeployed");
    let snapshot = Snapshot {
        chain: ChainIdentity {
            network_id: "undeployed".into(),
            genesis: "1".repeat(64),
            spec_version: 3000000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
        },
        finalized_hash: "2".repeat(64),
        height: 10,
        state: state.clone(),
        block: BlockContext::default(),
    };
    let mut cache = ReplayCache {
        dust: DustLocalState::new(state.parameters.dust),
        state,
        height: 10,
        hash: "2".repeat(64),
        block: BlockContext::default(),
    };
    assert!(cache_matches(&cache, &snapshot));
    cache.hash = "3".repeat(64);
    assert!(!cache_matches(&cache, &snapshot));
    cache.hash = snapshot.finalized_hash.clone();
    cache.height += 1;
    assert!(!cache_matches(&cache, &snapshot));
    cache.height = snapshot.height;
    cache.block.tblock_err += 1;
    assert!(!cache_matches(&cache, &snapshot));
    cache.block = snapshot.block.clone();
    cache.state.network_id = "wrong".into();
    assert!(!cache_matches(&cache, &snapshot));
}

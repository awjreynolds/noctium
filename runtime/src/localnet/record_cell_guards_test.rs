use super::{
    live_contract::{Inputs, LiveContract},
    *,
};
use anyhow::ensure;
use futures::executor::block_on;

struct Memos {
    typed: (bool, u16),
    fixed: (bool, [u8; 4], u16),
}

impl Memos {
    const FIXED_SEED: (bool, [u8; 4], u16) = (true, *b"seed", 1027);

    fn typed(&self) -> Json {
        let (active, amount) = self.typed;
        json!({"active":active, "amount":amount.to_string()})
    }

    fn fixed(&self) -> Json {
        let (active, payload, amount) = self.fixed;
        json!({
            "active":active, "amount":amount.to_string(),
            "payload":{"kind":"bytes", "values":payload},
        })
    }

    fn state(&self) -> Inputs {
        Inputs::from([
            ("typedMemo".into(), self.typed()),
            ("fixedBytesMemo".into(), self.fixed()),
        ])
    }

    fn returns(&self, entry: &str) -> Inputs {
        let (typed, fixed) = (self.typed(), self.fixed());
        if entry == "writeMemo" {
            return Inputs::from([
                ("typedActiveAfterWrite".into(), typed["active"].clone()),
                ("typedAmountAfterWrite".into(), typed["amount"].clone()),
            ]);
        }
        Inputs::from([
            ("typedActiveAfterReset".into(), typed["active"].clone()),
            ("typedAmountAfterReset".into(), typed["amount"].clone()),
            ("fixedBytesActiveAfterReset".into(), fixed["active"].clone()),
            (
                "fixedBytesPayloadAfterReset".into(),
                fixed["payload"].clone(),
            ),
            ("fixedBytesAmountAfterReset".into(), fixed["amount"].clone()),
        ])
    }
}

fn inputs(entry: &str, enabled: bool) -> Inputs {
    let mut inputs = Inputs::from([("enabled".into(), json!(enabled))]);
    if entry == "writeMemo" {
        inputs.insert("active".into(), json!(false));
        inputs.insert("amount".into(), json!("700"));
    }
    inputs
}

#[test]
#[ignore = "requires authenticated MixedRecordCellReset bundles and the funded development node"]
fn guarded_record_cell_writes_and_resets_finalize() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_RECORD_CELL_GUARDS", &json!({})).await?;
        let seed = || Memos {
            typed: (true, 513),
            fixed: Memos::FIXED_SEED,
        };
        let written = || Memos {
            typed: (false, 700),
            fixed: Memos::FIXED_SEED,
        };
        let cleared = Memos {
            typed: (false, 0),
            fixed: (false, [0; 4], 0),
        };
        let constructed = crate::create_state(contract.plan("writeMemo")?, &seed().state())?;
        ensure!(
            contract.state().get_ref() == constructed.get_ref(),
            "the deployed state differs from the constructor"
        );
        for (entry, enabled, expected) in [
            ("writeMemo", false, seed()),
            ("writeMemo", true, written()),
            ("clearMemos", false, written()),
            ("clearMemos", true, cleared),
        ] {
            let call = contract.call(entry, inputs(entry, enabled)).await?;
            let state = crate::create_state(contract.plan(entry)?, &expected.state())?;
            ensure!(
                call.returns == expected.returns(entry)
                    && call.changed == enabled
                    && call.state.get_ref() == state.get_ref(),
                "{entry} finalized another result for enabled={enabled}"
            );
        }
        contract.report(json!({
            "disabledCallsKeptTheState": true,
            "enabledCallsStoredBothFields": true,
        }))
    })
}

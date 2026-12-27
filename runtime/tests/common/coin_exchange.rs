use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::{
    coin::Info,
    contract::ContractAddress,
    transfer::{Recipient, SenderEvidence},
};
use onchain_runtime::{
    ops::{Key, Op, expect_checked},
    result_mode::ResultModeVerify,
    state::StateValue,
};
use storage::{arena::Sp, db::DB};
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

fn fields_of(value: &AlignedValue) -> Vec<Fr> {
    let mut fields = vec![];
    value.value_only_field_repr(&mut fields);
    fields
}

/// Changes an accepted call so that it names other coins, without the checks of our host.
pub struct CoinExchange(pub Vec<(AlignedValue, AlignedValue)>);

impl CoinExchange {
    pub fn new(owner: ContractAddress, payee: Recipient, coins: &[(Info, Info)]) -> Self {
        let digests = |coin: &Info| {
            [
                coin.nonce.0,
                coin.commitment(&Recipient::Contract(owner)).0,
                coin.commitment(&payee).0,
                coin.nullifier(&SenderEvidence::Contract(owner)).0,
            ]
            .map(AlignedValue::from)
        };
        let pairs = |(from, to): &(Info, Info)| digests(from).into_iter().zip(digests(to));
        Self(coins.iter().flat_map(pairs).collect())
    }

    pub fn value(&self, value: impl Into<AlignedValue>) -> AlignedValue {
        let mut changed = value.into();
        for atom in &mut changed.value.0 {
            if let Some((_, to)) = self.0.iter().find(|(from, _)| from.value.0[0] == *atom) {
                *atom = to.value.0[0].clone();
            }
        }
        changed
    }

    pub fn fields(&self, fields: &[Fr]) -> Vec<Fr> {
        let each_byte = |value: &AlignedValue| -> Vec<Fr> {
            let digest = HashOutput::try_from(&*value.value).unwrap();
            digest.0.map(|byte| Fr::from(u64::from(byte))).into()
        };
        let pairs: Vec<_> = self
            .0
            .iter()
            .flat_map(|(from, to)| {
                [
                    (fields_of(from), fields_of(to)),
                    (each_byte(from), each_byte(to)),
                ]
            })
            .collect();
        let mut changed = fields.to_vec();
        for at in 0..changed.len() {
            for (from, to) in &pairs {
                if fields[at..].starts_with(from) {
                    changed[at..at + to.len()].clone_from_slice(to);
                }
            }
        }
        changed
    }

    pub fn operation<D: DB>(&self, op: &Op<ResultModeVerify, D>) -> Op<ResultModeVerify, D> {
        match op {
            Op::Push {
                storage,
                value: StateValue::Cell(cell),
            } => Op::Push {
                storage: *storage,
                value: StateValue::Cell(Sp::new(expect_checked(self.value((**cell).clone())))),
            },
            Op::Idx {
                cached,
                push_path,
                path,
            } => Op::Idx {
                cached: *cached,
                push_path: *push_path,
                path: path
                    .iter()
                    .map(|key| match &*key {
                        Key::Value(value) => Key::Value(expect_checked(self.value(value.clone()))),
                        Key::Stack => Key::Stack,
                    })
                    .collect(),
            },
            Op::Popeq { cached, result } => Op::Popeq {
                cached: *cached,
                result: self.value(result.clone()),
            },
            other => other.clone(),
        }
    }

    pub fn program<D: DB>(
        &self,
        program: &[Op<ResultModeVerify, D>],
    ) -> Vec<Op<ResultModeVerify, D>> {
        program.iter().map(|op| self.operation(op)).collect()
    }
}

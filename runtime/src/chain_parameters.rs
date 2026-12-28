//! Ledger parameters as the chain reports them. The gas of a call depends on them.
use crate::proof_error::Error;
pub use ledger::structure::LedgerParameters;

/// Decode the exact tagged bytes of the chain's current ledger parameters.
pub fn decode_chain_parameters(bytes: &[u8]) -> Result<LedgerParameters, Error> {
    serialize::tagged_deserialize(bytes).map_err(|_| Error::InvalidChainParameters)
}

/// Fee prices change with every block and never enter a call. Everything else must stay.
pub(crate) fn price_calls_alike(prepared: &LedgerParameters, live: &LedgerParameters) -> bool {
    let mut expected = prepared.clone();
    expected.fee_prices = live.fee_prices.clone();
    expected == *live
}

#[cfg(test)]
mod tests {
    use super::*;
    use base_crypto::cost_model::FixedPoint;

    const CHAIN: &[u8] = include_bytes!("../tests/fixtures/ledger-parameters/development.params");

    #[test]
    fn parameters_of_a_chain_with_another_cost_model_are_accepted() {
        let chain = decode_chain_parameters(CHAIN).unwrap();
        assert_ne!(
            chain.cost_model,
            ledger::structure::INITIAL_PARAMETERS.cost_model
        );
    }

    #[test]
    fn empty_and_malformed_parameters_are_refused() {
        let trailing = [CHAIN, &[0]].concat();
        for bytes in [&[][..], b"{}", &CHAIN[..CHAIN.len() - 1], &trailing] {
            assert_eq!(
                decode_chain_parameters(bytes).unwrap_err(),
                Error::InvalidChainParameters
            );
        }
    }

    #[test]
    fn no_other_bytes_are_accepted_for_the_same_parameters() {
        let accepted = |bytes: &[u8]| {
            let decoded = decode_chain_parameters(bytes).ok()?;
            let mut encoded = Vec::new();
            serialize::tagged_serialize(&decoded, &mut encoded).unwrap();
            assert_eq!(encoded, bytes, "accepted a second encoding");
            Some(())
        };
        accepted(CHAIN).unwrap();
        let mut other_values = 0;
        for value in 0..=u8::MAX {
            assert!(accepted(&[CHAIN, &[value]].concat()).is_none());
            for index in 0..CHAIN.len() {
                let mut replaced = CHAIN.to_vec();
                replaced[index] = value;
                other_values += usize::from(accepted(&replaced).is_some());
                let mut inserted = CHAIN.to_vec();
                inserted.insert(index, value);
                accepted(&inserted);
            }
        }
        assert!(other_values > CHAIN.len());
        assert!(widened_integers(CHAIN).all(|bytes| accepted(&bytes).is_none()));
    }

    fn widened_integers(bytes: &[u8]) -> impl Iterator<Item = Vec<u8>> + '_ {
        bytes
            .iter()
            .enumerate()
            .filter(|(_, first)| *first & 3 == 0)
            .map(|(index, first)| [&bytes[..index], &[first | 1, 0], &bytes[index + 1..]].concat())
    }

    #[test]
    fn only_the_fee_prices_may_change_under_a_prepared_call() {
        let prepared = ledger::structure::INITIAL_PARAMETERS.clone();
        let mut live = prepared.clone();
        live.fee_prices.overall_price = FixedPoint::from_u64_div(11, 1);
        assert!(price_calls_alike(&prepared, &live));

        let mut cost_model = live.clone();
        cost_model.cost_model.validation_factor = FixedPoint::ZERO;
        let mut limits = live.clone();
        limits.limits.transaction_byte_limit += 1;
        let mut dust = live.clone();
        dust.dust.night_dust_ratio += 1;
        for changed in [cost_model, limits, dust] {
            assert!(!price_calls_alike(&prepared, &changed));
        }
    }
}

use transient_crypto::{curve::Fr, proofs::ProofPreimage};

pub fn with_public_value(preimage: &ProofPreimage, old: Fr, new: Fr) -> ProofPreimage {
    let mut changed = preimage.clone();
    let mut places = 0;
    let values = changed.public_transcript_inputs.iter_mut();
    for value in values.chain(&mut changed.public_transcript_outputs) {
        if *value == old {
            *value = new;
            places += 1;
        }
    }
    assert!(places > 0, "the call holds no such public value");
    changed
}

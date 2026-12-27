use midnight_proofs::poly::kzg::params::ParamsKZG;
use rand::{SeedableRng, rngs::StdRng};
use std::{
    collections::BTreeMap,
    io,
    sync::{Arc, Mutex},
};
use transient_crypto::proofs::{ParamsProver, ParamsProverProvider};

pub struct TestParameters;

impl ParamsProverProvider for TestParameters {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        static MADE: Mutex<BTreeMap<u8, ParamsProver>> = Mutex::new(BTreeMap::new());
        let mut made = MADE.lock().map_err(|_| io::Error::other("a test failed"))?;
        let parameters = made.entry(k).or_insert_with(|| {
            let secret = StdRng::seed_from_u64(1);
            ParamsProver(Arc::new(ParamsKZG::unsafe_setup(k.into(), secret)))
        });
        Ok(parameters.clone())
    }
}

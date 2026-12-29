use super::*;

pub(super) fn refuse_oversized_request(parts: &[usize], largest: u64) -> Result<()> {
    let mut total = 0u64;
    for &part in parts {
        let part = u32::try_from(part).map_err(|_| Error::Limit)?;
        total += u64::from(part);
    }
    if total > largest {
        return Err(Error::Limit);
    }
    Ok(())
}

struct WireMaterial<'a> {
    keys: &'a ProvingKeyMaterial,
    tagged_ir: Vec<u8>,
}

impl Tagged for WireMaterial<'_> {
    fn tag() -> std::borrow::Cow<'static, str> {
        ProvingKeyMaterial::tag()
    }

    fn tag_unique_factor() -> String {
        ProvingKeyMaterial::tag_unique_factor()
    }
}

impl Serializable for WireMaterial<'_> {
    fn serialize(&self, writer: &mut impl io::Write) -> io::Result<()> {
        self.keys.prover_key.serialize(writer)?;
        self.keys.verifier_key.serialize(writer)?;
        self.tagged_ir.serialize(writer)
    }

    fn serialized_size(&self) -> usize {
        self.keys.prover_key.serialized_size()
            + self.keys.verifier_key.serialized_size()
            + self.tagged_ir.serialized_size()
    }
}

fn private_proof_wire_payload(
    preimage: &ProofPreimage,
    material: &ProvingKeyMaterial,
) -> Result<zeroize::Zeroizing<Vec<u8>>> {
    let circuit =
        crate::load_circuit(material.ir_source.as_slice()).map_err(|_| Error::InvalidArtifacts)?;
    let mut tagged_ir = Vec::new();
    tagged_serialize(circuit.as_ir(), &mut tagged_ir).map_err(|_| Error::InvalidArtifacts)?;
    let round_trip = IrSource::load_ir_from_tagged(std::io::Cursor::new(&tagged_ir))
        .map_err(|_| Error::InvalidArtifacts)?;
    if round_trip != *circuit {
        return Err(Error::InvalidArtifacts);
    }

    let wire_material = WireMaterial {
        keys: material,
        tagged_ir,
    };
    let preimage = ProofPreimageVersioned::V2(Arc::new(preimage.clone()));
    let parts = [
        material.prover_key.len(),
        material.verifier_key.len(),
        wire_material.tagged_ir.len(),
        preimage.serialized_size(),
    ];
    refuse_oversized_request(&parts, isize::MAX as u64)?;
    let value = (preimage, Some(wire_material), Option::<Fr>::None);
    let mut request = zeroize::Zeroizing::new(Vec::new());
    request
        .try_reserve_exact(tagged_serialized_size(&value))
        .map_err(|_| Error::Limit)?;
    tagged_serialize(&value, &mut *request).map_err(|_| Error::Attachment)?;
    Ok(request)
}

impl ProofRequest<'_> {
    /// Official /prove wire payload: (versioned preimage, retained keys+IR, no binding override).
    /// Binding is already replaced by the upstream native intent prover's exact value.
    pub fn private_wire_payload(&self) -> Result<zeroize::Zeroizing<Vec<u8>>> {
        private_proof_wire_payload(self.preimage, self.material)
    }
    /// Run the selected pinned native prover with host-supplied entropy and parameters.
    pub async fn prove_locally(
        self,
        rng: impl Rng + CryptoRng,
    ) -> std::result::Result<Vec<u8>, ServiceError> {
        let ir =
            crate::load_circuit(self.material.ir_source.as_slice()).map_err(|_| ServiceError)?;
        let (proof, statement, activity) = ir
            .prove(rng, self.parameters, self.prover.clone(), self.preimage)
            .await
            .map_err(|_| ServiceError)?;
        if statement != self.expected_statement || activity != self.expected_activity {
            return Err(ServiceError);
        }
        let response = encode(&ProofVersioned::V4(proof)).map_err(|_| ServiceError)?;
        if response.len() > self.max_response_bytes {
            return Err(ServiceError);
        }
        Ok(response)
    }
}
/// One-use local prover. The host supplies fresh entropy for every attempt.
pub struct LocalProver<R>(RefCell<Option<R>>);
impl<R: Rng + CryptoRng> LocalProver<R> {
    pub fn new(rng: R) -> Self {
        Self(RefCell::new(Some(rng)))
    }
}
impl<R: Rng + CryptoRng> ProofService for LocalProver<R> {
    async fn prove(&self, request: ProofRequest<'_>) -> std::result::Result<Vec<u8>, ServiceError> {
        let rng = self.0.borrow_mut().take().ok_or(ServiceError)?;
        request.prove_locally(rng).await
    }
}

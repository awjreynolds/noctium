use super::*;

/// Return a size-bounded V4 proof only if the supplied key verifies the statement.
pub(super) fn verify_service_response(
    verifier: &VerifierKey,
    params: &TrustedParameters,
    statement: &[Fr],
    response: &[u8],
    max_response_bytes: usize,
) -> Result<Proof> {
    if max_response_bytes == 0
        || max_response_bytes > MAX_RESPONSE
        || response.is_empty()
        || response.len() > max_response_bytes
    {
        return Err(Error::Limit);
    }
    let ProofVersioned::V4(proof) = decode(response).map_err(|_| Error::InvalidResponse)? else {
        return Err(Error::InvalidResponse);
    };
    verifier
        .verify(params.verifier(), &proof, statement.iter().copied())
        .map_err(|_| Error::InvalidProof)?;
    Ok(proof)
}

pub(super) async fn prove_intent<S: ProofService>(
    intent: &NativeIntent,
    calls: &[SelectedProof<'_>],
    chain_parameters: &LedgerParameters,
    service: &S,
    max_response_bytes: usize,
    stop: impl Future<Output = Abort>,
) -> Result<ProvedNativeIntent> {
    if max_response_bytes == 0 || max_response_bytes > MAX_RESPONSE {
        return Err(Error::Limit);
    }
    if calls.is_empty() {
        return Err(Error::InvalidIntent);
    }
    let outcome = Rc::new(RefCell::new(None));
    let provider = CheckedProvider {
        calls,
        service,
        max_response_bytes,
        outcome: outcome.clone(),
    };
    let work = intent
        .prove(0, provider, &chain_parameters.cost_model.runtime_cost_model)
        .fuse();
    let stop = stop.fuse();
    pin_mut!(work, stop);
    let result = select_biased! {
        reason = stop => return Err(match reason { Abort::Cancelled => Error::Cancelled, Abort::Deadline => Error::Deadline }),
        result = work => result,
    };
    result
        .map(|(_, intent)| intent)
        .map_err(|_| outcome.take().unwrap_or(Error::Attachment))
}

struct CheckedProvider<'a, S> {
    calls: &'a [SelectedProof<'a>],
    service: &'a S,
    max_response_bytes: usize,
    outcome: Rc<RefCell<Option<Error>>>,
}
impl<S> Clone for CheckedProvider<'_, S> {
    fn clone(&self) -> Self {
        Self {
            calls: self.calls,
            service: self.service,
            max_response_bytes: self.max_response_bytes,
            outcome: self.outcome.clone(),
        }
    }
}
impl<S> Resolver for CheckedProvider<'_, S> {
    async fn resolve_key(&self, key: KeyLocation) -> io::Result<Option<ProvingKeyMaterial>> {
        Ok(self
            .calls
            .iter()
            .find(|call| *call.key == key)
            .map(|call| call.material.native.clone()))
    }
}
impl<S: ProofService> ProvingProvider for CheckedProvider<'_, S> {
    async fn check(&self, preimage: &ProofPreimage) -> anyhow::Result<Vec<Option<usize>>> {
        let result = self.selected(preimage).and_then(|selected| {
            preimage
                .check(selected.material.circuit.as_ir())
                .ok()
                .filter(|activity| *activity == selected.activity)
                .ok_or(Error::InvalidIntent)
        });
        if let Err(error) = &result {
            *self.outcome.borrow_mut() = Some(error.clone());
        }
        result.map_err(Into::into)
    }
    async fn prove(self, preimage: &ProofPreimage, overwrite: Option<Fr>) -> anyhow::Result<Proof> {
        let result = self.checked_prove(preimage, overwrite).await;
        if let Err(error) = &result {
            *self.outcome.borrow_mut() = Some(error.clone());
        }
        result.map_err(Into::into)
    }
    fn split(&mut self) -> Self {
        self.clone()
    }
    fn resolver(&self) -> &impl Resolver {
        self
    }
}
impl<S: ProofService> CheckedProvider<'_, S> {
    fn selected(&self, preimage: &ProofPreimage) -> Result<&SelectedProof<'_>> {
        let commitment = preimage
            .communications_commitment
            .ok_or(Error::BindingMismatch)?
            .0;
        self.calls
            .iter()
            .find(|call| {
                *call.key == preimage.key_location && call.statement.get(1) == Some(&commitment)
            })
            .ok_or(Error::BindingMismatch)
    }

    async fn checked_prove(
        &self,
        preimage: &ProofPreimage,
        overwrite: Option<Fr>,
    ) -> Result<Proof> {
        let selected = self.selected(preimage)?;
        if overwrite != selected.statement.first().copied() {
            return Err(Error::BindingMismatch);
        }
        let mut preimage = preimage.clone();
        preimage.binding_input = overwrite.ok_or(Error::BindingMismatch)?;
        let response = self
            .service
            .prove(ProofRequest {
                preimage: &preimage,
                material: &selected.material.native,
                prover: &selected.material.prover,
                parameters: selected.parameters,
                max_response_bytes: self.max_response_bytes,
                expected_statement: selected.statement,
                expected_activity: selected.activity,
            })
            .await
            .map_err(|_| Error::Service)?;
        verify_service_response(
            &selected.material.verifier,
            selected.parameters,
            selected.statement,
            &response,
            self.max_response_bytes,
        )
    }
}

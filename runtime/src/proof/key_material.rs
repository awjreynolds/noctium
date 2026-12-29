use super::*;

fn take<'a>(reader: &mut &'a [u8], len: usize) -> Result<&'a [u8]> {
    let (value, rest) = reader
        .split_at_checked(len)
        .ok_or(Error::InvalidArtifacts)?;
    *reader = rest;
    Ok(value)
}
fn key_payload<T: Tagged>(bytes: &[u8]) -> Result<&[u8]> {
    let prefix = format!("midnight:{}:", T::tag());
    let mut reader = bytes
        .strip_prefix(prefix.as_bytes())
        .ok_or(Error::InvalidArtifacts)?;
    let len = <u32 as Deserializable>::deserialize(&mut reader, 0)
        .map_err(|_| Error::InvalidArtifacts)? as usize;
    if len != reader.len() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(reader)
}
fn check_vk_body(reader: &mut &[u8], layout: &KeyLayout, point_bytes: usize) -> Result<()> {
    if take(reader, 2)? != [3, layout.size.k] {
        return Err(Error::InvalidArtifacts);
    }
    take(reader, (layout.fixed + layout.permutation) * point_bytes)?;
    Ok(())
}
const LARGEST_DEFLATE_RATIO: u64 = 1032;

fn inflate_exact(compressed: &[u8], layout: &KeyLayout) -> Result<Vec<u8>> {
    let expected = layout.size.prover_key_bytes;
    let mut decoder = flate2::bufread::GzDecoder::new(compressed);
    let mut raw = Vec::new();
    let capacity = expected.min(compressed.len() as u64 * LARGEST_DEFLATE_RATIO);
    let capacity = usize::try_from(capacity).map_err(|_| Error::Limit)?;
    raw.try_reserve_exact(capacity).map_err(|_| Error::Limit)?;
    (&mut decoder)
        .take(expected)
        .read_to_end(&mut raw)
        .map_err(|_| Error::InvalidArtifacts)?;
    // The checksum is read together with the end of the stream.
    let next = decoder
        .read(&mut [0u8; 1])
        .map_err(|_| Error::InvalidArtifacts)?;
    let wrong_size = |found| Err(Error::WrongProverKeySize(layout.wrong_size(found)));
    if next != 0 {
        return wrong_size(UnpackedSize::Longer);
    }
    if (raw.len() as u64) < expected {
        return wrong_size(UnpackedSize::Shorter(raw.len() as u64));
    }
    if !decoder.into_inner().is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(raw)
}
fn checked_prover(bytes: &[u8], layout: &KeyLayout) -> Result<ProverKey<IrSource>> {
    let compressed = key_payload::<ProverKey<IrSource>>(bytes)?;
    let raw = &inflate_exact(compressed, layout)?[..];
    // Reject arbitrary embedded relations before the native parser configures their chips.
    let mut reader = raw
        .strip_prefix(layout.relation.as_slice())
        .ok_or(Error::InvalidArtifacts)?;
    check_vk_body(&mut reader, layout, 96)?;
    for expected in [layout.fixed, layout.permutation] {
        let count = u32::from_be_bytes(take(&mut reader, 4)?.try_into().unwrap()) as usize;
        if count != expected {
            return Err(Error::InvalidArtifacts);
        }
        for _ in 0..count {
            let len = u32::from_be_bytes(take(&mut reader, 4)?.try_into().unwrap()) as usize;
            if len != 1usize << layout.size.k {
                return Err(Error::InvalidArtifacts);
            }
            // The pinned Fq raw reader omits its modulus check, even in RawBytes mode.
            // Montgomery limbs still require the same [0, modulus) numeric bound.
            if take(&mut reader, len * 32)?
                .as_chunks::<32>()
                .0
                .iter()
                .any(|scalar| Fr::from_le_bytes(scalar).is_none())
            {
                return Err(Error::InvalidArtifacts);
            }
        }
    }
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    let mut reader = raw;
    let key = MidnightPK::<IrSource, KZG>::read(&mut reader, SerdeFormat::RawBytes)
        .map_err(|_| Error::InvalidArtifacts)?;
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(ProverKey::from_raw(key))
}
/// Read a verifier key made for this circuit, with the same checks before the native parser.
fn checked_verifier(
    bytes: &[u8],
    circuit: &CheckedCircuit,
    layout: &KeyLayout,
) -> Result<VerifierKey> {
    let mut reader = key_payload::<VerifierKey>(bytes)?;
    // The circuits of this compiler never verify another proof, so no accumulator is expected.
    if take(&mut reader, 4)? != [0; 4] || take(&mut reader, 1)? != [KZG::ID] {
        return Err(Error::InvalidArtifacts);
    }
    let architecture = ZkStdLibArch::read(&mut reader).map_err(|_| Error::InvalidArtifacts)?;
    if architecture != circuit.used_chips() || take(&mut reader, 1)? != [layout.size.k] {
        return Err(Error::InvalidArtifacts);
    }
    let inputs = u32::from_le_bytes(take(&mut reader, 4)?.try_into().unwrap());
    if inputs == 0 || inputs > (1u32 << layout.size.k) {
        return Err(Error::InvalidArtifacts);
    }
    check_vk_body(&mut reader, layout, 48)?;
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    let verifier: VerifierKey = decode(bytes)?;
    verifier.init().map_err(|_| Error::InvalidArtifacts)?;
    Ok(verifier)
}

pub(super) fn key_error(error: crate::artifacts::BundleError) -> Error {
    if error.code == "key_mismatch" {
        Error::KeyMismatch
    } else {
        Error::InvalidParameters
    }
}

pub(super) struct Material {
    pub(super) native: ProvingKeyMaterial,
    pub(super) prover: ProverKey<IrSource>,
    pub(super) circuit: CheckedCircuit,
    pub(super) verifier: VerifierKey,
    pub(super) entrypoint: String,
}

impl Material {
    pub(super) fn retained(bundle: &VerifiedBundle) -> Result<Self> {
        if bundle.authenticated_manifest_sha256().is_none() {
            return Err(Error::UnauthenticatedBundle);
        }
        let get = |role| bundle.file(role).map_err(|_| Error::InvalidArtifacts);
        let plan: Plan =
            serde_json::from_slice(get(Role::Plan)?).map_err(|_| Error::InvalidArtifacts)?;
        if !crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()) {
            return Err(Error::InvalidArtifacts);
        }
        let native = ProvingKeyMaterial {
            prover_key: get(Role::ProverKey)?.to_vec(),
            verifier_key: get(Role::VerifierKey)?.to_vec(),
            ir_source: get(Role::Circuit)?.to_vec(),
        };
        let circuit = crate::load_circuit(native.ir_source.as_slice())
            .map_err(|_| Error::InvalidArtifacts)?;
        if !circuit.do_communications_commitment {
            return Err(Error::InvalidArtifacts);
        }
        let entry = bundle.entry_name().map_err(|_| Error::InvalidArtifacts)?;
        let layout = KeyLayout::of(entry, &circuit).map_err(|error| {
            error
                .downcast()
                .map_or(Error::InvalidArtifacts, Error::CircuitTooLarge)
        })?;
        let prover = checked_prover(&native.prover_key, &layout)?;
        let verifier = checked_verifier(&native.verifier_key, &circuit, &layout)?;
        Ok(Self {
            native,
            prover,
            circuit,
            verifier,
            entrypoint: plan.entrypoint,
        })
    }
}

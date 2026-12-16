#![cfg(feature = "zkir-321")]

use anyhow::{Context, Result, bail};
use noctium_runtime::zkir::{
    ir_instructions::{
        add::add_offcircuit,
        ec_mul::ec_mul_offcircuit,
        encode::{encode_offcircuit, native_to_jubjub_scalar},
        from_coordinates::from_coordinates_offcircuit,
        into_coordinates::into_coordinates_offcircuit,
    },
    ir_types::IrValue,
};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use transient_crypto::curve::{EmbeddedGroupAffine, Fr};

#[derive(Deserialize)]
#[serde(tag = "op", deny_unknown_fields)]
enum Request {
    #[serde(rename = "fromCoordinates")]
    FromCoordinates { x: String, y: String },
    #[serde(rename = "valid")]
    Valid { x: String, y: String },
    #[serde(rename = "mulGenerator")]
    MulGenerator { scalar: String },
    #[serde(rename = "mul")]
    Mul {
        x: String,
        y: String,
        scalar: String,
    },
    #[serde(rename = "add")]
    Add {
        ax: String,
        ay: String,
        bx: String,
        by: String,
    },
    #[serde(rename = "hash")]
    Hash { bytes: String },
    #[serde(rename = "mintCommitment")]
    MintCommitment { inputs: [String; 4] },
    #[serde(rename = "callerCommitment")]
    CallerCommitment { opening: String },
    #[serde(rename = "encode")]
    Encode { scalar: String },
}

fn field(text: &str) -> Result<Fr> {
    if text.len() != 64
        || !text
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        bail!("field must be 32 lowercase hexadecimal bytes");
    }
    let bytes = hex::decode(text)?;
    let value = Fr::from_le_bytes(&bytes).context("noncanonical native field")?;
    if hex::encode(value.as_le_bytes()) != text {
        bail!("noncanonical native field");
    }
    Ok(value)
}

fn point(x: &str, y: &str) -> Result<IrValue> {
    from_coordinates_offcircuit(&IrValue::Native(field(x)?), &IrValue::Native(field(y)?))
}

fn point_json(value: &IrValue) -> Result<Value> {
    let (IrValue::Native(x), IrValue::Native(y)) = into_coordinates_offcircuit(value)? else {
        bail!("unexpected coordinate type");
    };
    Ok(json!({"x": hex::encode(x.as_le_bytes()), "y": hex::encode(y.as_le_bytes())}))
}

fn scalar(value: &str) -> Result<IrValue> {
    Ok(IrValue::JubjubScalar(native_to_jubjub_scalar(&field(
        value,
    )?)))
}

fn evaluate(request: Request) -> Result<Value> {
    match request {
        Request::FromCoordinates { x, y } => point_json(&point(&x, &y)?),
        Request::Valid { x, y } => {
            let x = field(&x)?;
            let y = field(&y)?;
            Ok(json!({"valid": from_coordinates_offcircuit(
                &IrValue::Native(x), &IrValue::Native(y)).is_ok()}))
        }
        Request::MulGenerator { scalar: value } => {
            let generator = EmbeddedGroupAffine::generator();
            let x = hex::encode(generator.x().context("generator x")?.as_le_bytes());
            let y = hex::encode(generator.y().context("generator y")?.as_le_bytes());
            point_json(&ec_mul_offcircuit(&point(&x, &y)?, &scalar(&value)?)?)
        }
        Request::Mul {
            x,
            y,
            scalar: value,
        } => point_json(&ec_mul_offcircuit(&point(&x, &y)?, &scalar(&value)?)?),
        Request::Add { ax, ay, bx, by } => {
            point_json(&add_offcircuit(&point(&ax, &ay)?, &point(&bx, &by)?)?)
        }
        Request::Hash { bytes } => {
            if bytes.len() % 2 != 0
                || !bytes
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            {
                bail!("bytes must be lowercase hexadecimal");
            }
            let digest = Sha256::digest(hex::decode(bytes)?);
            Ok(json!({"bytes": hex::encode(digest)}))
        }
        Request::CallerCommitment { opening } => {
            let digest = transient_crypto::hash::transient_hash(&[field(&opening)?]);
            Ok(json!({"native": hex::encode(digest.as_le_bytes())}))
        }
        Request::MintCommitment { inputs } => {
            let [opening, high, low, amount] = inputs;
            let digest = transient_crypto::hash::transient_hash(&[
                field(&opening)?,
                field(&high)?,
                field(&low)?,
                field(&amount)?,
            ]);
            Ok(json!({"native": hex::encode(digest.as_le_bytes())}))
        }
        Request::Encode { scalar: value } => {
            let values = encode_offcircuit(&scalar(&value)?);
            let [IrValue::Native(encoded)] = values.as_slice() else {
                bail!("unexpected scalar encoding");
            };
            Ok(json!({"native": hex::encode(encoded.as_le_bytes())}))
        }
    }
}

fn main() -> Result<()> {
    if std::env::args_os().len() != 1 {
        bail!("unexpected arguments");
    }
    let mut request = Vec::new();
    std::io::stdin().take(4097).read_to_end(&mut request)?;
    if request.len() > 4096 {
        bail!("request too large");
    }
    let tree: Value = serde_json::from_slice(&request)?;
    if serde_json::to_vec(&tree)? != request {
        bail!("request is not canonical JSON");
    }
    let request: Request = serde_json::from_value(tree)?;
    let response = evaluate(request)?;
    std::io::stdout().write_all(&serde_json::to_vec(&response)?)?;
    Ok(())
}

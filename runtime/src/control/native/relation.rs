use super::super::descriptor::{field, list, text};
use crate::{ScalarType, scalars};
use anyhow::{Result, anyhow, ensure};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn matching_native_input_type(declared: &str, semantic: &str) -> bool {
    declared == semantic
        || (declared == "Native"
            && matches!(
                ScalarType::parse(semantic),
                Ok(ScalarType::Bool | ScalarType::UInt(_))
            ))
}

fn native_relation_input_type(semantic: &str) -> Result<Json> {
    if let ScalarType::Foreign(foreign) = ScalarType::parse(semantic)? {
        return Ok(serde_json::to_value(foreign.native_type())?);
    }
    Ok(json!("Scalar<BLS12-381>"))
}

fn bytewise_relation_fields(name: &str, length: usize) -> Vec<(String, u64)> {
    (0..length)
        .map(|index| (format!("{name}_byte_{index}"), 8))
        .collect()
}

fn packed_relation_fields(name: &str, length: usize) -> Vec<(String, u64)> {
    if length == 32 {
        return vec![
            (format!("_noctium_bytes32_{name}_high"), 8),
            (format!("_noctium_bytes32_{name}_low31"), 248),
        ];
    }
    let chunks = length.div_ceil(31);
    (0..chunks)
        .map(|index| {
            let width = (length - (chunks - 1 - index) * 31).min(31);
            (format!("_noctium_bytes_{name}_{index}"), (width * 8) as u64)
        })
        .collect()
}

fn native_relation_input_names(instructions: &[Json]) -> Result<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    for instruction in instructions {
        if matches!(text(instruction, "op")?, "public_input" | "private_input") {
            let input = text(instruction, "output")?
                .strip_prefix("%input_")
                .ok_or_else(|| anyhow!("invalid native input operation"))?;
            ensure!(
                names.insert(input.to_owned()),
                "duplicate native relation input"
            );
        }
    }
    Ok(names)
}

pub(super) fn validate_relation_inputs(
    relation: &Json,
    circuit_inputs: &BTreeMap<String, (String, String)>,
    input_order: &[(String, String)],
    call_inputs: &[String],
) -> Result<()> {
    ensure!(
        field(relation, "version")? == &crate::profile::zkir_version(),
        "invalid native relation version"
    );
    let instructions = list(relation, "instructions")?;
    let relation_input_names = native_relation_input_names(instructions)?;
    let header = if call_inputs.is_empty() {
        Vec::new()
    } else {
        let inputs: Vec<_> = circuit_inputs
            .iter()
            .map(|(name, (ty, visibility))| crate::Input {
                name: name.clone(),
                ty: ty.clone(),
                visibility: visibility.clone(),
            })
            .collect();
        crate::call_inputs::call_input_header(&inputs, call_inputs)?
    };
    crate::call_inputs::validate_call_input_header_json(&header, relation)?;
    ensure!(
        header.iter().all(|(name, _)| {
            name.strip_prefix("%input_")
                .is_some_and(|field| !relation_input_names.contains(field))
        }),
        "native call input collides with a transcript input"
    );
    let physical = physical_relation_inputs(circuit_inputs, input_order, call_inputs)?;
    let evidence = relation_input_evidence(instructions, &physical.by_name)?;
    validate_relation_evidence(&evidence, &physical, circuit_inputs, instructions)
}

struct PhysicalRelationInputs {
    by_name: BTreeMap<String, (String, Json)>,
    order: Vec<(String, String)>,
    byte_constraints: Vec<(String, u64)>,
}

fn physical_relation_inputs(
    circuit_inputs: &BTreeMap<String, (String, String)>,
    input_order: &[(String, String)],
    call_inputs: &[String],
) -> Result<PhysicalRelationInputs> {
    let mut physical_inputs = BTreeMap::new();
    let mut physical_order = Vec::new();
    let mut byte_constraints = Vec::new();
    for (name, visibility) in input_order {
        let (token, _) = circuit_inputs
            .get(name)
            .ok_or_else(|| anyhow!("unknown native circuit input"))?;
        let scalar = ScalarType::parse(token)?;
        ensure!(
            scalar
                .bytes_length()
                .is_none_or(|length| length <= scalars::MAX_PACKED_INPUT_LENGTH),
            "native byte input exceeds the input limit"
        );
        if call_inputs.contains(name) {
            if let Some(length) = scalar.bytes_length() {
                byte_constraints.extend(crate::call_inputs::call_byte_input_fields(name, length));
            }
            continue;
        }
        let names = if scalar == ScalarType::JubjubPoint {
            vec![format!("{name}_x"), format!("{name}_y")]
        } else if let Some(length) = scalar.bytes_length() {
            let packed = visibility == "public" || length > scalars::MAX_BYTEWISE_INPUT_LENGTH;
            let fields = if packed {
                packed_relation_fields(name, length)
            } else {
                bytewise_relation_fields(name, length)
            };
            let names = fields.iter().map(|(field, _)| field.clone()).collect();
            byte_constraints.extend(fields);
            names
        } else {
            vec![name.clone()]
        };
        let native_type = native_relation_input_type(token)?;
        for name in names {
            ensure!(
                physical_inputs
                    .insert(name.clone(), (visibility.clone(), native_type.clone()))
                    .is_none(),
                "colliding native input coordinates"
            );
            physical_order.push((name, visibility.clone()));
        }
    }
    ensure!(physical_inputs.len() <= 4096, "native relation input limit");
    Ok(PhysicalRelationInputs {
        by_name: physical_inputs,
        order: physical_order,
        byte_constraints,
    })
}

struct RelationInputEvidence {
    declared: BTreeMap<String, (String, Json)>,
    order: Vec<(String, String)>,
    bit_constraints: BTreeMap<String, Vec<u64>>,
    zero_constraints: BTreeSet<String>,
}

fn relation_input_evidence(
    instructions: &[Json],
    physical_inputs: &BTreeMap<String, (String, Json)>,
) -> Result<RelationInputEvidence> {
    let mut declared = BTreeMap::new();
    let mut declared_order = Vec::new();
    let mut bit_constraints = BTreeMap::<String, Vec<u64>>::new();
    let mut zero_constraints = BTreeSet::new();
    let mut aliases = BTreeMap::<String, String>::new();
    let mut pending_constraints = Vec::new();
    for instruction in instructions {
        let operation = text(instruction, "op")?;
        if matches!(operation, "public_input" | "private_input") {
            let output = text(instruction, "output")?;
            let input_name = output
                .strip_prefix("%input_")
                .ok_or_else(|| anyhow!("invalid native input operation"))?;
            let expected = physical_inputs
                .get(input_name)
                .ok_or_else(|| anyhow!("unknown native relation input"))?;
            let actual_type = field(instruction, "type")?.clone();
            ensure!(
                actual_type == expected.1,
                "native relation input type differs from its typed source"
            );
            let visibility = if operation == "public_input" {
                "public"
            } else {
                "private"
            };
            ensure!(
                declared
                    .insert(input_name.to_owned(), (visibility.to_owned(), actual_type))
                    .is_none(),
                "duplicate native relation input"
            );
            declared_order.push((input_name.to_owned(), visibility.to_owned()));
        } else if operation == "constrain_to_boolean" {
            pending_constraints.push((text(instruction, "val")?.to_owned(), 1));
        } else if operation == "constrain_bits" {
            if let (Some(input), Some(bits)) = (
                instruction.get("val").and_then(Json::as_str),
                instruction.get("bits").and_then(Json::as_u64),
            ) {
                pending_constraints.push((input.to_owned(), bits));
            }
        } else if operation == "constrain_eq" {
            let zero_operand = match (text(instruction, "a")?, text(instruction, "b")?) {
                ("0x00", value) | (value, "0x00") => value,
                _ => continue,
            };
            if let Some(input) = zero_operand.strip_prefix("%input_") {
                zero_constraints.insert(input.to_owned());
            }
        } else if operation == "cond_select" {
            let selected = match instruction.get("bit").and_then(Json::as_str) {
                Some("0x01") => instruction.get("a").and_then(Json::as_str),
                Some("0x00") => instruction.get("b").and_then(Json::as_str),
                _ => None,
            };
            if let (Some(output), Some(selected)) =
                (instruction.get("output").and_then(Json::as_str), selected)
            {
                aliases.insert(output.to_owned(), selected.to_owned());
            }
        }
    }
    for (mut value, bits) in pending_constraints {
        let mut steps = 0usize;
        while let Some(next) = aliases.get(&value) {
            value = next.clone();
            steps += 1;
            ensure!(steps <= instructions.len(), "cyclic native input alias");
        }
        if let Some(input) = value.strip_prefix("%input_") {
            bit_constraints
                .entry(input.to_owned())
                .or_default()
                .push(bits);
        }
    }
    Ok(RelationInputEvidence {
        declared,
        order: declared_order,
        bit_constraints,
        zero_constraints,
    })
}

fn validate_relation_evidence(
    evidence: &RelationInputEvidence,
    physical: &PhysicalRelationInputs,
    circuit_inputs: &BTreeMap<String, (String, String)>,
    instructions: &[Json],
) -> Result<()> {
    ensure!(
        evidence.declared == physical.by_name,
        "native relation input map differs from witness binding"
    );
    ensure!(
        evidence.order == physical.order,
        "native relation input order differs from witness binding"
    );
    for (name, bits) in &physical.byte_constraints {
        ensure!(
            evidence
                .bit_constraints
                .get(name)
                .is_some_and(|values| values.contains(bits)),
            "native byte input lacks its exact chunk range constraint"
        );
    }
    for (name, (type_token, _)) in circuit_inputs {
        let required_bits = match ScalarType::parse(type_token)? {
            ScalarType::Native => None,
            ScalarType::Bool => Some(1),
            ScalarType::UInt(maximum) if maximum.bits() == 0 => {
                ensure!(
                    evidence.zero_constraints.contains(name.as_str()),
                    "native zero-bound input lacks equality to zero"
                );
                None
            }
            ScalarType::UInt(maximum) => Some(maximum.bits()),
            ScalarType::Bytes32
            | ScalarType::Bytes(_)
            | ScalarType::OpaqueBytes
            | ScalarType::OpaqueString => None,
            ScalarType::JubjubScalar | ScalarType::JubjubPoint => None,
            ScalarType::Foreign(_) => None,
        };
        if let Some(bits) = required_bits {
            ensure!(
                evidence
                    .bit_constraints
                    .get(name)
                    .is_some_and(|values| values.contains(&bits)),
                "native relation does not constrain the declared witness input width"
            );
        }
        if matches!(type_token.as_str(), "JubjubScalar" | "JubjubPoint") {
            validate_curve_input_bridge(instructions, name, type_token)?;
        }
    }
    Ok(())
}

fn validate_curve_input_bridge(instructions: &[Json], name: &str, token: &str) -> Result<()> {
    let equal = |a: &str, b: &str| {
        instructions.iter().any(|instruction| {
            instruction["op"] == "constrain_eq"
                && ((instruction["a"] == a && instruction["b"] == b)
                    || (instruction["a"] == b && instruction["b"] == a))
        })
    };
    let input = format!("%input_{name}");
    let valid = if token == "JubjubScalar" {
        instructions.iter().any(|conversion| {
            conversion["op"] == "jubjub_scalar_from_native"
                && conversion["native"] == input
                && conversion["output"].as_str().is_some_and(|scalar| {
                    instructions.iter().any(|encoding| {
                        encoding["op"] == "encode"
                            && encoding["input"] == scalar
                            && encoding["outputs"].as_array().is_some_and(|outputs| {
                                outputs.len() == 1
                                    && outputs[0]
                                        .as_str()
                                        .is_some_and(|value| equal(&input, value))
                            })
                    })
                })
        })
    } else {
        let x = format!("{input}_x");
        let y = format!("{input}_y");
        instructions.iter().any(|conversion| {
            conversion["op"] == "from_coordinates"
                && conversion["inputs"] == json!([x, y])
                && conversion["output"].as_str().is_some_and(|point| {
                    instructions.iter().any(|projection| {
                        projection["op"] == "into_coordinates"
                            && projection["point"] == point
                            && projection["outputs"].as_array().is_some_and(|outputs| {
                                outputs.len() == 2
                                    && outputs[0].as_str().is_some_and(|value| equal(&x, value))
                                    && outputs[1].as_str().is_some_and(|value| equal(&y, value))
                            })
                    })
                })
        })
    };
    ensure!(valid, "native curve input lacks canonical roundtrip bridge");
    Ok(())
}

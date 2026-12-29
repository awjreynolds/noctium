use anyhow::{Result, bail, ensure};
use noctium_runtime::{Environment, Expr, canonical_field, evaluate};

fn constant(value: &str) -> Box<Expr> {
    Box::new(Expr::Constant {
        value: value.into(),
    })
}

fn point(x: &str, y: &str) -> Box<Expr> {
    Box::new(Expr::JubjubFromCoordinates {
        x: constant(x),
        y: constant(y),
    })
}

fn scalar(value: &str) -> Result<Box<Expr>> {
    let expr = Expr::JubjubScalarFromNative {
        value: constant(value),
    };
    let result = evaluate(&expr, &Environment::new())?.public_json();
    ensure!(result["value"] == value, "invalid scalar");
    Ok(Box::new(expr))
}

fn coordinates(operation: &str, values: &[String]) -> Result<serde_json::Value> {
    for value in values {
        canonical_field(value)?;
    }
    let expr = match (operation, values) {
        ("point", [x, y]) => *point(x, y),
        ("generator", [n]) => Expr::JubjubMulGenerator { scalar: scalar(n)? },
        ("multiply", [x, y, n]) => Expr::JubjubMul {
            point: point(x, y),
            scalar: scalar(n)?,
        },
        ("negate", [x, y]) => Expr::JubjubNeg { point: point(x, y) },
        ("add", [x, y, u, v]) => Expr::JubjubAdd {
            left: point(x, y),
            right: point(u, v),
        },
        _ => bail!("invalid curve request"),
    };
    Ok(evaluate(&expr, &Environment::new())?.public_json())
}

pub(crate) fn invalid_coordinates(error: &anyhow::Error) -> bool {
    matches!(
        error.root_cause().to_string().as_str(),
        "invalid Jubjub point"
            | "noncanonical Jubjub point encoding"
            | "Jubjub coordinates do not round trip"
    )
}

pub(super) fn run(revision: &str) -> Result<()> {
    let (operation, values): (String, Vec<String>) =
        serde_json::from_reader(std::io::stdin().lock())?;
    let result = match coordinates(&operation, &values) {
        Err(error) if operation == "point" && invalid_coordinates(&error) => {
            print!("{revision} point invalid");
            return Ok(());
        }
        result => result?,
    };
    let (Some(x), Some(y)) = (result["x"].as_str(), result["y"].as_str()) else {
        bail!("invalid point result")
    };
    print!("{revision} {operation} {x} {y}");
    Ok(())
}

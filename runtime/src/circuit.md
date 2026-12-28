An ordinary ZKIR circuit accepted by [`load_circuit`]. The loader checks the
version and refuses inner proofs. A compiler record or verified bundle binds
the circuit to a plan.

```compile_fail,E0423
use noctium_runtime::{CheckedCircuit, zkir::IrSource};
fn bypass(raw: IrSource) -> CheckedCircuit {
    CheckedCircuit(raw)
}
```

```compile_fail,E0308
use noctium_runtime::{Execution, check, zkir::IrSource};
#[derive(serde::Deserialize)]
struct Record { circuit: IrSource }
fn bypass(execution: &Execution, decoded: Result<Record, serde_json::Error>) {
    check(execution, &decoded.unwrap().circuit).unwrap();
}
```

```compile_fail,E0277
use noctium_runtime::CheckedCircuit;
fn decode(bytes: &[u8]) -> serde_json::Result<CheckedCircuit> {
    serde_json::from_slice(bytes)
}
```

```compile_fail,E0596
use noctium_runtime::CheckedCircuit;
fn change(circuit: &mut CheckedCircuit) {
    circuit.inner_vks.push(vec![1]);
}
```

use transient_crypto::curve::Fr;

/// The public transcript of a claim that returns one value and stores it in ledger cell zero.
/// `stored_atom` is the ledger's code of the cell's alignment: -2 for a field, 1 for one byte.
pub fn expected(result: Fr, stored_atom: i64) -> [Fr; 20] {
    let mut impact = [
        16,
        1,
        1,
        -2,
        0,
        12,
        1,
        -2,
        0,
        16,
        1,
        1,
        1,
        0,
        17,
        1,
        1,
        stored_atom,
        0,
        145,
    ]
    .map(|n| {
        let magnitude = Fr::from(n.unsigned_abs());
        if n < 0 { Fr(-magnitude.0) } else { magnitude }
    });
    for index in [4, 8, 18] {
        impact[index] = result;
    }
    impact
}

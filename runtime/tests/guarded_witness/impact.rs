use transient_crypto::curve::Fr;

pub fn expected(x: Fr) -> [Fr; 20] {
    // Public input push and equality, cell index zero, replacement and insert.
    let mut impact = [
        16, 1, 1, -2, 0, 12, 1, -2, 0, 16, 1, 1, -2, 0, 17, 1, 1, -2, 0, 145,
    ]
    .map(|n| {
        if n == -2 {
            Fr(-Fr::from(2u64).0)
        } else {
            Fr::from(n as u64)
        }
    });
    for index in [4, 8, 18] {
        impact[index] = x;
    }
    impact
}

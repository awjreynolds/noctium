# A second reading of the hostile values record

This is an independent reading, not a rerun of Midnight's constraint checker.
The reader first reconstructed the rows from the number lists in
`proofs/EitherKeyBytesFront.lean` and `proofs/EitherKeyBytesBack.lean`.
The input circuit is 13,698 bytes with SHA-256
`7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2`.
The separately supplied record is 38,238 bytes, SHA-256
`76fc9485acf7f8861b8fda2411d9279392cd13cc3d0a2ced8549c7a4d1be74b3`.
The record names commit `82510c76853310790dcf2c8d2a1a72dd01b335c5`; that is not
the base of this reader. The circuit bytes, not the record's commit, establish
which circuit we inspected. The original reader, Lean hostile tests, and
Rust hostile-wire producer were not used.

Run `python3 scripts/proofs/read-hostile-record.py` and
`python3 tests/test_read_hostile_record.py`. Both need
`docs/development/either-key-hostile.json` and refuse its absence.
The supplied record is not part of this patch. Its hash was checked when
received; the reader deliberately reads the structure, rather than refusing
every edit based on the supplied record's digest.

## Totals and situations

There are 165 numbered rows and 114 distinct values written by them. Each
value has exactly one producer and one record entry. All recorded row
numbers and operation kinds match their producer. The record groups
changes by value and gives counts, not the actual individual assignments.

| Quantity | Reader result |
| --- | ---: |
| Distinct named values | 114 |
| Sum of reported distinct candidate values across wires | 1,083 |
| Recorded wire cases | 5,312 |
| Wire cases refused | 5,271 |
| Wire cases accepted | 41 |
| Additional named multi-value cases, all recorded as refused | 17 |
| Total changed cases | 5,329 |
| Total refused | 5,288 |

The 5,312 wire cases equal 5,271 refused plus 41 accepted, and adding
17 named refusals gives 5,329. The number 13,479 for both circuits is
consistent with 5,329 changed cases plus 8,145 comparison cases plus five
unmodified baseline situations. The record does not say whether its total
includes those five baselines. The raw subtraction leaves five; we cannot
independently check the combined count without the comparison record.
The separate 215 statement cases lack a breakdown in this record.

The SHA-256 of each public test code gives its fingerprint. The circuit
uses a one-byte high limb and a 31-byte little-endian low limb. Both
recorded fingerprints agree in every situation. The code referred to
as wrong has a different fingerprint. The public stopped bit is zero
except in the stopped situation. No actual recovery code is needed.

| Situation | Expected from code fingerprint and stopped bit | Record |
| --- | --- | --- |
| code A | accepts | agrees |
| code B | accepts | agrees |
| wrong code | refuses | agrees |
| stopped, code B | refuses | agrees |
| equal fingerprints | accepts | agrees |

These are logical expected results; the record cannot establish that the
checker ran them.

## Reachability of refusal rows

For each wire, the reader builds a forward dependency set from the
circuit, including the producing row itself. All reached constraint
labels name a real row of the recorded kind. The suffix is checked for
compatibility with its operation, not proven to name a physical gate:
the row JSON does not carry native constraint names or physical cells.

For 298 recorded refusals, the named row is outside the forward set.
The table accounts for each group. Row 75 is already false in the stopped
scenario, independently of these changed values. The record aggregates
across scenarios, so it does not prove every row-75 case came from that
scenario. Two row pairs have representation changes that can share a
cell; their physical cell identities are not in the circuit. A third
pair is less clear. A native cell layout or per-case assignments would
be needed to settle it. None is silently treated as proved.

| Wire | Producer row | Refusal row | Count | Reading |
| --- | ---: | ---: | ---: | --- |
| `%input_code_byte_0` | 0 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_1` | 2 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_2` | 4 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_3` | 6 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_4` | 8 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_5` | 10 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_6` | 12 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_7` | 14 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_8` | 16 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_9` | 18 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_10` | 20 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_11` | 22 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_12` | 24 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_13` | 26 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_14` | 28 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_15` | 30 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_16` | 32 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_17` | 34 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_18` | 36 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_19` | 38 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_20` | 40 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_21` | 42 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_22` | 44 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_23` | 46 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_24` | 48 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_25` | 50 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_26` | 52 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_27` | 54 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_28` | 56 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_29` | 58 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_30` | 60 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input_code_byte_31` | 62 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input__noctium_bytes_a_0` | 64 | 75 | 5 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input__noctium_bytes_a_1` | 66 | 75 | 5 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input__noctium_bytes_b_0` | 68 | 75 | 10 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%input__noctium_bytes_b_1` | 70 | 75 | 10 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%v63` | 137 | 136 | 35 | row 137 converts row 136's hash bytes into native limbs |
| `%v63` | 137 | 75 | 10 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%v70` | 144 | 75 | 4 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%v71` | 145 | 75 | 6 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%v75` | 149 | 148 | 9 | row 149 encodes row 148's Boolean into a native value |
| `%v75` | 149 | 75 | 2 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |
| `%v76` | 161 | 136 | 8 | row 161 selects a literal; row 136 reports a fixed assignment; shared constant cell is possible but cannot be determined |
| `%v76` | 161 | 75 | 2 | already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded |

The 246 row-75 refusals are compatible with an already-refused situation.
Rows 136 and 137 explain 35 refusals: `%v63` is a limb obtained from the
hash bytes in row 136. Rows 148 and 149 explain nine more: `%v75` encodes the
Boolean OR of row 148. These are plausible representation aliases, not
confirmed cell allocation. Eight refusals of `%v76` name row 136, a fixed
assignment. Row 161 selects literal 1; a fixed cell might be shared, but
the circuit cannot establish the identity. This group remains unresolved,
not evidence that row 136 depends on row 161.

Every named multi-wire case has a reachable refusal row or the same
representation relation. In particular, the named final assertion case
changes `%v75` and names row 148; encoding at row 149 explains the
possible same-cell relation. The named case's narrative and exact
changed values cannot be reproduced from the summary.

## The 41 accepted changes

All 41 acceptances are reported for public inputs. The following
ordinal ranges count each recorded acceptance once, without pretending
that the record contains its changed value or scenario.

| Value | Accepted case ordinals within this value | Verdict for each |
| --- | --- | --- |
| `%input__noctium_bytes_a_0` | 1–10 | public A high limb; must agree with ledger read at row 153 |
| `%input__noctium_bytes_a_1` | 1–10 | public A low limb; must agree with ledger read at row 153 |
| `%input__noctium_bytes_b_0` | 1–10 | public B high limb; must agree with ledger read at row 156 |
| `%input__noctium_bytes_b_1` | 1–10 | public B low limb; must agree with ledger read at row 156 |
| `%input_already` | 1 | public stopped bit; must agree with ledger read at row 159 |

The circuit allows either fingerprint, so an altered unused fingerprint
can pass the internal constraints. The stopped bit can also make an
otherwise valid code's assignment appear to be on a running contract.
For a call against the unchanged original contract state, the public
inputs must agree with the ledger reads. A ledger/statement binding check
must refuse mismatched inputs. This record does not show that refusal.
The full values and scenarios for those 41 cases are absent; the reader
prints an ordinal verdict per reported acceptance, not an invented case
assignment.

## Fields and what cannot be checked from the circuit

The structural check rejects missing required fields, unknown fields in
fixed schemas, duplicate keys, duplicate list cases, incompatible labels,
and broken arithmetic. The generated mutation test changes, removes and
adds an entry at every record field and list position. It allows a
surviving mutation only in these declared semantic blind spots:

- `commit`: the record names a historical revision, not an independently
  established run; only its 40-digit format is checked.
- `testFiles` and its entries: the circuit does not establish which
  producer/test files ran or their historical digests; shape is checked.
- `statementCases`: count only; no breakdown.
- `controlContract.circuitSha256`: format and difference from stop digest
  only; the comparison circuit is not supplied here.
- `wires.*.values`: distinct candidate count is not derivable from a
  summary without the candidates. A positive count no larger than the
  case count is required. The aggregate counts, refusal labels and
  their sums are checked, not the individual outcomes.
- `situations.wrong code.publicTestCode`: any distinct wrong
  fingerprint satisfies this scenario; the exact chosen wrong code is
  not established by the circuit.
- `named[*].case` and `named[*].changed` members: text and selected wire
  identities are not independently established; nonempty unique known
  wires and reachable refusal constraints are required. Exact named
  assignment values and scenario-level outcomes are not provided.

The report's `differences: 0` must match the claim, but cannot independently
prove the native or model comparison. Refusal label suffixes cannot be
validated against native gates beyond row-operation compatibility; a
coordinated change of mutually consistent counts can evade a structural
check. The record cannot prove that any run took place. No helper values
inside the hash were searched. The stated checker was Midnight's constraint
checker without a real proof.

## Issue #35, demand by demand

- Run one valid assignment for each code against the emitted circuit:
  the two baseline situations are recorded and their public fingerprints
  agree with the expected values. Actual execution is unconfirmed.
- Try hostile values against the same constraints: the summary accounts
  for 5,329 changes. It lacks raw changed assignments and cannot establish
  the run or each native constraint outcome.
- Record the circuit digest: independently matched.
- Record the role of each changed input: every 114 wire roles and producer
  rows agree.
- Record the constraint which refused each bad assignment: all aggregated
  labels name real rows of compatible kinds. Eight counts have unresolved
  fixed-cell identity and the record does not specify each assignment.
  All 41 accepted changes require a later statement/ledger match; their
  later refusal is not in this record.
- Keep both codes private: only explicitly public test codes were used;
  no production recovery code or proof privacy property was checked.

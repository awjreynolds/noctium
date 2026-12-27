# Changed criteria of the native rows

Noctium has moved from Ledger 9 to Ledger 10 with ZKIR 4.0.0-rc.2. What some rows of the [acceptance table](native-220.json) ask for has changed since Ledger 9. The causes are the move itself, the new coin design of Noctium, Compact 0.38.0 and stricter checks. This page lists each changed criterion with its reason. It compares the table with revision e8bf5b5a3, the last one for Ledger 9. A criterion that is not listed here has its old text.

The fields are `behavior`, `domain`, `success`, `boundary` and `requiredWork`. [How a row is accepted](native-220.md)

| Row | Field | Why it changed |
| --- | --- | --- |
| C-ADT-CELL-READ | `boundary` | The record test rejects a Null slot and stale digest. Separate opaque-cell checks retain alignment and projection rejection. |
| C-ADT-CELL-WRITECOIN | `behavior` | There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-CELL-WRITECOIN | `domain` | A coin has no index in the contract state, because the offer builder finds it by its commitment. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. |
| C-ADT-CELL-WRITECOIN | `success` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-ADT-CELL-WRITECOIN | `boundary` | There is no booking step, because the offer is built from the claims of the call. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. This is weaker in one point: `knownCoin` stores a coin without a claim, and nothing checks that the contract owns it. The old rule refused a coin without a booking. |
| C-ADT-CELL-WRITECOIN | `requiredWork` | The funded record lacks both the wallet deposit into a Cell and the spend from that Cell. |
| C-ADT-HISTORICMERKLETREE-HISTORY | `requiredWork` | The C receipt is of an earlier target and deleted. The row asks for a new run through the C snapshot reader. |
| C-ADT-HISTORICMERKLETREE-INSERTHASH | `requiredWork` | The live program appends a digest before the typed leaf and two digests after the history clear. |
| C-ADT-HISTORICMERKLETREE-INSERTHASHINDEX | `requiredWork` | More is asked for: the refusal of an index past the end must start from the state of an accepted call and give its exact reason. |
| C-ADT-KERNEL-BALANCE | `requiredWork` | The Ledger 10 transition record supports the same-call and stale-read comparison, while the same-call checks remain offline. |
| C-ADT-KERNEL-BALANCEGREATERTHAN | `domain` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-BALANCEGREATERTHAN | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-BALANCELESSTHAN | `domain` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-BALANCELESSTHAN | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-CHECKPOINT | `requiredWork` | Separate full and partial Ledger 10 receipts now support the marker-order and partial-prefix comparison, resolving the earlier Ledger 9-only gap. |
| C-ADT-KERNEL-CLAIMUNSHIELDEDCOINSPEND | `requiredWork` | The collision test checks four recipient claims separately from self-payment. |
| C-ADT-KERNEL-CLAIMZSWAPCOINRECEIVE | `boundary` | The criterion states the rule: a call that makes the same kind of claim twice for one shielded coin is refused. |
| C-ADT-KERNEL-CLAIMZSWAPCOINRECEIVE | `requiredWork` | The funded CoinClaims calls do not replace a raw-claims receipt. |
| C-ADT-KERNEL-CLAIMZSWAPCOINSPEND | `boundary` | The criterion states the rule: a call that makes the same kind of claim twice for one shielded coin is refused. "Absent" is written out as its two cases: a claim that is left out, and a claimed spend without a matching output. |
| C-ADT-KERNEL-CLAIMZSWAPCOINSPEND | `requiredWork` | The funded CoinClaims calls do not replace a raw-claims receipt. |
| C-ADT-KERNEL-CLAIMZSWAPNULLIFIER | `boundary` | The criterion states the rule: a call that makes the same kind of claim twice for one shielded coin is refused. |
| C-ADT-KERNEL-CLAIMZSWAPNULLIFIER | `requiredWork` | The funded CoinClaims calls do not replace a raw-claims receipt. |
| C-ADT-KERNEL-MINTSHIELDED | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and says what is checked offline. |
| C-ADT-LIST-ISEMPTY | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it. |
| C-ADT-LIST-POPFRONT | `boundary` | In Compact 0.38.0 a pop of an empty List changes nothing. It no longer writes Null. |
| C-ADT-LIST-POPFRONT | `requiredWork` | More is asked for: the state after an empty pop, and the order of the pops, are compared with a named Compact program. |
| C-ADT-LIST-PUSHFRONTCOIN | `behavior` | There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-LIST-PUSHFRONTCOIN | `domain` | The limit of 13 parent Maps is unchanged; only the booking and the recipient are gone. |
| C-ADT-LIST-PUSHFRONTCOIN | `success` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-ADT-LIST-PUSHFRONTCOIN | `boundary` | The old booking and recipient checks are absent. Evidence supports missing-parent rejection and path-local insertion. The earlier knownCoin ownership gap still applies. |
| C-ADT-LIST-PUSHFRONTCOIN | `requiredWork` | Only the booking is dropped. There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-LIST-RESETTODEFAULT | `domain` | In Compact 0.38.0 an empty pop no longer writes Null, so a Null can only stand there for another reason. |
| C-ADT-MAP-INSERTCOIN | `behavior` | An insert under a used key is refused, so it is no upsert. |
| C-ADT-MAP-INSERTCOIN | `domain` | Offline tests cover opaque and Jubjub keys. A Native key on the ledger and insertion below 14 parents still lack evidence. |
| C-ADT-MAP-INSERTCOIN | `success` | An overwrite would lose a stored coin, so the circuit refuses it; a call can remove the coin and then insert another under that key. |
| C-ADT-MAP-INSERTCOIN | `boundary` | There is no booking step, because the offer is built from the claims of the call. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. An insert under a used key is refused, so that no stored coin is lost. This is weaker in one point: `knownCoin` stores a coin without a claim, and nothing checks that the contract owns it. The old rule refused a coin without a booking. |
| C-ADT-MAP-INSERTCOIN | `requiredWork` | Offline tests cover opaque and Jubjub keys. A Native key on the ledger and insertion below 14 parents still lack evidence. |
| C-ADT-MAP-ISEMPTY | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it. |
| C-ADT-MAP-SIZE | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and adds the overwrite of an existing key. |
| C-ADT-MERKLETREE-INSERTHASH | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it. |
| C-ADT-MERKLETREE-INSERTHASHINDEX | `requiredWork` | More is asked for: the refusal of an index past the end must start from the state of an accepted call and give its exact reason. |
| C-ADT-MERKLETREE-INSERTINDEX | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and adds the write over an occupied position. |
| C-ADT-SET-INSERTCOIN | `behavior` | There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-SET-INSERTCOIN | `domain` | The new coin design takes less here than the old one: 13 parent Maps instead of 14, because a coin is now stored by the ordinary insert into a record Set. The row stays open for it. A received coin always belongs to the contract, so there is no recipient that could be wrong. |
| C-ADT-SET-INSERTCOIN | `success` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-ADT-SET-INSERTCOIN | `boundary` | A receive builds its offer from the call's claims without a booking step. The prior knownCoin ownership gap remains explicit, and tests cover missing parents, bad amounts, and duplicate Set insertion. The live receipt still needs complete artifact digests. |
| C-ADT-SET-INSERTCOIN | `requiredWork` | The record Set insertion path allows at most 13 parent Maps. |
| C-ARTIFACT-HOST | `domain` | K9 is the size of the Ledger 10 bundle and replaces the Ledger 9 value K7. |
| C-ARTIFACT-HOST | `requiredWork` | The corpus and input checks remain mandatory. Cross-host qualification is [paused](../development/paused-hosts.md) pending same-bundle comparisons on Ledger 10. |
| C-ARTIFACT-LEDGER | `requiredWork` | Both Ledger 10 receipts require fresh source hashes and separate checks of full and prefix states. |
| C-ARTIFACT-MANIFEST | `requiredWork` | Swapping Boolean roles in the Compact oracle alone does not exercise bundle assembly. |
| C-ARTIFACT-ZKIR | `domain` | The target is now Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. |
| C-ARTIFACT-ZKIR | `requiredWork` | Both finalized fixtures are Ledger 10 and match the regenerated bundles and installed verifier keys, replacing the earlier Ledger 9 evidence. |
| C-CONTRACT-INTERFACE | `boundary` | The source checks cover method shape, duplicates, nominal references, and reachable witness or private-state effects. Purity lacks a Noctium marker, as the prior requirement noted, so the new boundary omits it. |
| C-CONTRACT-INTERFACE | `requiredWork` | Both Ledger 10 receipts match current source and circuit/plan digests and record finalized state changes. This resolves the prior stale-source concern. The source still lacks a purity marker. |
| C-DIAGNOSTIC | `requiredWork` | The text no longer calls the record retained. The checks it asks for are unchanged. |
| C-EVENT-EMIT | `requiredWork` | Ledger 10 evidence now covers five delivered logs and six indexer mutations. Rollback rejection is checked separately, resolving the earlier offline-delivery gap. |
| C-LANG-DEFAULT | `success` | This narrows the success claim by removing the blanket empty-collections statement. The ContractRef test rejects the nominal binding. |
| C-LANG-FIELD | `boundary` | Both frontends reject mixed Field and UInt equality without an explicit Field cast, while mixed arithmetic stays supported. |
| C-LANG-MODULE | `requiredWork` | The demand is wider: cycles and ambiguous names must be refused too. The text names the check that does it. |
| C-LANG-PURITY | `requiredWork` | The parameters are those that the Ledger 10 test reads: K9 in place of K6. |
| C-LANG-SCOPE | `boundary` | Valid patterns leave unselected members alone. Unknown and duplicate fields, wrong arity and private projections remain covered by rejection checks. |
| C-LANG-STRUCT | `success` | Compact 0.38.0 evaluates the spread first and then the fields in the order they are written. The old text described Compact 0.36.1. |
| C-LANG-TUPLE | `success` | The tuple and Unit tests confirm ordered projection and zero Unit fields. The positive evidence still checks one producer callback. |
| C-LANG-UINT | `success` | The native replay stores 510 for 255 plus 255. The zero-only multiply fixture preserves a zero maximum, so the wording replaces the earlier return phrasing with the observed state write. |
| C-PRIVATE-INPUT | `behavior` | The all-private export keeps caller and provider inputs private, and the substituted disclosed byte fails the native relation as described. |
| C-PRIVATE-STATE | `requiredWork` | The row now asks for a Ledger 10 record in place of the call at height 55361 and its compiler. "If inputs differ" went, because they do differ. |
| C-SDK-INTEGRATION | `domain` | The witness circuit needs K9 on the new target. |
| C-SDK-INTEGRATION | `success` | The retained Rust and Chrome record supports result 14, one broadcast, and one private commit per host. It reports 1486 state bytes, while the old 1482-byte figure came from the separate Ledger 9 indexer receipt, so the new wording drops size and digest. |
| C-SDK-INTEGRATION | `boundary` | The retained checks show denied approval and changed-state rejection. Client checks cover wrong network and stale journal. The new text names supported recovery boundaries. |
| C-SDK-INTEGRATION | `requiredWork` | The retained indexer record uses Ledger 9 and lacks current circuit and plan digests. |
| C-STATE-CONSTRUCTOR | `domain` | The limit is now 3375 state fields in place of 16 state slots, because Noctium nests the root of the state. The text says that this row covers no constructor proof, where it said that there was none on Ledger 9. That is a limit of the row. |
| C-STATE-CONSTRUCTOR | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STATE-NESTED | `behavior` | Nested tree checks preserve sibling paths across reads, writes, and resets. Parent initialization is covered by the boundary. |
| C-STATE-NESTED | `boundary` | Static guards reject nested Kernel and incomplete paths. Active missing parents reject and inactive reads preserve state. |
| C-STATE-NESTED | `requiredWork` | The finalized state needs comparison with the predicted state after setupAndAppend. |
| C-STATE-SEALED | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-BLOCKTIMEGT | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-BLOCKTIMEGTE | `requiredWork` | The live test records only the strict comparisons. The inclusive result still needs a comparison and a receipt. |
| C-STDLIB-BLOCKTIMELT | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-BLOCKTIMELTE | `requiredWork` | The live test records only the strict comparisons. The inclusive result still needs a comparison and a receipt. |
| C-STDLIB-CREATEZSWAPINPUT | `behavior` | Offer tests distinguish a prior-block input from a same-transaction transient. |
| C-STDLIB-CREATEZSWAPINPUT | `domain` | The UInt64 limits belonged to the booking. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-CREATEZSWAPINPUT | `success` | The old five-unit and seven-unit examples belonged to the earlier test. Current evidence keeps both coin paths and separate checkpoint offers. |
| C-STDLIB-CREATEZSWAPINPUT | `boundary` | The prior-block and same-transaction paths need fully applied payAndReceive and through calls. The old-root test rebuilds the offer. |
| C-STDLIB-CREATEZSWAPINPUT | `requiredWork` | The prior-block and same-transaction paths need fully applied payAndReceive and through calls. The old-root test rebuilds the offer. |
| C-STDLIB-CREATEZSWAPOUTPUT | `behavior` | The Compact runner stages one output for each recipient arm and shows distinct recipient-tagged commitments. |
| C-STDLIB-CREATEZSWAPOUTPUT | `success` | Native tests match both five-unit commitments. Offer tests decrypt a separate ten-unit wallet output and confirm contract outputs lack wallet ciphertext. |
| C-STDLIB-CURVE25519BASE | `requiredWork` | A Ledger 10 receipt is asked for in addition. |
| C-STDLIB-CURVE25519POINT | `requiredWork` | More is asked for: the receipt must name the Ledger 10 target. |
| C-STDLIB-CURVE25519POINTX | `requiredWork` | The size is the one that the Ledger 10 command uses: K10 in place of K11. |
| C-STDLIB-CURVE25519POINTY | `requiredWork` | The size is the one that the Ledger 10 command uses: K10 in place of K11. |
| C-STDLIB-CURVE25519SCALAR | `requiredWork` | A Ledger 10 receipt and ZKIR 4 circuits are asked for in addition. |
| C-STDLIB-DESERIALIZE | `success` | The scalar decoder refuses nonzero tails and values at the order. The padded Maybe case uses a separate aggregate codec. |
| C-STDLIB-DESERIALIZE | `requiredWork` | Two named tests show the enum and foreign-field results. They replace two receipts of an earlier target. |
| C-STDLIB-ECADD | `requiredWork` | The recheck that is asked for is unchanged. The missing input is gone, because a named run makes the 72 Compact results from source. |
| C-STDLIB-ECMUL | `requiredWork` | The recheck that is asked for is unchanged. The missing input is gone, because a named run makes the 72 Compact results from source. |
| C-STDLIB-ECMULGENERATOR | `requiredWork` | The recheck that is asked for is unchanged. The missing input is gone, because a named run makes the 72 Compact results from source. |
| C-STDLIB-ED25519SIGNATURE | `requiredWork` | The prior concern was that wrong-record and wrong-curve mutations hit the k1 arm. The shared record test now checks Ed25519 identity, point type, missing scalar, scalar order, and the returned frame. |
| C-STDLIB-ED25519VERIFY | `requiredWork` | Both frontends cover 960, 961 and 1024 bytes and reject 1025, matching the current checks and replacing the old unsupported-domain claim. |
| C-STDLIB-INV | `requiredWork` | The size is the one that the Ledger 10 test requires: K12 in place of K14. |
| C-STDLIB-JUBJUBPOINTX | `requiredWork` | The retained replay checks the x projection against generator, identity, and other group cases. It makes no current proof claim, matching the narrower follow-up. |
| C-STDLIB-JUBJUBPOINTY | `requiredWork` | Current source replay checks y projections. The retained K6 proof stays separate, so this wording avoids claiming a fresh proof. |
| C-STDLIB-JUBJUBSCALAR | `requiredWork` | The typed-admission receipt pins the Ledger 10 target and source identities, and the native check matches both artifact digests. The earlier Ledger 9 gap is resolved. |
| C-STDLIB-JUBJUBSCHNORRVERIFY | `success` | Both native paths check typed responses against the ordered challenge. Identity announcements verify. Changing the final field fails. |
| C-STDLIB-JUBJUBSCHNORRVERIFY | `requiredWork` | Both native paths cover 1020, 1021, and 1024 fields, and both frontends reject 1025, resolving the earlier unverified-boundary gap. |
| C-STDLIB-MERGECOIN | `behavior` | CoinClaims reads two stored coins, merges them, and stores the result. The earlier name-only rationale missed this stateful behavior. |
| C-STDLIB-MERGECOIN | `domain` | The UInt64 limit belonged to the booking; the largest sum is now 2^128 - 1. |
| C-STDLIB-MERGECOIN | `success` | Only the wording changed. |
| C-STDLIB-MERGECOIN | `boundary` | A missing booking cannot occur. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-MERGECOIN | `requiredWork` | The retained CoinClaims receipt is marked incomplete for artifact digests. The prior reason only said no case was dropped. A fresh finalized stored merge tied to both plan and circuit digests remains needed. |
| C-STDLIB-MERGECOINIMMEDIATE | `behavior` | Only the name of the operation and of the record changed. |
| C-STDLIB-MERGECOINIMMEDIATE | `domain` | The zero index and the UInt64 limit are gone. A coin has no index in the contract state, because the offer builder finds it by its commitment. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-MERGECOINIMMEDIATE | `success` | Tests return and store 12 from 5 and 7, claim both input nullifiers, and show the first collect stores without merging. The received input becomes a transient and the merged output claim remains covered. |
| C-STDLIB-MERGECOINIMMEDIATE | `boundary` | The received-merge tests reject color mismatch and overflow and pass again on a valid call. The old 2^64 refusal belonged to booking. This merge is bounded by 2^128 - 1. |
| C-STDLIB-MERGECOINIMMEDIATE | `requiredWork` | The zero-index requirement was dropped because contract state finds the coin by commitment. A finalized received merge exists, but its receipt has incomplete artifact digests, so transient verification needs a matching receipt. |
| C-STDLIB-MERKLETREEPATHROOTNOLEAFHASH | `success` | Depth-zero tests return the supplied Native leaf. Depth-two and depth-three cases verify the ordered fold. Naming the result as MerkleTreeDigest matches the typed contract. |
| C-STDLIB-MERKLETREEPATHROOTNOLEAFHASH | `boundary` | Provider checks reject direction 2, short paths, and wrong nominal IDs. The current replay does not test flipping a valid Boolean direction, so the new boundary drops that claim. |
| C-STDLIB-MERKLETREEPATHROOTNOLEAFHASH | `requiredWork` | The helper consumes a Native leaf. A valid direction flip tests the binding independently of direction range. |
| C-STDLIB-MINTSHIELDEDTOKEN | `success` | Grouped mint checks return nonce, color, and value, claim a spend, and claim a receive only for a self mint. |
| C-STDLIB-MINTSHIELDEDTOKEN | `requiredWork` | The digests of the old comparison sources are gone; all nine cases and the wallet mint stay. |
| C-STDLIB-MINTUNSHIELDEDTOKEN | `requiredWork` | The Ledger 10 receipt and test bind the seven-unit mint to balances 0 and 7 and reject a mismatched destination. The earlier Ledger 9 receipt is superseded. |
| C-STDLIB-MISC | `requiredWork` | The Ledger 10 logCatalog receipt matches current plan and circuit digests and the Compact payload reference, resolving the earlier Ledger 9-only gap. |
| C-STDLIB-NEG | `requiredWork` | The size is the one that the Ledger 10 test requires: K12 in place of K14. |
| C-STDLIB-PAUSED | `behavior` | The guarded helper emits Paused on its active path. The adjacent success and boundary text retains the event order and inactive behavior. |
| C-STDLIB-PAUSED | `boundary` | The helper rejects a reason field, emits no logs when disabled, and rejects an active-to-inactive transcript substitution. The new wording names those checks. |
| C-STDLIB-PERSISTENTCOMMIT | `success` | Checks match persistentCommitResult for counts 5 and 6 and show the commitment changes with its opening. The fresh-random-opening security claim stays outside this field while disclosure review remains unresolved. |
| C-STDLIB-QUALIFIEDSHIELDEDCOININFO | `behavior` | Noctium has one coin record, so there is no second record to encode. |
| C-STDLIB-QUALIFIEDSHIELDEDCOININFO | `domain` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-QUALIFIEDSHIELDEDCOININFO | `success` | The zero and maximum index are dropped. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-QUALIFIEDSHIELDEDCOININFO | `boundary` | An index of 2^64 cannot occur; a record with an added index is refused. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-QUALIFIEDSHIELDEDCOININFO | `requiredWork` | The index as the last field and the second native relation are gone, because there is one record without an index. |
| C-STDLIB-RECEIVESHIELDED | `behavior` | The statement gives the coin to the call, where the old one returned nothing. |
| C-STDLIB-RECEIVESHIELDED | `domain` | The booked index for Map storage is dropped. A coin has no index in the contract state, because the offer builder finds it by its commitment. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-RECEIVESHIELDED | `success` | The text says that each received coin is staged and claimed once. A stored coin has no index, because the offer builder finds it by its commitment. |
| C-STDLIB-RECEIVESHIELDED | `boundary` | A wrong booking cannot occur, and a repeated receive is refused with and without storage. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-RECEIVESHIELDED | `requiredWork` | The text names the runs that are still needed on the development ledger. The case of one coin given twice is kept. |
| C-STDLIB-SECP256K1ECDSAVERIFY | `boundary` | The verifier refuses an identity-key attempt, returns false for zero s, and rejects a changed private witness after a true result. Digest byte order remains a separate negative check. |
| C-STDLIB-SECP256K1POINTX | `boundary` | Native and proof checks reject identity and cross-curve inputs. Substituting kY for kX fails. |
| C-STDLIB-SECP256K1POINTY | `boundary` | Identity and cross-curve inputs reject, and the relation test rejects coordinate substitution, matching the corrected boundary wording. |
| C-STDLIB-SECP256R1ECDSAVERIFY | `boundary` | Tests cover identity and zero-s rejection and private-field mutation under a fixed true result. The fixture covers big-endian digest handling, which remains specified. |
| C-STDLIB-SECP256R1POINTX | `boundary` | Native checks reject identity and cross-curve points, reject rX/rY substitution, and bind the return commitment. The new wording condenses the prior proof-output detail. |
| C-STDLIB-SECP256R1POINTY | `boundary` | The native and proof checks reject identity, cross-curve input and coordinate substitution, matching the narrower wording. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `behavior` | The immediate spend example starts with a received coin. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `domain` | Only the wording changed. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `success` | The contract must store a payment to itself or give it up, so that no coin is lost. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `boundary` | An incorrect receive booking cannot occur. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `requiredWork` | No case is dropped. |
| C-STDLIB-SENDSHIELDED | `behavior` | The exact index is dropped. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-SENDSHIELDED | `domain` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-SENDSHIELDED | `success` | The contract must store a payment to itself or give it up, so that no coin is lost. |
| C-STDLIB-SENDSHIELDED | `boundary` | An incorrect receive booking cannot occur. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-SENDSHIELDED | `requiredWork` | No case is dropped. |
| C-STDLIB-SENDUNSHIELDED | `requiredWork` | The funded collision test checks four claims and the finalized balances. |
| C-STDLIB-SERIALIZE | `success` | The present codec writes two zero version bytes before the value. |
| C-STDLIB-SERIALIZE | `requiredWork` | The scalar replay now requires zero padding and refusal of the curve order. |
| C-STDLIB-SHIELDEDCOININFO | `requiredWork` | The second native relation belonged to the record with an index, which is gone. |
| C-STDLIB-TOKENTYPE | `requiredWork` | The argument checks already assert the reasons for malformed widths, bytes and records. The K13 proof still needs a run. |
| C-STDLIB-TRANSIENTCOMMIT | `success` | Tests match transientCommitResult at counts 5 and 6. The revised sentence avoids extending this evidence to freshness or privacy claims, which remain under disclosure review. |
| C-STDLIB-ZSWAPCOINPUBLICKEY | `requiredWork` | A new run compared with current Compact output replaces an old receipt, so it asks for no less. |
| C-ADT-COUNTER-READ | `requiredWork` | The fresh read checks zero. The committed artifact comparison covers the retained counter files. |
| C-ADT-COUNTER-RESETTODEFAULT | `requiredWork` | The committed artifact comparison checks the counter files separately from reset behavior. |
| C-ADT-KERNEL-CALLER | `requiredWork` | Both caller guards now resolve the typed address through contractCallerAddress. |
| C-ADT-KERNEL-CLAIMCONTRACTCALL | `requiredWork` | Only the Compact record covers order. The named-interface settlement has one claim. |
| C-ADT-LIST-HEAD | `requiredWork` | The named List checks read empty and populated heads. They do not run the Compact curve probe. |
| C-CONTRACT-CALL | `requiredWork` | Checked assembly refuses the stale sibling before ledger replay. |
| C-LANG-BYTES | `domain` | The byte tests cover 4097-byte operations and separate packed input and return limits. |
| C-LANG-BYTES | `requiredWork` | The byte tests cover 4097-byte operations and separate packed input and return limits. |
| C-LANG-DEFAULT | `domain` | The ContractRef guard fails on its nominal binding. The initialization test reads default Cells. |
| C-LANG-DEFAULT | `boundary` | The ContractRef guard fails on its nominal binding. The initialization test reads default Cells. |
| C-LANG-DEFAULT | `requiredWork` | The ContractRef guard fails on its nominal binding. The initialization test reads default Cells. |
| C-LANG-FUNCTION | `requiredWork` | The committed artifact comparison checks the embedded early-return plan against fresh emission. |
| C-LANG-LOOP | `domain` | The general range test reaches iteration 1025. Expansion and request budgets apply separately. |
| C-LANG-LOOP | `requiredWork` | The general range test reaches iteration 1025. Expansion and request budgets apply separately. |
| C-LANG-MODULE | `domain` | The imports select and rename exports across files. The examples do not use prefixed views. |
| C-LANG-PRAGMA | `domain` | Compact 0.38.0 reports language version 0.30.0. |
| C-LANG-SELECT | `requiredWork` | The source guards already reject crossed tuple bounds. |
| C-LANG-STRUCT | `domain` | The checked records use named fields and nested structures. |
| C-LANG-SUBTYPE | `success` | WidthImplementation implements NarrowWidth with an extra entry. A wider reference fails the declared interface check. |
| C-LANG-VECTOR | `domain` | The tests round-trip 1025 and 4096 elements. The expanded leaf budget differs from the type length limit. |
| C-LANG-VECTOR | `requiredWork` | The tests round-trip 1025 and 4096 elements. The expanded leaf budget differs from the type length limit. |
| C-PRIVATE-INPUT | `requiredWork` | Only the export selects one byte. The enabled constructor releases its whole provider result. |
| C-PRIVATE-WITNESS | `requiredWork` | The committed artifact comparison checks the embedded witness files. |
| C-SDK-MAINTENANCE | `success` | The signed operations use V5. The in-memory ledger exercises the lock. Finalized lock evidence is missing. |
| C-SDK-MAINTENANCE | `requiredWork` | The signed operations use V5. The in-memory ledger exercises the lock. Finalized lock evidence is missing. |
| C-STDLIB-CONSTRUCTJUBJUBPOINT | `boundary` | The Compact oracle covers valid pairs only. |
| C-STDLIB-DESERIALIZE | `behavior` | The scalar decoder refuses nonzero tails and values at the order. The padded Maybe case uses a separate aggregate codec. |
| C-STDLIB-DESERIALIZE | `boundary` | The scalar decoder refuses nonzero tails and values at the order. The padded Maybe case uses a separate aggregate codec. |
| C-STDLIB-ED25519VERIFY | `domain` | The verifier covers 961 and 1024 bytes and refuses 1025. |
| C-STDLIB-EVOLVENONCE | `requiredWork` | The named nonce checks exercise index and byte boundaries without a proof run. |
| C-STDLIB-JUBJUBSCHNORRSIGNATURE | `domain` | The response field has type JubjubScalar. |
| C-STDLIB-JUBJUBSCHNORRVERIFY | `domain` | The message limit excludes the four prefix coordinates. |
| C-STDLIB-KECCAK256 | `requiredWork` | The Lean guards check 1024 and 1025 bytes. They do not establish a separate target limit. |
| C-STDLIB-MERKLETREEPATH | `domain` | The sequence type and expanded layout have separate budgets. |
| C-STDLIB-MERKLETREEPATHROOTNOLEAFHASH | `domain` | The helper consumes a Native leaf. A valid direction flip tests the binding independently of direction range. |
| C-STDLIB-PUBLICADDRESS | `requiredWork` | The callback test generates its Compact input without checking a retained oracle digest. |
| C-STDLIB-SECP256K1POINTX | `domain` | Both checked points have even Y. |
| C-STDLIB-SECP256K1POINTY | `domain` | Both checked points have even Y. |
| C-STDLIB-SHIELDEDBURNADDRESS | `requiredWork` | The proof uses the official K9 parameters. |
| C-STDLIB-SHIELDEDSENDRESULT | `requiredWork` | The Compact coin fixture contains no source digest. |
| C-STDLIB-UNSHIELDEDMINT | `requiredWork` | The catalog emits this entry unconditionally. |
| C-STDLIB-USERADDRESS | `requiredWork` | The callback test generates its Compact input without checking a retained oracle digest. |

# Changed criteria of the native rows

Noctium has moved from Ledger 9 to Ledger 10 with ZKIR 4.0.0-rc.2. What some rows of the [acceptance table](native-220.json) ask for has changed since Ledger 9. The causes are the move itself, the new coin design of Noctium, Compact 0.38.0 and stricter checks. This page lists each changed criterion with its reason. It compares the table with revision e8bf5b5a3, the last one for Ledger 9. A criterion that is not listed here has its old text.

The fields are `behavior`, `domain`, `success`, `boundary` and `requiredWork`. [How a row is accepted](native-220.md)

| Row | Field | Why it changed |
| --- | --- | --- |
| C-ADT-CELL-WRITECOIN | `behavior` | There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-CELL-WRITECOIN | `domain` | A coin has no index in the contract state, because the offer builder finds it by its commitment. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. |
| C-ADT-CELL-WRITECOIN | `success` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-ADT-CELL-WRITECOIN | `boundary` | There is no booking step, because the offer is built from the claims of the call. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. This is weaker in one point: `knownCoin` stores a coin without a claim, and nothing checks that the contract owns it. The old rule refused a coin without a booking. |
| C-ADT-CELL-WRITECOIN | `requiredWork` | The exact index and the wallet recipient are gone. A coin has no index in the contract state, because the offer builder finds it by its commitment. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. |
| C-ADT-HISTORICMERKLETREE-HISTORY | `requiredWork` | The C receipt is of an earlier target and deleted. The row asks for a new run through the C snapshot reader. |
| C-ADT-HISTORICMERKLETREE-INSERTHASH | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and adds the full tree and the refused fifth append. |
| C-ADT-HISTORICMERKLETREE-INSERTHASHINDEX | `requiredWork` | More is asked for: the refusal of an index past the end must start from the state of an accepted call and give its exact reason. |
| C-ADT-KERNEL-BALANCE | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and says what is checked offline. |
| C-ADT-KERNEL-BALANCEGREATERTHAN | `domain` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-BALANCEGREATERTHAN | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-BALANCELESSTHAN | `domain` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-BALANCELESSTHAN | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ADT-KERNEL-CHECKPOINT | `requiredWork` | The text names the record of the partial call. Both receipts are of Ledger 9, so it also asks for the full and the partial call on Ledger 10. |
| C-ADT-KERNEL-CLAIMUNSHIELDEDCOINSPEND | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. More is asked for: a record of the tag collision of a contract and a user recipient, with the finalized balances of both. |
| C-ADT-KERNEL-CLAIMZSWAPCOINRECEIVE | `boundary` | The criterion states the rule: a call that makes the same kind of claim twice for one shielded coin is refused. |
| C-ADT-KERNEL-CLAIMZSWAPCOINRECEIVE | `requiredWork` | The receipt that this row had to replace is no longer in the repository; every other case is kept. |
| C-ADT-KERNEL-CLAIMZSWAPCOINSPEND | `boundary` | The criterion states the rule: a call that makes the same kind of claim twice for one shielded coin is refused. "Absent" is written out as its two cases: a claim that is left out, and a claimed spend without a matching output. |
| C-ADT-KERNEL-CLAIMZSWAPCOINSPEND | `requiredWork` | No case is dropped. |
| C-ADT-KERNEL-CLAIMZSWAPNULLIFIER | `boundary` | The criterion states the rule: a call that makes the same kind of claim twice for one shielded coin is refused. |
| C-ADT-KERNEL-CLAIMZSWAPNULLIFIER | `requiredWork` | No case is dropped. |
| C-ADT-KERNEL-MINTSHIELDED | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and says what is checked offline. |
| C-ADT-LIST-ISEMPTY | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it. |
| C-ADT-LIST-POPFRONT | `boundary` | In Compact 0.38.0 a pop of an empty List changes nothing. It no longer writes Null. |
| C-ADT-LIST-POPFRONT | `requiredWork` | More is asked for: the state after an empty pop, and the order of the pops, are compared with a named Compact program. |
| C-ADT-LIST-PUSHFRONTCOIN | `behavior` | There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-LIST-PUSHFRONTCOIN | `domain` | The limit of 13 parent Maps is unchanged; only the booking and the recipient are gone. |
| C-ADT-LIST-PUSHFRONTCOIN | `success` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-ADT-LIST-PUSHFRONTCOIN | `boundary` | There is no booking step, because the offer is built from the claims of the call. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. This is weaker in one point: `knownCoin` stores a coin without a claim, and nothing checks that the contract owns it. The old rule refused a coin without a booking. |
| C-ADT-LIST-PUSHFRONTCOIN | `requiredWork` | Only the booking is dropped. There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-LIST-RESETTODEFAULT | `domain` | In Compact 0.38.0 an empty pop no longer writes Null, so a Null can only stand there for another reason. |
| C-ADT-MAP-INSERTCOIN | `behavior` | An insert under a used key is refused, so it is no upsert. |
| C-ADT-MAP-INSERTCOIN | `domain` | The new coin design takes less here than the old one: no OpaqueString or OpaqueBytes key, and 13 parent Maps instead of 14, because a coin is now stored by the ordinary insert, which counts the key of the entry too. The row stays open for both. |
| C-ADT-MAP-INSERTCOIN | `success` | An overwrite would lose a stored coin, so the circuit refuses it; a call can remove the coin and then insert another under that key. |
| C-ADT-MAP-INSERTCOIN | `boundary` | There is no booking step, because the offer is built from the claims of the call. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. An insert under a used key is refused, so that no stored coin is lost. This is weaker in one point: `knownCoin` stores a coin without a claim, and nothing checks that the contract owns it. The old rule refused a coin without a booking. |
| C-ADT-MAP-INSERTCOIN | `requiredWork` | The Bytes32 overwrite is replaced by the refusal of a used key; the opaque keys and the fourteenth parent Map are still asked for. |
| C-ADT-MAP-ISEMPTY | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it. |
| C-ADT-MAP-SIZE | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and adds the overwrite of an existing key. |
| C-ADT-MERKLETREE-INSERTHASH | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it. |
| C-ADT-MERKLETREE-INSERTHASHINDEX | `requiredWork` | More is asked for: the refusal of an index past the end must start from the state of an accepted call and give its exact reason. |
| C-ADT-MERKLETREE-INSERTINDEX | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and adds the write over an occupied position. |
| C-ADT-SET-INSERTCOIN | `behavior` | There is no booking step, because the offer is built from the claims of the call. |
| C-ADT-SET-INSERTCOIN | `domain` | The new coin design takes less here than the old one: 13 parent Maps instead of 14, because a coin is now stored by the ordinary insert into a record Set. The row stays open for it. A received coin always belongs to the contract, so there is no recipient that could be wrong. |
| C-ADT-SET-INSERTCOIN | `success` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-ADT-SET-INSERTCOIN | `boundary` | There is no booking step, because the offer is built from the claims of the call. A received coin always belongs to the contract, so the statement has no recipient that could be wrong. This is weaker in one point: `knownCoin` stores a coin without a claim, and nothing checks that the contract owns it. The old rule refused a coin without a booking. |
| C-ADT-SET-INSERTCOIN | `requiredWork` | The recipient checks are dropped, because a received coin always belongs to the contract; the fourteenth parent Map is still asked for. |
| C-ARTIFACT-HOST | `domain` | K9 is the size of the Ledger 10 bundle and replaces the Ledger 9 value K7. |
| C-ARTIFACT-HOST | `requiredWork` | The corpus and input checks remain mandatory. The paused hosts still require same-bundle comparisons on Ledger 10. |
| C-ARTIFACT-LEDGER | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-ARTIFACT-MANIFEST | `requiredWork` | ZKIR 4 circuits are asked for in addition, because the committed ones are of ZKIR 3.2. |
| C-ARTIFACT-ZKIR | `domain` | The target is now Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. |
| C-ARTIFACT-ZKIR | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-CONTRACT-INTERFACE | `requiredWork` | The row now asks for two finalized Ledger 10 calls in place of the record of the older source. It also names an open gap: Noctium does not carry or check the purity marking of a circuit, and no named check shows that. The `boundary` of the row still asks to reject on purity. |
| C-DIAGNOSTIC | `requiredWork` | The text no longer calls the record retained. The checks it asks for are unchanged. |
| C-EVENT-EMIT | `requiredWork` | More is asked for: the indexer must deliver the five logs on Ledger 10. The offline comparison is no evidence of delivery. |
| C-LANG-MODULE | `requiredWork` | The demand is wider: cycles and ambiguous names must be refused too. The text names the check that does it. |
| C-LANG-PURITY | `requiredWork` | The parameters are those that the Ledger 10 test reads: K9 in place of K6. |
| C-LANG-STRUCT | `success` | Compact 0.38.0 evaluates the spread first and then the fields in the order they are written. The old text described Compact 0.36.1. |
| C-PRIVATE-STATE | `requiredWork` | The row now asks for a Ledger 10 record in place of the call at height 55361 and its compiler. "If inputs differ" went, because they do differ. |
| C-SDK-INTEGRATION | `domain` | The witness circuit needs K9 on the new target. |
| C-SDK-INTEGRATION | `success` | The recorded state size and digest replace the 1482 bytes of Ledger 9. |
| C-SDK-INTEGRATION | `requiredWork` | The fresh browser refusal leaves the row open. Rust and Chrome recovery still require current inputs and a separate indexed call at the exact receipt block. |
| C-STATE-CONSTRUCTOR | `domain` | The limit is now 3375 state fields in place of 16 state slots, because Noctium nests the root of the state. The text says that this row covers no constructor proof, where it said that there was none on Ledger 9. That is a limit of the row. |
| C-STATE-CONSTRUCTOR | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STATE-NESTED | `requiredWork` | The row now asks for a Ledger 10 record in place of block 7. A note on nesting in other collections is added. |
| C-STATE-SEALED | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-BLOCKTIMEGT | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-BLOCKTIMEGTE | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. More is asked for: the test and the record must compare the result. |
| C-STDLIB-BLOCKTIMELT | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-BLOCKTIMELTE | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. More is asked for: the test and the record must compare the result. |
| C-STDLIB-CREATEZSWAPINPUT | `behavior` | The text says input or transient now; no case is dropped. |
| C-STDLIB-CREATEZSWAPINPUT | `domain` | The UInt64 limits belonged to the booking. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-CREATEZSWAPINPUT | `success` | The five-unit and seven-unit amounts belonged to the old test; both kinds of coin stay. |
| C-STDLIB-CREATEZSWAPINPUT | `boundary` | A changed index cannot occur. A coin has no index in the contract state, because the offer builder finds it by its commitment. The text adds that a coin of the same block waits for the next block and that a coin does not cross the checkpoint. |
| C-STDLIB-CREATEZSWAPINPUT | `requiredWork` | The staging of descriptors is dropped. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-CURVE25519BASE | `requiredWork` | A Ledger 10 receipt is asked for in addition. |
| C-STDLIB-CURVE25519POINT | `requiredWork` | More is asked for: the receipt must name the Ledger 10 target. |
| C-STDLIB-CURVE25519POINTX | `requiredWork` | The size is the one that the Ledger 10 command uses: K10 in place of K11. |
| C-STDLIB-CURVE25519POINTY | `requiredWork` | The size is the one that the Ledger 10 command uses: K10 in place of K11. |
| C-STDLIB-CURVE25519SCALAR | `requiredWork` | A Ledger 10 receipt and ZKIR 4 circuits are asked for in addition. |
| C-STDLIB-DESERIALIZE | `success` | The present codec puts two zero version bytes before the value and refuses any other version. |
| C-STDLIB-DESERIALIZE | `requiredWork` | Two named tests show the enum and foreign-field results. They replace two receipts of an earlier target. |
| C-STDLIB-ECADD | `requiredWork` | The recheck that is asked for is unchanged. The missing input is gone, because a named run makes the 72 Compact results from source. |
| C-STDLIB-ECMUL | `requiredWork` | The recheck that is asked for is unchanged. The missing input is gone, because a named run makes the 72 Compact results from source. |
| C-STDLIB-ECMULGENERATOR | `requiredWork` | The recheck that is asked for is unchanged. The missing input is gone, because a named run makes the 72 Compact results from source. |
| C-STDLIB-INV | `requiredWork` | The size is the one that the Ledger 10 test requires: K12 in place of K14. |
| C-STDLIB-JUBJUBSCALAR | `requiredWork` | The demand is kept. The present receipt is of Ledger 9, so the text also asks for a new one on Ledger 10. |
| C-STDLIB-MERGECOIN | `behavior` | Only the name of the operation and of the record changed. |
| C-STDLIB-MERGECOIN | `domain` | The UInt64 limit belonged to the booking; the largest sum is now 2^128 - 1. |
| C-STDLIB-MERGECOIN | `success` | Only the wording changed. |
| C-STDLIB-MERGECOIN | `boundary` | A missing booking cannot occur. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-MERGECOIN | `requiredWork` | No case is dropped. |
| C-STDLIB-MERGECOINIMMEDIATE | `behavior` | Only the name of the operation and of the record changed. |
| C-STDLIB-MERGECOINIMMEDIATE | `domain` | The zero index and the UInt64 limit are gone. A coin has no index in the contract state, because the offer builder finds it by its commitment. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-MERGECOINIMMEDIATE | `success` | The staged commitment is now the received coin that becomes a transient; the claims of the merged output are kept. |
| C-STDLIB-MERGECOINIMMEDIATE | `boundary` | The refusal of 2^64 belonged to the booking; a sum above 2^128 - 1 is refused. |
| C-STDLIB-MERGECOINIMMEDIATE | `requiredWork` | The zero index is dropped. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-MERKLETREEPATHROOTNOLEAFHASH | `requiredWork` | More is asked for: a valid but changed direction must be refused. The present check uses a value that a range check refuses first. |
| C-STDLIB-MINTSHIELDEDTOKEN | `requiredWork` | The digests of the old comparison sources are gone; all nine cases and the wallet mint stay. |
| C-STDLIB-MINTUNSHIELDEDTOKEN | `requiredWork` | The demand is kept. The present receipt is of a Ledger 9 call, so the text also asks for the call on Ledger 10. |
| C-STDLIB-MISC | `requiredWork` | The text names the Ledger 10 value or record in place of the Ledger 9 one. Nothing less is asked for. |
| C-STDLIB-NEG | `requiredWork` | The size is the one that the Ledger 10 test requires: K12 in place of K14. |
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
| C-STDLIB-SENDIMMEDIATESHIELDED | `behavior` | The zero index is dropped. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `domain` | Only the wording changed. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `success` | The contract must store a payment to itself or give it up, so that no coin is lost. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `boundary` | An incorrect receive booking cannot occur. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-SENDIMMEDIATESHIELDED | `requiredWork` | No case is dropped. |
| C-STDLIB-SENDSHIELDED | `behavior` | The exact index is dropped. A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-SENDSHIELDED | `domain` | A coin has no index in the contract state, because the offer builder finds it by its commitment. |
| C-STDLIB-SENDSHIELDED | `success` | The contract must store a payment to itself or give it up, so that no coin is lost. |
| C-STDLIB-SENDSHIELDED | `boundary` | An incorrect receive booking cannot occur. There is no booking step, because the offer is built from the claims of the call. |
| C-STDLIB-SENDSHIELDED | `requiredWork` | No case is dropped. |
| C-STDLIB-SENDUNSHIELDED | `requiredWork` | The demand is unchanged. The text names the Ledger 10 record that must show it and says that active zero is checked offline. |
| C-STDLIB-SERIALIZE | `success` | The present codec writes two zero version bytes before the value. |
| C-STDLIB-SERIALIZE | `requiredWork` | Compact now supports the scalar. Both implementations must agree on all 34 bytes, with independent native verification and rejection of a changed output. |
| C-STDLIB-SHIELDEDCOININFO | `requiredWork` | The second native relation belonged to the record with an index, which is gone. |
| C-STDLIB-TOKENTYPE | `requiredWork` | More is asked for: the only check of an altered argument must run on ZKIR 4, and the refusals must give their exact reason. |
| C-STDLIB-ZSWAPCOINPUBLICKEY | `requiredWork` | A new run compared with current Compact output replaces an old receipt, so it asks for no less. |

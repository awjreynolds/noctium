# Conditional ledger actions

[Language reference and check labels](../language.md#whole-call-check)

Use `when` with the actions listed below and a Boolean expression. A false guard skips the action. A skipped read binds a default. Use the same guard before relying on its result. The whole-call check refuses an action whose guard is the literal true or false, also when the literal comes through `let` or `disclose`. It accepts a guard that the circuit computes, such as `eq(1, 1)`.

For a nested allowance map, create the inner map only for a new owner. Use `when fresh insertDefault limits[owner]` where `fresh` means the owner key is absent. The special initializer `insert limits[owner] := emptyMap` has no direct `when` form.

For two scalar keys, put the write inside a block, as in `if enabled then { insert limits[owner][spender] := amount } else { }`. The direct `when` forms below with two brackets use a record key in the second bracket.

## Reads and tests

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`when enabled assert eq(owner, group), "owner does not match group"`](../../tests/SourceFormCoverage.lean#L151) | If enabled, require a Boolean. False stops the call. | Rule | <!-- nleffect nleffectWhen_Assert_,_ -->
| [`when enabled read total as value`](../../tests/SourceFormCoverage.lean#L86) | If enabled, read a cell, counter or path. Absent map entries fail. | Rule | <!-- nleffect nleffectWhen_Read_As_ -->
| [`when enabled readSelf as value`](../../tests/SourceFormCoverage.lean#L98) | If enabled, bind the current contract address. The name must be fresh. | Context | <!-- nleffect nleffectWhen_ReadSelfAs_ -->
| [`when enabled member scores[owner] as value`](../../tests/SourceFormCoverage.lean#L104) | If enabled, test membership. A stored zero counts. Key types must match. | Rule | <!-- nleffect nleffectWhen_Member_As_ -->
| [`when enabled member rootKeys[fields(eq(owner, owner), 1)] as value`](../../tests/SourceFormCoverage.lean#L107) | If enabled, test a record key or set member. Its fields must match. | Rule | <!-- nleffect nleffectWhen_Member_[_]As_ -->
| [`when enabled member groupKeys[owner][fields(eq(owner, owner), 1)] as value`](../../tests/SourceFormCoverage.lean#L110) | If enabled, test a nested record key. Both path components must fit. | Rule | <!-- nleffect nleffectWhen_Member_[_][_]As_ -->
| [`when enabled read rootScores[fields(eq(owner, owner), 1)] as value`](../../tests/SourceFormCoverage.lean#L89) | If enabled, read by record key. Missing entries fail. | Rule | <!-- nleffect nleffectWhen_Read_[_]As_ -->
| [`when enabled read groupScores[owner][fields(eq(owner, owner), 1)] as value`](../../tests/SourceFormCoverage.lean#L92) | If enabled, read by outer and record keys. Missing entries fail. | Rule | <!-- nleffect nleffectWhen_Read_[_][_]As_ -->
| [`when enabled counterLessThan visits against later as value`](../../tests/SourceFormCoverage.lean#L128) | If enabled, compare a counter with an exclusive limit. Requires a counter path. | Rule | <!-- nleffect nleffectWhen_CounterLessThan_Against_As_ -->
| [`when enabled size scores as value`](../../tests/SourceFormCoverage.lean#L131) | Read size, isEmpty, length or head under a guard. Wrong containers fail. [isFull](effects.md#reads-and-tests) requires a Merkle tree and has no rule. | Rule | <!-- nleffect nleffectWhen___As_ -->

## Changes

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`when enabled write total := item`](../../tests/SourceFormCoverage.lean#L155) | If enabled, replace a cell. The declared type must fit. | Rule | <!-- nleffect nleffectWhen_Write_:=_ -->
| [`when enabled insert scores[item] := owner`](../../tests/SourceFormCoverage.lean#L158) | If enabled, set a map entry. The key and value must fit. | Rule | <!-- nleffect nleffectWhen_Insert_[_]:=__1 -->
| [`when enabled insert groupScores[owner][fields(flag, amount)] := item`](../../tests/SourceFormCoverage.lean#L167) | If enabled, write a scalar below a record key. Both keys must fit. | Rule | <!-- nleffect nleffectWhen_Insert_[_][_]:=_ -->
| [`when enabled insert groupNotes[owner][fields(flag, amount)] := fields(flag, amount)`](../../tests/SourceFormCoverage.lean#L170) | If enabled, write a record below a record key. Both records must match. | Rule | <!-- nleffect nleffectWhen_Insert_[_][_]:=__1 -->
| [`when enabled insert rootScores[fields(flag, amount)] := owner`](../../tests/SourceFormCoverage.lean#L161) | If enabled, write a scalar by record key. Key fields must match. | Rule | <!-- nleffect nleffectWhen_Insert_[_]:=__2 -->
| [`when enabled increment visits by narrow`](../../tests/SourceFormCoverage.lean#L215) | If enabled, add to a counter. The adjustment must fit. | Rule | <!-- nleffect nleffectWhen_Increment_By_ -->
| [`when enabled decrement visits by narrow`](../../tests/SourceFormCoverage.lean#L218) | If enabled, subtract from a counter. Underflow fails. | Rule | <!-- nleffect nleffectWhen_Decrement_By_ -->
| [`when enabled raise visits to later`](../../tests/SourceFormCoverage.lean#L221) | If enabled, use raise for a lower bound or lower for an upper bound. Requires a counter. | Rule | <!-- nleffect nleffectWhen___To_ -->
| [`when enabled reset scores`](../../tests/SourceFormCoverage.lean#L227) | Reset only if enabled. Sealed paths reject changes. | Rule | <!-- nleffect nleffectWhen_Reset_ -->
| [`when enabled insertDefault groupScores[item]`](../../tests/SourceFormCoverage.lean#L191) | If enabled, insert the default map value. Requires an entry path. | After | <!-- nleffect nleffectWhen_InsertDefault_ -->
| [`when enabled insertDefault rootScores[fields(flag, amount)]`](../../tests/SourceFormCoverage.lean#L194) | If enabled, insert a default by record key. Its fields must match. | After | <!-- nleffect nleffectWhen_InsertDefault_[_] -->
| [`when enabled insertDefault groupScores[owner][fields(flag, amount)]`](../../tests/SourceFormCoverage.lean#L197) | If enabled, insert a nested default. The record key must match. | After | <!-- nleffect nleffectWhen_InsertDefault_[_][_] -->
| [`when enabled pushFront queue := item`](../../tests/SourceFormCoverage.lean#L254) | If enabled, prepend one item. The list length must stay below 2^64. | Rule | <!-- nleffect nleffectWhen_PushFront_:=_ -->
| [`when enabled popFront queue`](../../tests/SourceFormCoverage.lean#L260) | If enabled, drop the head if present. Requires a list. | Rule | <!-- nleffect nleffectWhen_PopFront_ -->
| [`when enabled remove scores[owner]`](../../tests/SourceFormCoverage.lean#L203) | If enabled, delete a key or member. A bare cell fails. | Rule | <!-- nleffect nleffectWhen_Remove_ -->
| [`when enabled insert tags[item]`](../../tests/SourceFormCoverage.lean#L182) | If enabled, add a set member. Its type must match. | Rule | <!-- nleffect nleffectWhen_Insert_ -->
| [`when enabled insert rootKeys[fields(flag, amount)]`](../../tests/SourceFormCoverage.lean#L185) | If enabled, add a record member. The field order must match. | Rule | <!-- nleffect nleffectWhen_Insert_[_] -->
| [`when enabled insert groupKeys[owner][fields(flag, amount)]`](../../tests/SourceFormCoverage.lean#L188) | If enabled, add a nested record member. The outer key must fit. | Rule | <!-- nleffect nleffectWhen_Insert_[_][_] -->

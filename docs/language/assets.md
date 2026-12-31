# Tokens, coins and events

[Language reference and check labels](../language.md#whole-call-check)

Token colours and nonces occupy 32 bytes. Mint amounts use UInt 64. Balance operations use UInt 128. A shielded coin binding tracks ownership. Spending part of a coin leaves change. Use the change only where the call has checked that it is present. Spend it before the next checkpoint, or store it before the checkpoint and spend it in a later call.

## Identifiers

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`nativeToken()`](../../tests/ContractRefAddress.lean#L126) | Return the native token identifier. No arguments. Expands to the zero Bytes32 literal. | After | <!-- nlexpr nlexprNativeToken() -->
| [`tokenType(domain, own)`](../../tests/ShieldedMintRecipient.lean#L19) | Derive a token identifier from domain and contract. Both need 32 bytes. Expands to a vector hash. | After | <!-- nlexpr nlexprTokenType(_,_) -->
| [`publicAddressContract(copyValue(me))`](../../tests/AddressTypeForms.lean#L31) | Tag a contract recipient. A user address fails. | No | <!-- nlexpr nlexprPublicAddressContract(_) -->
| [`publicAddressUser(let y := userId in y)`](../../tests/AddressTypeForms.lean#L32) | Tag a user recipient. A contract address fails. | No | <!-- nlexpr nlexprPublicAddressUser(_) -->
| [`shieldedOutputNonce(nonce)`](../../tests/LanguageExamples.lean#L15) | Derive the output nonce. Requires 32 bytes. | No | <!-- nlexpr nlexprShieldedOutputNonce(_) -->
| [`shieldedBurnKey()`](../../tests/LanguageExamples.lean#L76) | Return the shielded burn recipient. No arguments. | No | <!-- nlexpr nlexprShieldedBurnKey() -->
| [`shieldedIndexedNonce(index, nonce)`](../../tests/IndexedShieldedNonce.lean#L10) | Derive a nonce by index. Use UInt 128 and Bytes32. | No | <!-- nlexpr nlexprShieldedIndexedNonce(_,_) -->

## Claims and balances

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`claimContractCall(target, entryHash, disclose(17))`](../../tests/NativeCallClaims.lean#L35) | Claim an address, entry hash and commitment. Raw claims exclude typed calls. | No | <!-- nlupdate nlupdateClaimContractCall(_,_,_) -->
| [`claimContractCall(target, callCommitment(QueryTarget, "ping", binding, [], []))`](../../tests/Frontend.lean#L191) | Claim a committed call. The commitment must name an entry. | No | <!-- nlupdate nlupdateClaimContractCall(_,_) -->
| [`claimShielded(spend, disclose(digest))`](../../tests/RawShieldedClaims.lean#L78) | Claim a nullifier, receive or spend digest. Other kinds fail. | No | <!-- nlupdate nlupdateClaimShielded(_,_) -->
| [`mintShielded(account, mintAmount)`](../../tests/SourceFormCoverage.lean#L83) | Mint shielded units. Use a Bytes32 domain and UInt 64 amount. | No | <!-- nlupdate nlupdateMintShielded(_,_) -->
| [`mintUnshielded(domain, 17)`](../../tests/NativeTaggedSettlement.lean#L32) | Mint public units. Use a Bytes32 domain and UInt 64 amount. | No | <!-- nlupdate nlupdateMintUnshielded(_,_) -->
| [`receiveUnshielded(color, 7)`](../../tests/BalanceReceiveSameCall.lean#L15) | Record a public input amount. Colour must be Bytes32. | No | <!-- nlupdate nlupdateReceiveUnshielded(_,_) -->
| [`incUnshieldedInputs(color, extra, disclose(isUnshielded))`](../../tests/NativeTaggedSettlement.lean#L26) | Increase token inputs. The public flag must be Boolean. | No | <!-- nlupdate nlupdateIncUnshieldedInputs(_,_,_) -->
| [`incUnshieldedOutputs(color, extra, disclose(isUnshielded))`](../../tests/NativeTaggedSettlement.lean#L27) | Increase token outputs. The public flag must be Boolean. | No | <!-- nlupdate nlupdateIncUnshieldedOutputs(_,_,_) -->
| [`claimUnshieldedCoinSpendTo(color, 5, true, publicAddressContract(copyValue(me)))`](../../tests/AddressTypeForms.lean#L31) | Claim a payment to a tagged address. Bare addresses fail. | No | <!-- nlupdate nlupdateClaimUnshieldedCoinSpendTo(_,_,_,_) -->
| [`claimUnshieldedCoinSpend(color, 5, true, true, desk)`](../../tests/ContractRefAddress.lean#L36) | Claim a payment with explicit flags. Recipient and tag must agree. | No | <!-- nlupdate nlupdateClaimUnshieldedCoinSpend(_,_,_,_,_) -->
| [`requireContractCaller(parent)`](../../tests/ContractCaller.lean#L23) | Require a particular contract caller. Other callers fail. | No | <!-- nlupdate nlupdateRequireContractCaller(_) -->
| [`tokenBalance(color, true) as starting`](../../tests/BalanceReceiveSameCall.lean#L14) | Read a token balance. The token identifier must fit. | No | <!-- nleffect nleffectTokenBalance(_,_)As_ -->
| [`tokenBalanceLt(color, true, limit) as below`](../../tests/LanguageExamples.lean#L26) | Test whether a token balance is below a limit. Amount must fit. | No | <!-- nleffect nleffectTokenBalanceLt(_,_,_)As_ -->
| [`tokenBalanceGt(color, true, limit) as above`](../../tests/LanguageExamples.lean#L27) | Test whether a token balance exceeds a limit. Amount must fit. | No | <!-- nleffect nleffectTokenBalanceGt(_,_,_)As_ -->
| [`mintUnshieldedTo(domain, amount, true, recipient) as mintedColor`](../../tests/NativeTokenBalanceTransition.lean#L29) | Mint to a recipient and bind the result. Recipient type and flag must agree. | No | <!-- nleffect nleffectMintUnshieldedTo(_,_,_,_)As_ -->
| [`when enabled mintUnshieldedTo(account, mintAmount, isContract, account) as value`](../../tests/SourceFormCoverage.lean#L263) | If enabled, mint to a recipient and bind the result. Recipient type and flag must agree. | No | <!-- nleffect nleffectWhen_MintUnshieldedTo(_,_,_,_)As_ -->
| [`when enabled tokenBalance(account, flag) as value`](../../tests/SourceFormCoverage.lean#L119) | If enabled, read a token balance. The token identifier must fit. | No | <!-- nleffect nleffectWhen_TokenBalance(_,_)As_ -->
| [`when enabled tokenBalanceLt(account, flag, more) as value`](../../tests/SourceFormCoverage.lean#L122) | If enabled, test whether a token balance is below a limit. Amount must fit. | No | <!-- nleffect nleffectWhen_TokenBalanceLt(_,_,_)As_ -->
| [`when enabled tokenBalanceGt(account, flag, less) as value`](../../tests/SourceFormCoverage.lean#L125) | If enabled, test whether a token balance exceeds a limit. Amount must fit. | No | <!-- nleffect nleffectWhen_TokenBalanceGt(_,_,_)As_ -->

## Checkpoints and events

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`checkpoint`](../../tests/NativeCheckpointPartial.lean#L14) | Separate call phases. Outstanding coins need a recorded disposition. | No | <!-- nlupdate nlupdateCheckpoint -->
| [`nullifier := current`](../../contracts/EffectCallCases.lean#L42) | Name an event value. Field names must be distinct. | After | <!-- nleventfield nleventfield_:=_ -->
| [`emitEvent(Paused)`](../../tests/GuardedPauseEvents.lean#L11) | Emit an empty event. The event name must be valid. | Rule | <!-- nlupdate nlupdateEmitEvent(_) -->
| [`emitEvent(ShieldedSpend, nullifier := current)`](../../contracts/EffectCallCases.lean#L42) | Emit named fields. Missing or mistyped fields fail. The check covers only ShieldedSpend here. `Log` rejects a serialized argument over 524,288 bytes. If the argument fits and gas suffices, `Log` charges gas but the ledger writes no event for a serialized payload over 1,024 bytes. See the [two size limits](../development/standard-events.md#size-limits-of-the-ledger). | Rule | <!-- nlupdate nlupdateEmitEvent(_,_) -->
| [`checkpoint`](../../tests/NativeCheckpointPartial.lean#L14) | Apply a ledger update. Its arguments must type-check. | After | <!-- nleffect nleffect_ -->
| [`when enabled mintShielded(account, mintAmount)`](../../tests/SourceFormCoverage.lean#L83) | Apply an update only under a Boolean guard. The update must type-check. | After | <!-- nleffect nleffectWhen__ -->

## Event fields

Supply each named field once. A false flag still needs its corresponding field. For example, `emitEvent(Misc)` fails without `name` and `payload`. See [all eleven events](../../examples/StandardEvents.lean#L48).

| Event | Required fields | Check |
| --- | --- | --- |
| ShieldedSpend | nullifier Bytes 32 | Rule |
| ShieldedReceive | commitment Bytes 32, hasCiphertext Bool, ciphertext Bytes 512, hasContractAddress Bool, contractAddress Bytes 32 | No |
| ShieldedMint | commitment Bytes 32, domainSep Bytes 32, hasAmount Bool, amount UInt 128 | No |
| ShieldedBurn | nullifier Bytes 32, hasAmount Bool, amount UInt 128 | No |
| UnshieldedSpend | isUser Bool, userKey Bytes 32, contractAddress Bytes 32, domainSep Bytes 32, tokenType Bytes 32, amount UInt 128 | No |
| UnshieldedReceive | isUser Bool, userKey Bytes 32, contractAddress Bytes 32, domainSep Bytes 32, tokenType Bytes 32, amount UInt 128 | No |
| UnshieldedMint | domainSep Bytes 32, tokenType Bytes 32, amount UInt 128 | No |
| UnshieldedBurn | isUser Bool, userKey Bytes 32, contractAddress Bytes 32, tokenType Bytes 32, amount UInt 128 | No |
| Paused | None | Rule |
| Unpaused | None | Rule |
| Misc | name Bytes 32, payload Bytes 256 | No |

## Shielded coins

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`desk`](../../tests/ContractRefAddress.lean#L102) | Supply a recipient directly. Its address type must fit. | No | <!-- nlcoinrecipient nlcoinrecipient_ -->
| [`contractOrUser(true, desk)`](../../tests/ContractRefAddress.lean#L115) | Select a contract or user recipient. The tag must be Boolean. | No | <!-- nlcoinrecipient nlcoinrecipientContractOrUser(_,_) -->
| [`receiveCoin(disclose(offered), anyColor) as coin`](../../tests/Coins.lean#L90) | Unrestricted. Accept any colour without a filter. A binding named anyColor conflicts. | No | <!-- nleffect nleffectReceiveCoin(_,_)As_ -->
| [`receiveCoin(disclose(offered), nativeToken()) as coin`](../../tests/Coins.lean#L83) | Restricted. Require the native colour here. Use a constant, state colour or contract token. A caller-chosen expected colour fails. | No | <!-- nleffect nleffectReceiveCoin(_,_)As_@restricted -->
| [`sendCoin(coin, desk, coin_value) as (sent, change)`](../../tests/ContractRefAddress.lean#L102) | Spend a coin and bind payment and change. Reusing a spent coin fails. | No | <!-- nleffect nleffectSendCoin(_,_,_)As(_,_) -->
| [`mergeCoins(a, b) as merged`](../../tests/Coins.lean#L132) | Combine two coins. Colours must agree. | No | <!-- nleffect nleffectMergeCoins(_,_)As_ -->
| [`mintCoin(disclose(domain), disclose(amount), disclose(nonce)) as coin`](../../tests/Coins.lean#L258) | Mint a coin with a domain, amount and nonce. The amount must fit. | No | <!-- nleffect nleffectMintCoin(_,_,_)As_ -->
| [`mintCoinTo(disclose(domain), disclose(amount), disclose(nonce), contractOrUser(false, disclose(recipient))) as paid`](../../tests/RawClaimCoins.lean#L15) | Mint to an explicit recipient. The address must match its tag. | No | <!-- nleffect nleffectMintCoinTo(_,_,_,_)As_ -->
| [`knownCoin(fields(disclose(b_nonce), disclose(b_color), disclose(b_value))) as next`](../../tests/CoinClaims.lean#L388) | Bind known coin fields. Their order and types must match. | No | <!-- nleffect nleffectKnownCoin(_)As_ -->
| [`discard change`](../../tests/ContractRefAddress.lean#L103) | Use discard to drop a coin binding. Unknown coins fail. | No | <!-- nleffect nleffect__ -->

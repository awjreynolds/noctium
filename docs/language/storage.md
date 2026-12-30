# State and paths

[Language reference and check labels](../language.md#whole-call-check)

A tree declaration nests ledger containers. Each arrow adds a level. Use a bracket for each key. Write fields in declaration order, including the leaves of nested records. A sealed slot accepts initial values only during deployment.

## Slots

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`cell total : Native`](../../tests/SourceFormCoverage.lean#L28) | Store one public value. Its name must be unique. | After | <!-- nlstate nlstateCell_:_ -->
| [`sealed cell total : Native`](../../tests/SourceFormCoverage.lean#L491) | Fix a cell at deployment. Entry writes fail. | After | <!-- nlstate nlstateSealedCell_:_ -->
| [`sealed map scores : Native => Native`](../../tests/SourceFormCoverage.lean#L496) | Fix a map at deployment. Entry updates fail. | After | <!-- nlstate nlstateSealedMap_:_=>_ -->
| [`sealed set tags : Native`](../../tests/SourceFormCoverage.lean#L498) | Fix a set at deployment. Entry updates fail. | After | <!-- nlstate nlstateSealedSet_:_ -->
| [`map scores : Native => Native`](../../tests/SourceFormCoverage.lean#L29) | Store a value per key. Reads of absent keys fail. | After | <!-- nlstate nlstateMap_:_=>_ -->
| [`counter total`](../../tests/LanguageExamples.lean#L63) | Store an unsigned counter. Invalid adjustments fail. | After | <!-- nlstate nlstateCounter_ -->
| [`sealed counter visits`](../../tests/SourceFormCoverage.lean#L503) | Fix a counter at deployment. Entry adjustments fail. | After | <!-- nlstate nlstateSealedCounter_ -->
| [`sealed list queue : Native`](../../tests/SourceFormCoverage.lean#L504) | Use sealed list for a fixed list. Other collection names fail. | After | <!-- nlstate nlstateSealed__:_ -->
| [`map receipts : Vector(2, Native) => struct Receipt { amount : Native active : Bool }`](../../tests/VectorMapRecordValues.lean#L16) | Map a key to a record. Supply all leaves on writes. | After | <!-- nlstate nlstateMap_:_=>Struct_{_} -->
| [`cell latest : struct Receipt { owner : Bytes32 kept : Bool }`](../../contracts/EffectCallReads.lean#L15) | Store a record. Writes must match its field order. | After | <!-- nlstate nlstateCell_:Struct_{_} -->
| [`sealed cell note : struct Note { active : Bool size : UInt 16 }`](../../tests/SourceFormCoverage.lean#L492) | Fix a record at deployment. Entry writes fail. | After | <!-- nlstate nlstateSealedCell_:Struct_{_} -->
| [`set rootKeys : struct RootKey { active : Bool size : UInt 16 }`](../../tests/SourceFormCoverage.lean#L38) | Store distinct records. Member fields must match. | After | <!-- nlstate nlstateSet_:Struct_{_} -->
| [`sealed set rootKeys : struct RootKey { active : Bool size : UInt 16 }`](../../tests/SourceFormCoverage.lean#L499) | Fix a record set at deployment. Entry updates fail. | After | <!-- nlstate nlstateSealedSet_:Struct_{_} -->
| [`list history : struct Change { enabled : Bool size : UInt 16 }`](../../tests/LanguageExamples.lean#L51) | Declare a list of records. Use the word list. | After | <!-- nlstate nlstate__:Struct_{_} -->
| [`list queue : Native`](../../tests/SourceFormCoverage.lean#L33) | Declare a list of values. Use the word list. | After | <!-- nlstate nlstate__:_ -->
| [`numberedSet rounds : Native`](../../tests/SourceFormCoverage.lean#L31) | Assign numbers to set members. Use keepingNumber only here. | No | <!-- nlstate nlstateNumberedSet_:_ -->
| [`set tags : Native`](../../tests/SourceFormCoverage.lean#L30) | Store distinct members of the declared type. In tests, `Token.tags s key` returns a Bool for contract Token and snapshot s. | After | <!-- nlstate nlstateSet_:_ -->
| [`sealed tree deepScores : Native => Native => Native`](../../tests/SourceFormCoverage.lean#L497) | Fix a nested map at deployment. Entry updates fail. | After | <!-- nlstate nlstateSealedTree_:_=>_=>_ -->

## Paths and values

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`fields(2)`](../../tests/LanguageExamples.lean#L54) | Supply record leaves in declaration order. Missing leaves fail. | After | <!-- nlleaves nlleavesFields(_) -->
| [`item`](../../tests/SourceFormCoverage.lean#L245) | Supply one ledger value. Its type must fit the destination. | After | <!-- nlledgervalue nlledgervalue_ -->
| [`fields(flag, amount)`](../../tests/SourceFormCoverage.lean#L257) | Supply ledger leaves. Their order must match the record. | After | <!-- nlledgervalue nlledgervalue__1 -->
| [`total`](../../tests/LanguageExamples.lean#L66) | Name a state slot. Undeclared slots fail. | After | <!-- nlpath nlpath_ -->
| [`tags[item]`](../../tests/SourceFormCoverage.lean#L182) | Descend through a key. The parent must accept the key. | After | <!-- nlpath nlpath_[_] -->
| [`[fields(active, 1)]`](../../tests/LanguageExamples.lean#L58) | Finish a path with a record key. Its leaves must match. | After | <!-- nlrecordmapkeysteps nlrecordmapkeysteps[_] -->
| [`[item][fields(active, 1)]`](../../tests/LanguageExamples.lean#L58) | Prepend a scalar key. Extra path components fail. | After | <!-- nlrecordmapkeysteps nlrecordmapkeysteps[_]_ -->
| [`values[owner][group][item][fields(active, 1)]`](../../tests/LanguageExamples.lean#L58) | Select a record key below two or more keys. Every key must fit. | After | <!-- nlrecordmapkeypath nlrecordmapkeypath_[_][_]_ -->

## Nested containers

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`tree profiles : Bytes 32 => struct Profile { active : Bool size : UInt 16 }`](../../tests/SourceFormCoverage.lean#L428) | Map one key to a record. Fields must match the declared layout. | After | <!-- nlstate nlstateTree_:_=>Struct_{_} -->
| [`tree values : Native => Native => Native => struct Key { enabled : Bool amount : UInt 16 } => Native`](../../tests/LanguageExamples.lean#L48) | Add a key above a record-key map. Each key must fit. | After | <!-- nlstate nlstateTree_:_=>_ -->
| [`tree groupKeys : Native => Set struct GroupKey { active : Bool size : UInt 16 }`](../../tests/SourceFormCoverage.lean#L53) | Map a key to a set of records. Members must match the layout. | After | <!-- nlstate nlstateTree_:_=>SetStruct_{_} -->
| [`tree scores : struct ScoreKey { enabled : Bool amount : UInt 16 } => Native`](../../tests/LanguageExamples.lean#L49) | Use a record key for a scalar. Key fields must match. | After | <!-- nlstate nlstateTree_:Struct_{_}=>_ -->
| [`tree notes : struct NoteKey { enabled : Bool amount : UInt 16 } => struct Note { size : UInt 16 }`](../../tests/LanguageExamples.lean#L50) | Use a record key for a record. Both layouts must match. | After | <!-- nlstate nlstateTree_:Struct_{_}=>Struct_{_} -->
| [`tree byFlag : Bool => Coin`](../../tests/Coins.lean#L437) | Map a key to a typed value. Unknown types fail. | After | <!-- nlstate nlstateTree_:_=>__1 -->
| [`tree archive : Bytes32 => Native => struct Receipt { owner : Bytes32 kept : Bool }`](../../contracts/EffectCallRecords.lean#L41) | Map two keys to a record. Each key must fit. | After | <!-- nlstate nlstateTree_:_=>_=>Struct_{_} -->
| [`tree four : Bytes32 => Bytes32 => Bytes32 => Bytes32 => Coin`](../../tests/Coins.lean#L383) | Map three or more keys to a record or list. Excess depth fails. | After | <!-- nlstate nlstateTree_:_=>_=>_=>_ -->
| [`tree flags : Native => Native => Set struct Flag { enabled : Bool amount : UInt 16 }`](../../tests/LanguageExamples.lean#L47) | Map two or more keys to a set. Excess depth fails. | After | <!-- nlstate nlstateTree_:_=>_=>_ -->
| [`tree queues : Bytes32 => List struct Memo { active : Bool amount : UInt 16 }`](../../contracts/EffectCallReads.lean#L38) | Map one key to a List of records. Use List before struct. | After | <!-- nlstate nlstateTree_:_=>__Struct_{_} -->
| [`tree memos : Bytes32 => Bytes32 => List struct Memo { x : Native y : Native }`](../../tests/NativeList.lean#L20) | Map two keys to a List of records. Use List before struct. | After | <!-- nlstate nlstateTree_:_=>_=>__Struct_{_} -->
| [`tree counts : Bytes32 => List Count`](../../tests/NominalUInt.lean#L99) | Map one key to a List. Put List and its type on one line. | After | <!-- nlstate nlstateTree_:_=>___ -->
| [`tree nestedAmounts : Bytes32 => Bytes32 => List Amount`](../../tests/NominalUInt.lean#L100) | Map two keys to a List. Put List and its type on one line. | After | <!-- nlstate nlstateTree_:_=>_=>___ -->
| [`tree epochs : Bytes32 => Bytes32 => Counter`](../../tests/NativeCounter.lean#L23) | Store a counter per key pair. Both keys must fit. | After | <!-- nlstate nlstateTree_:_=>_=>Counter -->
| [`tree creditEpochs : Bytes32 => Counter`](../../examples/openzeppelin/ConfidentialToken.lean#L540) | Store a counter per key. The key must fit. | After | <!-- nlstate nlstateTree_:_=>Counter -->
| [`tree groups : Native => Set Bytes32`](../../contracts/NativeSet.lean#L20) | Store a set per key. Member paths need the outer key. | After | <!-- nlstate nlstateTree_:_=>Set_ -->
| [`tree deepAmountSets : Count => Count => Set Amount`](../../tests/NominalUInt.lean#L184) | Store a set per key pair. Member paths need both keys. | After | <!-- nlstate nlstateTree_:_=>_=>Set_ -->
| [`tree deepStringBuckets : Bytes32 => Bytes32 => Bytes32 => OpaqueString`](../../tests/NestedOpaqueMap.lean#L47) | Three scalar keys require Bytes32 keys and OpaqueString values. Coin expands separately. | No | <!-- nlstate nlstateTree_:_=>_=>_=>__1 -->
| [`tree shares : Bytes32 => Native => UInt 64`](../../contracts/EffectCallCases.lean#L36) | Index values by two keys. Key types must match in order. | After | <!-- nlstate nlstateTree_:_=>_=>__1 -->

## Record layouts

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`enabled : Bool`](../../tests/LanguageExamples.lean#L47) | Name a stored field. Field names must be distinct. | After | <!-- nlcompositefield nlcompositefield_:_ -->
| [`nested : struct FixedBytesRecord { payload : Bytes 40 marker : Native }`](../../tests/NestedFixedBytesRecordCell.lean#L16) | Nest a record. Its leaves must have supported ledger types. | After | <!-- nlcompositefield nlcompositefield_:Struct_{_} -->
| [`struct Position { amount : Amount count : Count }`](../../tests/NominalUIntNestedRecords.lean#L22) | End a map path in a record. Field names must be distinct. | After | <!-- nlmaprecordtail nlmaprecordtailStruct_{_} -->
| [`List struct Position { amount : Amount count : Count }`](../../tests/NominalUIntNestedRecords.lean#L26) | End a map path in a List of records. Other collection names fail. | After | <!-- nlmaprecordtail nlmaprecordtail_Struct_{_} -->
| [`Coin`](../../tests/StateLayoutCollections.lean#L33) | Use Coin as a record value. Unknown shorthand fails. | After | <!-- nlmaprecordtail nlmaprecordtail_ -->
| [`List Coin`](../../tests/StateLayoutCollections.lean#L37) | Use List Coin as the value. Both words belong on one line. | After | <!-- nlmaprecordtail nlmaprecordtail___ -->
| [`UInt 8 => Coin`](../../tests/Coins.lean#L517) | Add a map key before a record value. Key depth is bounded. | After | <!-- nlmaprecordtail nlmaprecordtail_=>_ -->
| [`struct Key { enabled : Bool amount : UInt 16 } => Native`](../../tests/LanguageExamples.lean#L48) | Index a scalar by record. Fields must match in order. | After | <!-- nlrecordmaptail nlrecordmaptailStruct_{_}=>_ -->
| [`struct DeepNoteKey { active : Bool size : UInt 16 } => struct DeepNoteValue { active : Bool size : UInt 16 }`](../../tests/SourceFormCoverage.lean#L72) | Index a record by record. Key and value need their own layouts. | After | <!-- nlrecordmaptail nlrecordmaptailStruct_{_}=>Struct_{_} -->
| [`Native => struct Key { enabled : Bool amount : UInt 16 } => Native`](../../tests/LanguageExamples.lean#L48) | Add a key before a record key. Path depth is bounded. | After | <!-- nlrecordmaptail nlrecordmaptail_=>_ -->
| [`Set struct Flag { enabled : Bool amount : UInt 16 }`](../../tests/LanguageExamples.lean#L47) | End a map path in a set of records. Duplicate fields fail. | After | <!-- nlmapsettail nlmapsettailSetStruct_{_} -->
| [`Set Coin`](../../tests/StateLayoutCollections.lean#L35) | Use Set Coin as the value. Other shorthand fails. | After | <!-- nlmapsettail nlmapsettailSet_ -->
| [`UInt 8 => Set Coin`](../../tests/Coins.lean#L521) | Add a key before a set. Path depth is bounded. | After | <!-- nlmapsettail nlmapsettail_=>_ -->

## Merkle trees

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`tag : Bytes 3`](../../tests/NestedRecordMerkleLeaves.lean#L16) | Name a typed Merkle leaf field. Duplicate names fail. | No | <!-- nlmerkleafield nlmerkleafield_:_ -->
| [`details : struct Meta { approved : Bool count : UInt 16 }`](../../tests/NestedRecordMerkleLeaves.lean#L17) | Nest a Merkle record. Its leaf layout must fit. | No | <!-- nlmerkleafield nlmerkleafield_:Struct_{_} -->
| [`3`](../../tests/SourceFormCoverage.lean#L79) | Specify tree depth and optional leaf type. Unsupported depths fail. | No | <!-- nlmerklespec nlmerklespec_Of_ -->
| [`2 of struct Leaf { payload : Bytes 3 approved : Bool counterValue : UInt 16 }`](../../tests/RecordMerkleLeaves.lean#L15) | Specify depth and leaf record. Field types must support leaf encoding. | No | <!-- nlmerklespec nlmerklespec_OfStruct_{_} -->
| [`merkleTree hashes : 3`](../../tests/SourceFormCoverage.lean#L79) | Store a Merkle tree. Depth must fit ledger limits. | No | <!-- nlstate nlstateMerkleTree_:_ -->
| [`historicMerkleTree pastHashes : 3`](../../tests/SourceFormCoverage.lean#L80) | Keep earlier Merkle roots. Depth must fit ledger limits. | No | <!-- nlstate nlstateHistoricMerkleTree_:_ -->
| [`tree ordinary : Bytes32 => Native => MerkleTree 2`](../../tests/NestedMerkle.lean#L32) | Store a Merkle tree per key pair. Both keys must fit. | No | <!-- nlstate nlstateTree_:_=>_=>MerkleTree_ -->
| [`tree archives : Bytes32 => Native => HistoricMerkleTree 2`](../../tests/NestedMerkle.lean#L33) | Keep historic roots per key pair. Both keys must fit. | No | <!-- nlstate nlstateTree_:_=>_=>HistoricMerkleTree_ -->
| [`tree ordinary : Bytes32 => MerkleTree 2 of Native`](../../tests/OrdinaryIndexedReset.lean#L38) | Store a Merkle tree per key. The key must fit. | No | <!-- nlstate nlstateTree_:_=>MerkleTree_ -->
| [`tree archives : Bytes32 => HistoricMerkleTree 4`](../../tests/StateLayoutCollections.lean#L40) | Keep historic roots per key. The key must fit. | No | <!-- nlstate nlstateTree_:_=>HistoricMerkleTree_ -->

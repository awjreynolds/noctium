import Noctium.Frontend.Core.Registry

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

scoped syntax (name := noctiumEnumTypeCommand) "noctium_enum" ident "where" ident* "end" : command
scoped syntax (name := noctiumUIntTypeCommand) "noctium_uint_type" ident ":="
  "UInt" num : command

namespace Frontend.Core.Internal

def isNamedType (name : Name) : TSyntax `nltype → _root_.Bool
  | `(nltype| $id:ident) => id.getId == name
  | _ => _root_.Bool.false

end Frontend.Core.Internal

open Lean.Parser in
def commentBeforeName := leading_parser many1 Lean.Parser.Command.docComment >> ident

def nlDeclName : Lean.Parser.Parser :=
  Lean.Parser.setExpected ["identifier"] (Lean.Parser.ident <|> commentBeforeName)

declare_syntax_cat nlcstmt
scoped syntax "public" nlDeclName ":" nltype : nlcstmt
scoped syntax "private" nlDeclName ":" nltype : nlcstmt
scoped syntax "let" ident ":" nltype ":=" nlexpr : nlcstmt
scoped syntax (name := circuitCallWithMessage) ident "(" nlexpr "," str ")" : nlcstmt
scoped syntax "assert" nlexpr "," str : nlcstmt
scoped syntax "output" nlDeclName ":" nltype ":=" nlexpr : nlcstmt
scoped syntax (name := circuitCommand) "noctium_circuit" nlDeclName "where" nlcstmt* "end" : command

declare_syntax_cat nlstate
scoped syntax "cell" nlDeclName ":" nltype : nlstate
scoped syntax "sealed" "cell" nlDeclName ":" nltype : nlstate
scoped syntax "sealed" "map" nlDeclName ":" nltype "=>" nltype : nlstate
scoped syntax "sealed" "set" nlDeclName ":" nltype : nlstate
declare_syntax_cat nlconstructorparam
scoped syntax ident ":" nltype : nlconstructorparam
scoped syntax ident ":" nltype "as" "[" (ident <|> "_"),* "]" : nlconstructorparam
declare_syntax_cat noctium_bind_pattern
declare_syntax_cat noctium_bind_field
scoped syntax ident : noctium_bind_pattern
scoped syntax "_" : noctium_bind_pattern
scoped syntax "[" noctium_bind_pattern,* "]" : noctium_bind_pattern
scoped syntax "{" noctium_bind_field,* "}" : noctium_bind_pattern
scoped syntax ident (":=" noctium_bind_pattern)? : noctium_bind_field
scoped syntax ident ":" "Payload" ident "as" noctium_bind_pattern : nlconstructorparam
declare_syntax_cat nlconstructorinit
scoped syntax "readCaller" "as" "(" ident "," ident "," ident "," ident ")" : nlconstructorinit
scoped syntax "let" ident ":" nltype ":=" "witness" ident : nlconstructorinit
scoped syntax "initialize" ident ":=" nlexpr : nlconstructorinit
scoped syntax "initialize" ident ":=" str : nlconstructorinit
scoped syntax "initializeCounter" ident "from" ident : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlexpr : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" ":=" "emptyMap" : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" : nlconstructorinit
scoped syntax "initializeMember" ident "from" ident "[" nlexpr "]" : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" : nlconstructorinit
scoped syntax "increment" ident "by" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "increment" ident "by" nlexpr : nlconstructorinit
scoped syntax "pushFront" ident ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "pushFront" ident ":=" nlexpr : nlconstructorinit
scoped syntax "constructor" "(" nlconstructorparam,* ")" "where" nlconstructorinit* "end" : nlstate
scoped syntax (name := unclosedConstructor) (priority := low)
  "constructor" "(" nlconstructorparam,* ")" "where" nlconstructorinit* : nlstate
scoped syntax "constructor" "from" ident "entry" str : nlstate
scoped syntax "map" nlDeclName ":" nltype "=>" nltype : nlstate
scoped syntax "counter" nlDeclName : nlstate
scoped syntax "sealed" "counter" nlDeclName : nlstate
scoped syntax "sealed" ident nlDeclName ":" nltype : nlstate
declare_syntax_cat nlcompositefield
scoped syntax ident ":" nltype : nlcompositefield
scoped syntax ident ":" "struct" ident "{" nlcompositefield* "}" : nlcompositefield
declare_syntax_cat nlmerkleafield
scoped syntax ident ":" nltype : nlmerkleafield
scoped syntax ident ":" "struct" ident "{" nlmerkleafield* "}" : nlmerkleafield
declare_syntax_cat nlmaprecordtail
scoped syntax "struct" ident "{" nlcompositefield* "}" : nlmaprecordtail
scoped syntax ident "struct" ident "{" nlcompositefield* "}" : nlmaprecordtail
scoped syntax ident : nlmaprecordtail
scoped syntax withPosition(ident lineEq ident) : nlmaprecordtail
scoped syntax nltype "=>" nlmaprecordtail : nlmaprecordtail
declare_syntax_cat nlrecordmaptail
scoped syntax "struct" ident "{" nlcompositefield* "}" "=>" nltype : nlrecordmaptail
scoped syntax "struct" ident "{" nlcompositefield* "}" "=>" "struct" ident "{" nlcompositefield* "}" : nlrecordmaptail
scoped syntax nltype "=>" nlrecordmaptail : nlrecordmaptail
scoped syntax "map" nlDeclName ":" nltype "=>"
  "struct" ident "{" nlcompositefield* "}" : nlstate
declare_syntax_cat nlmapsettail
scoped syntax "Set" "struct" ident "{" nlcompositefield* "}" : nlmapsettail
scoped syntax "Set" ident : nlmapsettail
scoped syntax nltype "=>" nlmapsettail : nlmapsettail
scoped syntax "cell" nlDeclName ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "sealed" "cell" nlDeclName ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "set" nlDeclName ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "sealed" "set" nlDeclName ":" "struct" ident "{" nlcompositefield* "}" : nlstate
declare_syntax_cat nlmerklespec
scoped syntax num ("of" nltype)? : nlmerklespec
scoped syntax num "of" "struct" ident "{" nlmerkleafield* "}" : nlmerklespec
scoped syntax "merkleTree" nlDeclName ":" nlmerklespec : nlstate
scoped syntax "historicMerkleTree" nlDeclName ":" nlmerklespec : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nlrecordmaptail : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" "Set" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" nlDeclName ":" "struct" ident "{" nlcompositefield* "}" "=>" nltype : nlstate
scoped syntax "tree" nlDeclName ":" "struct" ident "{" nlcompositefield* "}" "=>" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax (priority := low) "tree" nlDeclName ":" nltype "=>" nltype "=>" nltype "=>" nlmaprecordtail : nlstate
scoped syntax (priority := low) "tree" nlDeclName ":" nltype "=>" nltype "=>" nlmapsettail : nlstate
scoped syntax ident nlDeclName ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" withPosition(ident lineEq "struct" ident) "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" withPosition(ident lineEq "struct" ident) "{" nlcompositefield* "}" : nlstate
scoped syntax ident nlDeclName ":" nltype : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" withPosition(ident lineEq nltype) : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" withPosition(ident lineEq nltype) : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" "Counter" : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" "Counter" : nlstate
scoped syntax "numberedSet" nlDeclName ":" nltype : nlstate
scoped syntax "set" nlDeclName ":" nltype : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" "Set" nltype : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" "Set" nltype : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" "MerkleTree" nlmerklespec : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" "HistoricMerkleTree" nlmerklespec : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" "MerkleTree" nlmerklespec : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" "HistoricMerkleTree" nlmerklespec : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" nltype "=>" nltype : nlstate
scoped syntax "tree" nlDeclName ":" nltype "=>" nltype "=>" nltype : nlstate
scoped syntax "sealed" "tree" nlDeclName ":" nltype "=>" nltype "=>" nltype : nlstate

declare_syntax_cat nlleaves
scoped syntax "fields(" nlexpr,* ")" : nlleaves
scoped syntax "initialize" ident ":=" nlleaves : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlleaves : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" ":=" nlleaves : nlconstructorinit
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlexpr : nlconstructorinit
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlleaves : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlleaves : nlconstructorinit
scoped syntax "insert" ident "[" nlleaves "]" : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" : nlconstructorinit
scoped syntax "pushFront" ident ":=" nlleaves : nlconstructorinit
scoped syntax "when" nlexpr "pushFront" ident ":=" nlleaves : nlconstructorinit

declare_syntax_cat nlledgervalue
scoped syntax nlexpr : nlledgervalue
scoped syntax nlleaves : nlledgervalue

declare_syntax_cat nlpath
scoped syntax ident : nlpath
scoped syntax nlpath "[" nlexpr "]" : nlpath

declare_syntax_cat nlrecordmapkeysteps
scoped syntax "[" nlleaves "]" : nlrecordmapkeysteps
scoped syntax "[" nlexpr "]" nlrecordmapkeysteps : nlrecordmapkeysteps
declare_syntax_cat nlrecordmapkeypath
scoped syntax ident "[" nlexpr "]" "[" nlexpr "]" nlrecordmapkeysteps : nlrecordmapkeypath

declare_syntax_cat nlupdate
scoped syntax "claimContractCall" "(" nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimContractCall" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimShielded" "(" ident "," nlexpr ")" : nlupdate
scoped syntax "mintShielded" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "mintUnshielded" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "receiveUnshielded" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "incUnshieldedInputs" "(" nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "incUnshieldedOutputs" "(" nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimUnshieldedCoinSpendTo" "(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimUnshieldedCoinSpend" "(" nlexpr "," nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "requireContractCaller" "(" nlexpr ")" : nlupdate
scoped syntax "checkpoint" : nlupdate
declare_syntax_cat nleventfield
scoped syntax ident ":=" nlexpr : nleventfield
scoped syntax "emitEvent" "(" ident ")" : nlupdate
scoped syntax "emitEvent" "(" ident "," nleventfield,+ ")" : nlupdate

declare_syntax_cat nleffect
scoped syntax nlupdate : nleffect
scoped syntax "when" nlexpr nlupdate : nleffect
scoped syntax "read" nlpath "as" ident : nleffect
scoped syntax "readSelf" "as" ident : nleffect
scoped syntax "member" nlpath "as" ident : nleffect
scoped syntax "member" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "member" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "read" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "read" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "checkRoot" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "tokenBalance(" nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "tokenBalanceLt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "tokenBalanceGt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "headOrDefault" nlpath "as" "(" ident "," ident ")" : nleffect
scoped syntax "when" nlexpr "headOrDefault" nlpath "as" "(" ident "," ident ")" : nleffect
scoped syntax ident nlpath "as" ident : nleffect
scoped syntax "readCaller" "as" "(" ident "," ident "," ident "," ident ")" : nleffect
scoped syntax "when" nlexpr "readCaller" "as" "(" ident "," ident "," ident "," ident ")" : nleffect
scoped syntax "mintUnshieldedTo(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "mintUnshieldedTo(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "increment" nlpath "by" nlexpr : nleffect
scoped syntax "decrement" nlpath "by" nlexpr : nleffect
scoped syntax ident nlpath &"to" nlexpr : nleffect
scoped syntax "reset" nlpath : nleffect
scoped syntax "insertDefault" nlpath : nleffect
scoped syntax "insertDefault" ident "[" nlleaves "]" : nleffect
scoped syntax "insertDefault" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "resetHistory" nlpath : nleffect
scoped syntax "insertHash" nlpath ":=" nlexpr : nleffect
scoped syntax "insertField" nlpath ":=" nlexpr : nleffect
scoped syntax "assert" nlexpr "," str : nleffect
scoped syntax "assert" "missing(" ident "[" nlexpr "]" ")" "," str : nleffect
scoped syntax "write" ident ":=" nlexpr : nleffect
scoped syntax "write" ident ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlexpr "]" ":=" "emptyMap" : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "write" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "write" ident "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "write" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "pushFront" nlpath ":=" nlledgervalue : nleffect
scoped syntax "popFront" nlpath : nleffect
scoped syntax "remove" nlpath : nleffect
scoped syntax "remove" ident "[" nlleaves "]" : nleffect
scoped syntax "remove" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "remove" ident "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "remove" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "blockTimeBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "blockTimeAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "blockTimeAtOrAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "blockTimeAtOrBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "counterLessThan" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "insert" nlpath "keepingNumber" : nleffect
scoped syntax "when" nlexpr "insert" nlpath "keepingNumber" : nleffect
scoped syntax "insert" nlpath : nleffect
scoped syntax "insert" ident "[" nlleaves "]" : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "write" ident ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "assert" nlexpr "," str : nleffect
scoped syntax "when" nlexpr "read" nlpath "as" ident : nleffect
scoped syntax "when" nlexpr "readSelf" "as" ident : nleffect
scoped syntax "when" nlexpr "member" nlpath "as" ident : nleffect
scoped syntax "when" nlexpr "member" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "member" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "read" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "read" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "checkRoot" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "when" nlexpr "tokenBalance(" nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "tokenBalanceLt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "tokenBalanceGt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "counterLessThan" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "when" nlexpr ident nlpath "as" ident : nleffect
scoped syntax "when" nlexpr "increment" nlpath "by" nlexpr : nleffect
scoped syntax "when" nlexpr "decrement" nlpath "by" nlexpr : nleffect
scoped syntax "when" nlexpr ident nlpath &"to" nlexpr : nleffect
scoped syntax "when" nlexpr "reset" nlpath : nleffect
scoped syntax "when" nlexpr "insertDefault" nlpath : nleffect
scoped syntax "when" nlexpr "insertDefault" ident "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "insertDefault" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "resetHistory" nlpath : nleffect
scoped syntax "when" nlexpr "insertHash" nlpath ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insertField" nlpath ":=" nlexpr : nleffect
scoped syntax "insertHashIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "insertFieldIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insertHashIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insertFieldIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "insertHash" ident ":=" nlexpr : nlconstructorinit
scoped syntax "insertHashIndex" ident "at" nlexpr ":=" nlexpr : nlconstructorinit
scoped syntax "insertField" ident ":=" nlexpr : nlconstructorinit
scoped syntax "insertFieldIndex" ident "at" nlexpr ":=" nlexpr : nlconstructorinit
scoped syntax "insertLeaf" ident ":=" nlledgervalue : nlconstructorinit
scoped syntax "insertLeafIndex" ident "at" nlexpr ":=" nlledgervalue : nlconstructorinit
scoped syntax "insertLeafDefault" ident "at" nlexpr : nlconstructorinit
scoped syntax "insertLeaf" nlpath ":=" nlledgervalue : nleffect
scoped syntax "when" nlexpr "insertLeaf" nlpath ":=" nlledgervalue : nleffect
scoped syntax "insertLeafIndex" nlpath "at" nlexpr ":=" nlledgervalue : nleffect
scoped syntax "when" nlexpr "insertLeafIndex" nlpath "at" nlexpr ":=" nlledgervalue : nleffect
scoped syntax "insertLeafDefault" nlpath "at" nlexpr : nleffect
scoped syntax "when" nlexpr "insertLeafDefault" nlpath "at" nlexpr : nleffect
scoped syntax "when" nlexpr "pushFront" nlpath ":=" nlledgervalue : nleffect
scoped syntax "when" nlexpr "popFront" nlpath : nleffect
scoped syntax "when" nlexpr "remove" nlpath : nleffect
scoped syntax "when" nlexpr "blockTimeBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "blockTimeAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "blockTimeAtOrAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "blockTimeAtOrBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "insert" nlpath : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect

scoped syntax "read" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "when" nlexpr "read" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "member" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "when" nlexpr "member" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "insert" nlrecordmapkeypath ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" nlrecordmapkeypath ":=" nlexpr : nleffect
scoped syntax "insert" nlrecordmapkeypath ":=" nlleaves : nleffect
scoped syntax "when" nlexpr "insert" nlrecordmapkeypath ":=" nlleaves : nleffect
scoped syntax "remove" nlrecordmapkeypath : nleffect
scoped syntax "when" nlexpr "remove" nlrecordmapkeypath : nleffect
scoped syntax "insertDefault" nlrecordmapkeypath : nleffect
scoped syntax "when" nlexpr "insertDefault" nlrecordmapkeypath : nleffect

declare_syntax_cat nlcoinrecipient
scoped syntax nlexpr : nlcoinrecipient
scoped syntax "contractOrUser(" nlexpr "," nlexpr ")" : nlcoinrecipient
scoped syntax "receiveCoin(" nlledgervalue "," nlexpr ")" "as" ident : nleffect
scoped syntax "sendCoin(" ident "," nlcoinrecipient "," nlexpr ")" "as" "(" ident "," ident ")" : nleffect
scoped syntax "mergeCoins(" ident "," ident ")" "as" ident : nleffect
scoped syntax "mintCoin(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "mintCoinTo(" nlexpr "," nlexpr "," nlexpr "," nlcoinrecipient ")" "as" ident : nleffect
scoped syntax "knownCoin(" nlleaves ")" "as" ident : nleffect
scoped syntax ident ident : nleffect
scoped syntax (priority := low) "insert" nlpath ":=" nlledgervalue : nleffect

declare_syntax_cat nlstatement
scoped syntax "for" ident "in" num "..<" num "do" nlstatement* "end" : nlstatement
scoped syntax "for" ident "in" ident "do" nlstatement* "end" : nlstatement
scoped syntax "let" ident ":=" &"call" ident "(" nlexpr,* ")" : nlstatement
scoped syntax ident ident "(" nlexpr,* ")" : nlstatement
scoped syntax "let" ident ":=" &"call" ident "(" "{" noctium_record_field,* "}" ")" : nlstatement
scoped syntax ident ident "(" "{" noctium_record_field,* "}" ")" : nlstatement
scoped syntax "let" ident ":=" nlexpr : nlstatement
scoped syntax (name := entryCallWithMessage) ident "(" nlexpr "," str ")" : nlstatement
scoped syntax ident "(" ident,* ")" : nlstatement
scoped syntax nleffect : nlstatement
scoped syntax "if" nlexpr "then" "{" nlstatement* "}" "else" "{" nlstatement* "}" : nlstatement

scoped syntax "read" nlpath "as" ident : nlconstructorinit
scoped syntax "member" nlpath "as" ident : nlconstructorinit
scoped syntax (name := constructorCallWithMessage) ident "(" nlexpr "," str ")" : nlconstructorinit
scoped syntax "assert" nlexpr "," str : nlconstructorinit
scoped syntax "remove" nlpath : nlconstructorinit
scoped syntax "reset" nlpath : nlconstructorinit
scoped syntax "decrement" nlpath "by" nlexpr : nlconstructorinit
scoped syntax "for" ident "in" num "..<" num "do" nlstatement* "end" : nlconstructorinit
scoped syntax "let" ident ":=" nlexpr : nlconstructorinit
scoped syntax ident "(" ident,* ")" : nlconstructorinit
scoped syntax "if" nlexpr "then" "{" nlstatement* "}" "else" "{" nlstatement* "}" : nlconstructorinit

declare_syntax_cat nlreturn
scoped syntax "return" ident ":" nltype ":=" nlexpr : nlreturn
scoped syntax "returnMaybe" ident "as" "(" ident "," ident ")" : nlreturn
scoped syntax "returnEither" ident "as" "(" ident "," ident "," ident ")" : nlreturn
scoped syntax "return" ident : nlreturn

declare_syntax_cat nlfunctionparam
scoped syntax ident ":" nltype : nlfunctionparam
declare_syntax_cat nlentry
scoped syntax "noctium_function" nlDeclName "(" nlfunctionparam,* ")" ":" &"Unit" "where" nlstatement* "end" : nlentry
scoped syntax "entry" nlDeclName "uses" ident "where" nlstatement* nlreturn* "end" : nlentry
scoped syntax "entry" nlDeclName "uses" ident ident "[" ident,* "]" "where" nlstatement* nlreturn* "end" : nlentry
scoped syntax "entry" nlDeclName "from" ident "entry" str "end" : nlentry
scoped syntax (name := contractCommand) "noctium_contract" nlDeclName "where" nlstate* nlentry* "end" : command

declare_syntax_cat nlmigrationcell (behavior := both)
scoped syntax &"prior" ident ":" nltype : nlmigrationcell
scoped syntax &"next" ident ":" nltype ":=" nlexpr : nlmigrationcell
/-- The one-time step from the stored cells of one contract version to those of the next one. The
order of the lines is the order of the slots. -/
scoped syntax (name := migrationCommand) "noctium_migration" ident "where" nlmigrationcell* "end" :
  command

declare_syntax_cat nlinterfacefield
scoped syntax ident ":" nltype : nlinterfacefield
declare_syntax_cat nlinterfacevalue
scoped syntax nlinterfacefield : nlinterfacevalue
scoped syntax ident ":=" "fields(" nlinterfacefield,* ")" : nlinterfacevalue
declare_syntax_cat nlinterfaceentry
scoped syntax "entry" ident "accepts" "[" nlinterfacevalue,* "]"
  "yields" "[" nlinterfacevalue,* "]" : nlinterfaceentry
scoped syntax (name := interfaceCommand) "noctium_interface" ident "where"
  nlinterfaceentry* "end" : command
scoped syntax (name := implementsCommand) "noctium_implements" ident "implements" ident : command

open scoped Noctium

end Noctium

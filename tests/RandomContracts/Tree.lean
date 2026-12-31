import Noctium.Frontend.Surface.Tree
import Noctium.Frontend.Surface.SourceText

namespace RandomContracts
open Noctium.Surface

inductive Tree where
  | unequal (left right : Tree)
  | node (form : Noctium.Surface.Form Tree)

instance : Inhabited Tree := ⟨.node (.number (.boolean false))⟩

private def call (name : String) (arguments : List String) : String :=
  s!"{name}({String.intercalate ", " arguments})"

private def list (values : List String) : String := s!"[{String.intercalate ", " values}]"

private def leaf (source : Lean.TSyntax kind) : String := sourceText source

private def numberText (text : α → String) : Number α → String
  | .literal value => leaf value
  | .boolean value => toString value
  | .uint value => call "uint" [leaf value]
  | .arithmetic .add left right => call "add" [text left, text right]
  | .arithmetic .sub left right => s!"({text left}) - ({text right})"
  | .arithmetic .mul left right => call "mul" [text left, text right]
  | .inverse value => call "inv" [text value]
  | .cast target value => call "cast" [leaf target, text value]
  | .order comparison left right => s!"{text left} {leaf comparison} {text right}"
  | .equal left right => s!"({text left}) == ({text right})"
  | .gate .conjunction left right => call "boolAnd" [text left, text right]
  | .gate .disjunction left right => call "boolOr" [text left, text right]
  | .gate .difference left right => call "boolXor" [text left, text right]
  | .negation value => call "boolNot" [text value]
  | .shortCircuit .andThen left right => call "andThen" [text left, text right]
  | .shortCircuit .orElse left right => call "orElse" [text left, text right]
  | .select condition yes no => call "select" [text condition, text yes, text no]
  | .conditional .call condition yes no => call "ite" [text condition, text yes, text no]
  | .conditional .words condition yes no => s!"if {text condition} then {text yes} else {text no}"

private def bytesText (text : α → String) : ByteForm α → String
  | .digestLiteral value => call "bytes32" [leaf value]
  | .literal length value => call "bytes" [leaf length, leaf value]
  | .byte value index => call "byteAt" [text value, leaf index]
  | .reverse .digest value => call "reverseBytes32" [text value]
  | .reverse .string value => call "reverseBytes" [text value]
  | .slice value start stop => call "sliceBytes" [text value, leaf start, leaf stop]
  | .concat left right => call "concatBytes" [text left, text right]
  | .convert .fromScalar value => call "toBytes32" [text value]
  | .convert .fromNative value => call "upgradeFromNative" [text value]
  | .convert .toNative value => call "degradeToNative" [text value]
  | .encode value length => call "toBytes" [text value, leaf length]
  | .serialize value length => call "serialize" [text value, leaf length]
  | .decode .wire target value => call "deserialize" [leaf target, text value]
  | .decode .canonical target value => call "fromBytes" [leaf target, text value]
  | .decode .reducing target value => call "reduceBytes" [leaf target, text value]

private def unprinted (family : String) : String := s!"unprinted_{family}"

private def hashText (text : α → String) : Hash α → String
  | .digest .persistent value => call "persistentHash32" [text value]
  | .digest .sha256 value => call "sha256" [text value]
  | .vector .persistentBytes values => call "persistentHashVector32" [list (values.map text)]
  | .vector .persistentNative values => call "persistentHashNativeVector" [list (values.map text)]
  | .persistentValue value => call "persistentHash" [text value]
  | .persistentValueCommit value opening =>
    call "persistentCommit" [text value, text opening]
  | .persistentNative value => call "persistentHashNative" [text value]
  | .nativeToken => "nativeToken()"
  | .tokenType domain address => call "tokenType" [text domain, text address]
  | .burnKey => "shieldedBurnKey()"
  | .digest .sha512 _ | .digest .keccak256 _ | .vector .transientNative _ | .poseidon2 ..
  | .persistentPoint _ | .transientValue _ | .valueToCurve _ | .typed .. | .commit ..
  | .outputNonce _ | .indexedNonce .. => unprinted "hash"

private def itemText (text : α → String) (item : SequenceItem α) : String :=
  if item.spread then s!"..{text item.value}" else text item.value

private def aggregateText (text : α → String) : Aggregate α → String
  | .either tag left right => call "either" [text tag, text left, text right]
  | .present value => call "some" [text value]
  | .absentScalar type => call "none" [leaf type]
  | .defaultScalar type => call "default" [leaf type]
  | .sequence .tuple items => call "tuple" (items.map (itemText text))
  | .sequence .vector items => call "vector" (items.map (itemText text))
  | .sequence .packed items => call "packBytes" (items.map (itemText text))
  | .slice value start stop => call "slice" [text value, leaf start, leaf stop]
  | .field value name => call "field" [text value, leaf name]
  | .element value index => call "elementAt" [text value, text index]
  | .branch .. | .absentNamed _ | .absentPayload _ | .defaultPayload _ | .record ..
  | .payloadVector .. | .enumTag _ | .enumMember .. | .enumCast .. | .enumDecode ..
  | .codec .. => unprinted "aggregate"

private def stepText (text : α → String) : CallbackStep α → String
  | .bind _ name value => s!"let {leaf name} := {text value} "
  | .require _ condition message => s!"assert {text condition}, {leaf message} "

private def callback (parameters : List Lean.Ident) (body : String) : String :=
  s!"fun {String.intercalate " " (parameters.map leaf)} => {body}"

private def controlText (text : α → String) : Control α → String
  | .name name => leaf name
  | .binding name value body => s!"let {leaf name} := {text value} in {text body}"
  | .block steps result => s!"do {String.join (steps.map (stepText text))}return {text result} end"
  | .map sequences parameters body =>
    call "map" [list (sequences.map text), callback parameters (text body)]
  | .fold initial sequences parameters body =>
    call "fold" [text initial, list (sequences.map text), callback parameters (text body)]
  | .assertThen condition message body => call "assert" [text condition, leaf message, text body]
  | .disclose value => call "disclose" [text value]
  | .copyValue value => call "copyValue" [text value]
  | .call function arguments => call (leaf function) (arguments.map text)
  | .assertUnit .. | .publicAddress .. | .assumeFreshOpening _ | .tupleAt .. | .witness .. | .commitment _ =>
    unprinted "control"

partial def Tree.text : Tree → String
  | .unequal left right => s!"({left.text}) != ({right.text})"
  | .node (.number form) => numberText text form
  | .node (.bytes form) => bytesText text form
  | .node (.hash form) => hashText text form
  | .node (.aggregate form) => aggregateText text form
  | .node (.control form) => controlText text form
  | .node (.curve _) | .node .unknown => unprinted "curve"

end RandomContracts

import tests.RandomContracts.Choices
import tests.RandomContracts.Leaves
import tests.RandomContracts.Tree
import Noctium.ScalarPolicy

namespace RandomContracts
open Noctium (Ty)
open Noctium.Surface

structure Typed (type : Ty) where
  tree : Tree
  secret : Bool := false
  closed : Bool := true

abbrev Unsigned := (maximum : Nat) × Typed (.uint maximum)

namespace Typed

private def number (form : Number Tree) : Tree := .node (.number form)
private def bytes (form : ByteForm Tree) : Tree := .node (.bytes form)
private def control (form : Control Tree) : Tree := .node (.control form)
private def aggregate (form : Aggregate Tree) : Tree := .node (.aggregate form)

def name (name : String) (secret : Bool) : Typed type :=
  {tree := control (.name (identifier name)), secret}

def boolean (value : Bool) : Typed .bool := {tree := number (.boolean value)}

def literal (value : Nat) : Typed (.uint value) := {tree := number (.literal (numeral value))}

def annotated (value : Nat) : Typed (.uint value) := {tree := number (.uint (numeral value))}

def constant (type : Ty) (value : Nat) : Typed type :=
  {tree := number (.cast (typeSyntax type) (literal value).tree)}

def cast (target : Ty) (value : Typed source) : Typed target :=
  {tree := number (.cast (typeSyntax target) value.tree), secret := value.secret}

def add (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed (.uint (m + n)) :=
  {tree := number (.arithmetic .add left.tree right.tree), secret := left.secret || right.secret}

def sub (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed (.uint m) :=
  {tree := number (.arithmetic .sub left.tree right.tree), secret := left.secret || right.secret}

def mul (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed (.uint (m * n)) :=
  {tree := number (.arithmetic .mul left.tree right.tree), secret := left.secret || right.secret}

def fieldArithmetic (operation : Noctium.ScalarPolicy.Binary) (left right : Typed .native) :
    Typed .native :=
  {tree := number (.arithmetic operation left.tree right.tree), secret := left.secret || right.secret}

def widened (value : Typed (.uint n)) : Typed .native := {value with}

def fitted (value : Typed (.uint n)) (_ : n ≤ maximum) : Typed (.uint maximum) := {value with}

def inverse (value : Typed .native) : Typed .native :=
  {tree := number (.inverse value.tree), secret := value.secret}

def order (comparison : Lean.TSyntax `nlorder) (left : Typed (.uint m)) (right : Typed (.uint n)) :
    Typed .bool :=
  {tree := number (.order comparison left.tree right.tree), secret := left.secret || right.secret,
    closed := false}

def equal (left right : Typed type) : Typed .bool :=
  {tree := number (.equal left.tree right.tree), secret := left.secret || right.secret}

def equalUnsigned (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed .bool :=
  {tree := number (.equal left.tree right.tree), secret := left.secret || right.secret}

def gate (gate : Gate) (left right : Typed .bool) : Typed .bool :=
  {tree := number (.gate gate left.tree right.tree), secret := left.secret || right.secret}

def negation (value : Typed .bool) : Typed .bool :=
  {tree := number (.negation value.tree), secret := value.secret}

def shortCircuit (operation : ShortCircuit) (left right : Typed .bool) : Typed .bool :=
  {tree := number (.shortCircuit operation left.tree right.tree), secret := left.secret || right.secret}

def select (condition : Typed .bool) (yes no : Typed type) : Typed type :=
  {tree := number (.select condition.tree yes.tree no.tree)
   secret := condition.secret || yes.secret || no.secret}

def conditional (spelling : ConditionalSpelling) (condition : Typed .bool) (yes no : Typed type) :
    Typed type :=
  {tree := number (.conditional spelling condition.tree yes.tree no.tree)
   secret := condition.secret || yes.secret || no.secret
   closed := spelling matches .call}

def text (length : Nat) (value : String) : Typed (.bytes length) :=
  {tree := bytes (.literal (numeral length) (quoted value))}

def digestText (value : String) : Typed (.bytes 32) :=
  {tree := bytes (.digestLiteral (quoted value))}

def byteAt (value : Typed (.bytes length)) (index : Fin length) : Typed (.uint 255) :=
  {tree := bytes (.byte value.tree (numeral index)), secret := value.secret}

def reverse (value : Typed (.bytes length)) : Typed (.bytes length) :=
  {tree := bytes (.reverse .string value.tree), secret := value.secret}

def reverseDigest (value : Typed (.bytes 32)) : Typed (.bytes 32) :=
  {tree := bytes (.reverse .digest value.tree), secret := value.secret}

def slice (value : Typed (.bytes (before + length + after))) : Typed (.bytes length) :=
  {tree := bytes (.slice value.tree (numeral before) (numeral (before + length)))
   secret := value.secret}

def concat (left : Typed (.bytes m)) (right : Typed (.bytes n)) : Typed (.bytes (m + n)) :=
  {tree := bytes (.concat left.tree right.tree), secret := left.secret || right.secret}

def nativeBytes (conversion : ByteConversion) (value : Typed .native) : Typed (.bytes 32) :=
  {tree := bytes (.convert conversion value.tree), secret := value.secret}

def bytesNative (value : Typed (.bytes 32)) : Typed .native :=
  {tree := bytes (.convert .toNative value.tree), secret := value.secret}

def encode (value : Typed type) (length : Nat) : Typed (.bytes length) :=
  {tree := bytes (.encode value.tree (numeral length)), secret := value.secret}

def serialize (value : Typed type) (length : Nat) : Typed (.bytes length) :=
  {tree := bytes (.serialize value.tree (numeral length)), secret := value.secret}

def decode (decoder : Decoder) (target : Ty) (value : Typed (.bytes length)) : Typed target :=
  {tree := bytes (.decode decoder (typeSyntax target) value.tree), secret := value.secret}

def digest (algorithm : Digest) (value : Typed (.bytes length)) : Typed (.bytes 32) :=
  {tree := .node (.hash (.digest algorithm value.tree)), secret := value.secret}

def digestNative (value : Typed .native) : Typed (.bytes 32) :=
  {tree := .node (.hash (.persistentNative value.tree)), secret := value.secret}

def digestVector (algorithm : VectorHash) (values : List (Typed type)) : Typed (.bytes 32) :=
  {tree := .node (.hash (.vector algorithm (values.map (·.tree)))), secret := values.any (·.secret)}

def binding (name : String) (value : Typed bound) (body : Typed type) : Typed type :=
  {tree := control (.binding (identifier name) value.tree body.tree), secret := body.secret
   closed := false}

def assertThen (condition : Typed .bool) (message : String) (body : Typed type) : Typed type :=
  {tree := control (.assertThen condition.tree (quoted message) body.tree)
   secret := condition.secret || body.secret}

def disclose (value : Typed type) : Typed type := {tree := control (.disclose value.tree)}

def published (value : Typed type) : Typed type := if value.secret then value.disclose else value

def copy (value : Typed type) : Typed type :=
  {tree := control (.copyValue value.tree), secret := value.secret}

def application (function : String) (arguments : List (Bool × Tree)) : Typed type :=
  {tree := control (.call (identifier function) (arguments.map (·.2)))
   secret := arguments.any (·.1)}

private def items (values : List (Typed type)) : List (SequenceItem Tree) :=
  values.map fun value => {spread := false, value := value.tree}

private def sequence (values : List (Typed type)) : Tree := aggregate (.sequence .vector (items values))

def element (values : List (Typed type)) (index : Typed (.uint m)) : Typed type :=
  {tree := aggregate (.element (sequence values) index.tree)
   secret := index.secret || values.any (·.secret)}

def pairElement (left : Typed first) (right : Typed second) : Typed second :=
  let items := [{spread := false, value := left.tree}, {spread := false, value := right.tree}]
  {tree := aggregate (.element (aggregate (.sequence .tuple items)) (literal 1).tree)
   secret := left.secret || right.secret}

def packed (values : List (Typed (.uint 255))) : Typed (.bytes values.length) :=
  {tree := aggregate (.sequence .packed (items values)), secret := values.any (·.secret)}

def presentValue (value : Typed type) : Typed type :=
  {tree := aggregate (.field (aggregate (.present value.tree)) (identifier "value"))
   secret := value.secret}

def isPresent (condition : Typed .bool) (value : Typed type) : Typed .bool :=
  let absent := aggregate (.absentScalar (typeSyntax type))
  let chosen := number (.conditional .call condition.tree (aggregate (.present value.tree)) absent)
  {tree := aggregate (.field chosen (identifier "is_some")), secret := condition.secret || value.secret}

def eitherSide (condition : Typed .bool) (left right : Typed type) (side : String) : Typed type :=
  {tree := aggregate (.field (aggregate (.either condition.tree left.tree right.tree)) (identifier side))
   secret := condition.secret || left.secret || right.secret}

def fold (initial : Typed type) (values : List (Typed item)) (total current : String)
    (body : Typed type) : Typed type :=
  {tree := control (.fold initial.tree [sequence values] [identifier total, identifier current] body.tree)
   secret := initial.secret || body.secret || values.any (·.secret)}

def mapped (values : List (Typed item)) (current : String) (body : Typed type) (index : Nat) :
    Typed type :=
  let sequence := control (.map [sequence values] [identifier current] body.tree)
  {tree := aggregate (.element sequence (literal index).tree)
   secret := body.secret || values.any (·.secret)}

def block (name : String) (value : Typed bound) (body : Typed type) : Typed type :=
  {tree := control (.block [.bind ⟨.missing⟩ (identifier name) value.tree] body.tree)
   secret := body.secret}

end Typed

instance : Inhabited (Typed type) := ⟨Typed.name "missing" false⟩

end RandomContracts

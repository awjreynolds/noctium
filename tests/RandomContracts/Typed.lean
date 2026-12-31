import tests.RandomContracts.Edges
import tests.RandomContracts.Leaves
import tests.RandomContracts.Meaning
import tests.RandomContracts.Tree
import Noctium.ScalarPolicy

namespace RandomContracts
open Noctium (Ty)
open Noctium.Surface

structure Typed (type : Ty) where
  tree : Tree
  secret : Bool := false
  closed : Bool := true
  meaning : Environment → Meaning := fun _ => .unknown

abbrev Unsigned := (maximum : Nat) × Typed (.uint maximum)

namespace Typed

private def number (form : Number Tree) : Tree := .node (.number form)
private def bytes (form : ByteForm Tree) : Tree := .node (.bytes form)
private def control (form : Control Tree) : Tree := .node (.control form)
private def aggregate (form : Aggregate Tree) : Tree := .node (.aggregate form)

private def textBytes (length : Nat) (value : String) : Meaning :=
  .bytes ((value.toUTF8.toList.map UInt8.toNat ++ List.replicate length 0).take length)

def name (name : String) (secret : Bool) : Typed type :=
  {tree := control (.name (identifier name)), secret
   meaning := fun environment => (environment.lookup name).getD .unknown}

def boolean (value : Bool) : Typed .bool :=
  {tree := number (.boolean value), meaning := fun _ => .flag value}

def literal (value : Nat) : Typed (.uint value) :=
  {tree := number (.literal (numeral value)), meaning := fun _ => .number value}

def annotated (value : Nat) : Typed (.uint value) :=
  {tree := number (.uint (numeral value)), meaning := fun _ => .number value}

def constant (type : Ty) (value : Nat) : Typed type :=
  {tree := number (.cast (typeSyntax type) (literal value).tree)
   meaning := fun _ => .cast type (.number value)}

def cast (target : Ty) (value : Typed source) : Typed target :=
  {tree := number (.cast (typeSyntax target) value.tree), secret := value.secret
   meaning := fun environment => .cast target (value.meaning environment)}

def add (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed (.uint (m + n)) :=
  {tree := number (.arithmetic .add left.tree right.tree), secret := left.secret || right.secret
   meaning := fun environment => (left.meaning environment).onNumbers (right.meaning environment)
     fun a b => .number (a + b)}

def sub (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed (.uint m) :=
  {tree := number (.arithmetic .sub left.tree right.tree), secret := left.secret || right.secret
   meaning := fun environment => (left.meaning environment).onNumbers (right.meaning environment)
     fun a b => if b ≤ a then .number (a - b) else .fails}

def mul (left : Typed (.uint m)) (right : Typed (.uint n)) : Typed (.uint (m * n)) :=
  {tree := number (.arithmetic .mul left.tree right.tree), secret := left.secret || right.secret
   meaning := fun environment => (left.meaning environment).onNumbers (right.meaning environment)
     fun a b => .number (a * b)}

def fieldArithmetic (operation : Noctium.ScalarPolicy.Binary) (left right : Typed .native) :
    Typed .native :=
  {tree := number (.arithmetic operation left.tree right.tree), secret :=
      left.secret || right.secret
   meaning := fun environment => (left.meaning environment).onNumbers
       (right.meaning environment) fun a b =>
     match operation with
     | .add => .inField (a + b)
     | .sub => .inField (Noctium.Field.modulus + a - b)
     | .mul => .inField (a * b)}

def widened (value : Typed (.uint n)) : Typed .native := {value with}

def fitted (value : Typed (.uint n)) (_ : n ≤ maximum) : Typed (.uint maximum) := {value with}

def inverse (value : Typed .native) : Typed .native :=
  {tree := number (.inverse value.tree), secret := value.secret
   meaning := fun environment => (value.meaning environment).inverse}

def order (comparison : Comparison) (left : Typed (.uint m)) (right : Typed (.uint n)) :
    Typed .bool :=
  {tree := number (.order comparison.sign left.tree right.tree)
   secret := left.secret || right.secret
   closed := false
   meaning := fun environment => (left.meaning environment).onNumbers (right.meaning environment)
     fun a b => .flag (comparison.holds a b)}

private def equality (left : Typed a) (right : Typed b) : Gen (Typed .bool) := do
  let unequal ← variation (oneIn 2)
  let tree := if unequal then Tree.unequal left.tree right.tree
    else number (.equal left.tree right.tree)
  return {tree, secret := left.secret || right.secret
          meaning := fun environment =>
            let same := (left.meaning environment).equal (right.meaning environment)
            if unequal then same.onNumber fun value => .flag (value == 0) else same}

def equal (left right : Typed type) : Gen (Typed .bool) := equality left right

def equalUnsigned (left : Typed (.uint m)) (right : Typed (.uint n)) : Gen (Typed .bool) :=
  equality left right

def gate (gate : Gate) (left right : Typed .bool) : Typed .bool :=
  {tree := number (.gate gate left.tree right.tree), secret := left.secret || right.secret
   meaning := fun environment => (left.meaning environment).onNumbers
       (right.meaning environment) fun a b =>
     match gate with
     | .conjunction => .flag (a == 1 && b == 1)
     | .disjunction => .flag (a == 1 || b == 1)
     | .difference => .flag (a != b)}

def negation (value : Typed .bool) : Typed .bool :=
  {tree := number (.negation value.tree), secret := value.secret
   meaning := fun environment => (value.meaning environment).onNumber fun a => .flag (a == 0)}

def shortCircuit (operation : ShortCircuit) (left right : Typed .bool) : Typed .bool :=
  {tree := number (.shortCircuit operation left.tree right.tree), secret :=
      left.secret || right.secret
   meaning := fun environment => match operation with
     | .andThen => (left.meaning environment).either (right.meaning environment) (.flag false)
     | .orElse => (left.meaning environment).either (.flag true) (right.meaning environment)}

def select (condition : Typed .bool) (yes no : Typed type) : Typed type :=
  {tree := number (.select condition.tree yes.tree no.tree)
   secret := condition.secret || yes.secret || no.secret
   meaning := fun environment => (condition.meaning environment).select (yes.meaning environment)
     (no.meaning environment)}

def conditional (spelling : ConditionalSpelling) (condition : Typed .bool) (yes no : Typed type) :
    Typed type :=
  {tree := number (.conditional spelling condition.tree yes.tree no.tree)
   secret := condition.secret || yes.secret || no.secret
   closed := spelling matches .call
   meaning := fun environment => (condition.meaning environment).either (yes.meaning environment)
     (no.meaning environment)}

def text (length : Nat) (value : String) : Typed (.bytes length) :=
  {tree := bytes (.literal (numeral length) (quoted value))
   meaning := fun _ => textBytes length value}

def digestText (value : String) : Typed (.bytes 32) :=
  {tree := bytes (.digestLiteral (quoted value))
   meaning := fun _ => textBytes 32 value}

def byteAt (value : Typed (.bytes length)) (index : Fin length) : Typed (.uint 255) :=
  {tree := bytes (.byte value.tree (numeral index)), secret := value.secret
   meaning := fun environment => (value.meaning environment).onBytes fun values => .number
       (values.getD index 0)}

def reverse (value : Typed (.bytes length)) : Typed (.bytes length) :=
  {tree := bytes (.reverse .string value.tree), secret := value.secret
   meaning := fun environment => (value.meaning environment).onBytes fun values =>
       .bytes values.reverse}

def reverseDigest (value : Typed (.bytes 32)) : Typed (.bytes 32) :=
  {tree := bytes (.reverse .digest value.tree), secret := value.secret
   meaning := fun environment => (value.meaning environment).onBytes fun values =>
       .bytes values.reverse}

def slice (value : Typed (.bytes (before + length + after))) : Typed (.bytes length) :=
  {tree := bytes (.slice value.tree (numeral before) (numeral (before + length)))
   secret := value.secret
   meaning := fun environment => (value.meaning environment).slice before length}

def concat (left : Typed (.bytes m)) (right : Typed (.bytes n)) : Typed (.bytes (m + n)) :=
  {tree := bytes (.concat left.tree right.tree), secret := left.secret || right.secret
   meaning := fun environment => .allBytes [left.meaning environment, right.meaning environment]}

def nativeBytes (conversion : ByteConversion) (value : Typed .native) : Typed (.bytes 32) :=
  {tree := bytes (.convert conversion value.tree), secret := value.secret
   meaning := fun environment => match conversion with
     | .fromNative => .allBytes [(.slice 0 31 (.encode 32 (value.meaning environment))), .bytes [0]]
     | _ => .encode 32 (value.meaning environment)}

def bytesNative (value : Typed (.bytes 32)) : Typed .native :=
  {tree := bytes (.convert .toNative value.tree), secret := value.secret
   meaning := fun environment => .canonical .native (.slice 0 31 (value.meaning environment))}

def encode (value : Typed type) (length : Nat) : Typed (.bytes length) :=
  {tree := bytes (.encode value.tree (numeral length)), secret := value.secret
   meaning := fun environment => .encode length (value.meaning environment)}

def serialize (value : Typed type) (length : Nat) : Typed (.bytes length) :=
  {tree := bytes (.serialize value.tree (numeral length)), secret := value.secret
   meaning := fun environment => .serialize type length (value.meaning environment)}

def decode (decoder : Decoder) (target : Ty) (value : Typed (.bytes length)) : Typed target :=
  {tree := bytes (.decode decoder (typeSyntax target) value.tree), secret := value.secret
   meaning := fun environment => match decoder with
     | .wire => .deserialize target (value.meaning environment)
     | .canonical => .canonical target (value.meaning environment)
     | .reducing => .reducing (value.meaning environment)}

def digest (algorithm : Digest) (value : Typed (.bytes length)) : Typed (.bytes 32) :=
  {tree := .node (.hash (.digest algorithm value.tree)), secret := value.secret
   meaning := fun environment => match algorithm with
     | .persistent | .sha256 => .digest (value.meaning environment)
     | _ => .unknown}

def digestNative (value : Typed .native) : Typed (.bytes 32) :=
  {tree := .node (.hash (.persistentNative value.tree)), secret := value.secret
   meaning := fun environment => .digest (.encode 32 (value.meaning environment))}

def digestVector (algorithm : VectorHash) (values : List (Typed type)) : Typed (.bytes 32) :=
  {tree := .node (.hash (.vector algorithm (values.map (·.tree)))), secret := values.any (·.secret)
   meaning := fun environment =>
     let parts := values.map fun value => match value.meaning environment with
       | .number number => .bytes (Meaning.littleEndian 32 number)
       | other => other
     .digest (.allBytes parts)}

def binding (name : String) (value : Typed bound) (body : Typed type) : Typed type :=
  {tree := control (.binding (identifier name) value.tree body.tree), secret := body.secret
   closed := false
   meaning := fun environment => (value.meaning environment).bind fun bound =>
     body.meaning ((name, bound) :: environment)}

def assertThen (condition : Typed .bool) (message : String) (body : Typed type) : Typed type :=
  {tree := control (.assertThen condition.tree (quoted message) body.tree)
   secret := condition.secret || body.secret
   meaning := fun environment => (condition.meaning environment).either
       (body.meaning environment) .fails}

def disclose (value : Typed type) : Typed type :=
  {tree := control (.disclose value.tree), meaning := value.meaning}

def published (value : Typed type) : Typed type := if value.secret then value.disclose else value

def copy (value : Typed type) : Typed type :=
  {tree := control (.copyValue value.tree), secret := value.secret
   meaning := fun environment => value.meaning environment}

def application (function : String) (arguments : List ((source : Ty) × Typed source))
    (applied : List Meaning → Meaning) : Typed type :=
  {tree := control (.call (identifier function) (arguments.map (·.2.tree)))
   secret := arguments.any (·.2.secret)
   meaning := fun environment => .all (arguments.map (·.2.meaning environment)) applied}

private def items (values : List (Typed type)) : List (SequenceItem Tree) :=
  values.map fun value => {spread := false, value := value.tree}

private def sequence {item : ElementType} (values : List (Typed item.type)) : Tree := aggregate (.sequence .vector
    (items values))

def element {item : ElementType} (values : List (Typed item.type)) (index : Typed (.uint m)) :
    Typed item.type :=
  {tree := aggregate (.element (sequence values) index.tree)
   secret := index.secret || values.any (·.secret)
   meaning := fun environment => .element (values.map (·.meaning environment))
     (index.meaning environment)}

def pairElement {first second : ElementType} (left : Typed first.type)
    (right : Typed second.type) : Typed second.type :=
  let items := [{spread := false, value := left.tree}, {spread := false, value := right.tree}]
  {tree := aggregate (.element (aggregate (.sequence .tuple items)) (literal 1).tree)
   secret := left.secret || right.secret
   meaning := fun environment => .all [left.meaning environment, right.meaning environment]
     fun _ => right.meaning environment}

def packed (values : List (Typed (.uint 255))) : Typed (.bytes values.length) :=
  {tree := aggregate (.sequence .packed (items values)), secret := values.any (·.secret)
   meaning := fun environment => .allBytes (values.map (·.meaning environment))}

def presentValue {item : ElementType} (value : Typed item.type) : Typed item.type :=
  {tree := aggregate (.field (aggregate (.present value.tree)) (identifier "value"))
   secret := value.secret
   meaning := fun environment => value.meaning environment}

def isPresent {item : ElementType} (condition : Typed .bool) (value : Typed item.type) :
    Typed .bool :=
  let absent := aggregate (.absentScalar (typeSyntax item.type))
  let chosen := number (.conditional .call condition.tree (aggregate (.present value.tree)) absent)
  {tree := aggregate (.field chosen (identifier "is_some")), secret :=
      condition.secret || value.secret
   meaning := fun environment => .all [condition.meaning environment, value.meaning environment]
       fun _ => condition.meaning environment}

def eitherSide {item : ElementType} (condition : Typed .bool) (left right : Typed item.type)
    (side : String) : Typed item.type :=
  {tree := aggregate (.field (aggregate (.either condition.tree left.tree right.tree))
      (identifier side))
   secret := condition.secret || left.secret || right.secret
   meaning := fun environment => .all [condition.meaning environment, left.meaning environment,
       right.meaning environment] fun _ =>
     .either (condition.meaning environment)
       (if side == "left" then left.meaning environment else .unknown)
       (if side == "left" then .unknown else right.meaning environment)}

def fold {result item : ElementType} (initial : Typed result.type)
    (values : List (Typed item.type)) (total current : String) (body : Typed result.type) :
    Typed result.type :=
  {tree := control (.fold initial.tree [sequence values] [identifier total,
      identifier current] body.tree)
   secret := initial.secret || body.secret || values.any (·.secret)
   meaning := fun environment => .all (values.map (·.meaning environment)) fun known =>
     known.foldl (fun sum item => sum.bind fun sum =>
       body.meaning ((current, item) :: (total, sum) :: environment)) (initial.meaning environment)}

def mapped {result item : ElementType} (values : List (Typed item.type)) (current : String)
    (body : Typed result.type) (index : Nat) : Typed result.type :=
  let sequence := control (.map [sequence values] [identifier current] body.tree)
  {tree := aggregate (.element sequence (literal index).tree)
   secret := body.secret || values.any (·.secret)
   meaning := fun environment => .all (values.map (·.meaning environment)) fun known =>
     .element (known.map fun item => body.meaning ((current, item) :: environment)) (.number index)}

end Typed

instance : Inhabited (Typed type) := ⟨Typed.name "missing" false⟩

end RandomContracts

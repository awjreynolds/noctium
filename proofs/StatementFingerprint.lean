import Lean
import Noctium.EntryPointHash

open Lean Meta

namespace PublishedStatements

private def label (n : Name) : String :=
  (privateToUserName n).eraseMacroScopes.toString

private def digest (s : String) : String :=
  Noctium.EntryPointHash.sha256Hex s.toUTF8

private structure Graph where
  ids : Std.HashMap Expr Nat := {}
  intern : Std.HashMap String Nat := {}
  nodes : Array String := #[]
  uses : Array Name := #[]

private def visit (graph : IO.Ref Graph) (fuel : Nat) (e : Expr) : MetaM Nat := do
  let fuel + 1 := fuel | throwError "statement expression too deep"
  if let some i := (← graph.get).ids[e]? then return i
  let child (x : Expr) := visit graph fuel x
  let reference (n : Name) : MetaM String := do
    let uses := (← graph.get).uses
    let i := uses.idxOf n
    if i == uses.size then graph.modify fun g => { g with uses := uses.push n }
    let key := (toJson (label n)).compress
    return if (uses.take i).any (fun m => label m == label n) then s!"{key}#{i}" else key
  let binder (n : Name) (t b : Expr) (bi : BinderInfo) : MetaM String := do
    let domain ← child t
    let body ← withLocalDecl n bi t fun x => child (b.instantiate1 x)
    pure s!"{domain} {body}"
  if let .mdata _ b := e then return ← child b
  let row ← if ← isProof e then pure "proof" else do
    match e with
    | .const n us => do pure s!"const {← reference n} {repr us}"
    | .sort u => do pure s!"sort {repr u}"
    | .lit l => do pure s!"lit {repr l}"
    | .fvar id => do pure s!"var {(← id.getDecl).index}"
    | .app f a => do pure s!"app {← child f} {← child a}"
    | .proj n i b => do pure s!"proj {← reference n} {i} {← child b}"
    | .lam n t b bi => do pure s!"lam {← binder n t b bi}"
    | .forallE n t b bi => do pure s!"forall {← binder n t b bi}"
    | .letE n t v b _ => do
      let ty ← child t
      let val ← child v
      let body ← withLetDecl n t v fun x => child (b.instantiate1 x)
      pure s!"let {ty} {val} {body}"
    | _ => throwError "unexpected open expression {e}"
  if let some i := (← graph.get).intern[row]? then
    graph.modify fun g => { g with ids := g.ids.insert e i }
    return i
  let i := (← graph.get).nodes.size
  graph.modify fun g => { g with
    ids := g.ids.insert e i
    intern := g.intern.insert row i
    nodes := g.nodes.push row }
  return i

private structure Entry where
  line : String
  uses : Array Name

private def entry (info : ConstantInfo) : MetaM Entry := do
  let graph ← IO.mkRef ({} : Graph)
  let readExpr := visit graph 8192
  let ty ← readExpr info.type
  let body ← match info with
    | .inductInfo d => do
      graph.modify fun g => { g with uses := g.uses ++ (d.all ++ d.ctors).toArray }
      pure s!"inductive {d.numParams} {d.ctors.map label}"
    | .ctorInfo d => do pure s!"constructor {d.cidx}"
    | .recInfo d => do
      graph.modify fun g => { g with uses := g.uses ++ d.all.toArray }
      pure s!"recursor {← d.rules.mapM fun r => readExpr r.rhs}"
    | .defnInfo d => do pure s!"def {← readExpr d.value}"
    | .opaqueInfo d => do pure s!"opaque {← readExpr d.value}"
    | .thmInfo _ => pure "theorem"
    | .axiomInfo _ => pure "axiom"
    | .quotInfo _ => throwError "unexpected quotient declaration"
  let g ← graph.get
  let data := (toJson (info.levelParams.map toString, ty, body, g.nodes)).compress
  return ⟨s!"{label info.name} {digest data}", g.uses⟩

private abbrev Cache := IO.Ref (NameMap Entry)

private def closure (cache : Cache) (fuel : Nat) (todo : List Name) (seen : NameMap Nat := {}) :
    MetaM (NameMap Nat) := do
  let n :: rest := todo | return seen
  let fuel + 1 := fuel | throwError "too many declaration dependencies"
  if seen.contains n then return ← closure cache fuel rest seen
  let seen := seen.insert n (Std.TreeMap.size seen)
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | throwError "unknown dependency {n}"
  let root := env.header.moduleNames[idx.toNat]!.getRoot
  if [`Init, `Lean, `Std, `Lake].contains root then return ← closure cache fuel rest seen
  let item ← match (← cache.get).find? n with
    | some item => pure item
    | none => do
      let item ← withCurrHeartbeats <| entry (← getConstInfo n)
      cache.modify (·.insert n item)
      pure item
  closure cache fuel (item.uses.toList ++ rest) seen

private def premiseHeads (n : Name) (fuel : Nat) (t : Expr) : MetaM (List String) := do
  let fuel + 1 := fuel | throwError "too many conjuncts"
  if t.isAppOfArity ``And 2 then
    return (← premiseHeads n fuel t.appFn!.appArg!) ++ (← premiseHeads n fuel t.appArg!)
  let some head := t.getAppFn.constName? | throwError "unsupported premise {n} : {t}"
  let key := if n.isAnonymous || n == `a || n.isInternal then "" else s!"{label n} : "
  return [key ++ head.toString]

private def premises (fuel : Nat) (e : Expr) : MetaM (List String) := do
  let fuel + 1 := fuel | throwError "too many nested premises"
  if e.isAppOfArity ``And 2 then
    return (← premises fuel e.appFn!.appArg!) ++ (← premises fuel e.appArg!)
  if e.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope e.appArg! fun _ body => premises fuel body
  let .forallE n t b bi := e | return []
  let more ← withLocalDecl n bi t fun x => premises fuel (b.instantiate1 x)
  unless ← isProp t do return more
  return (← premiseHeads n 8192 t) ++ more

private def statement (cache : Cache) (name : Name) : MetaM Json := do
  let some (.thmInfo thm) := (← getEnv).find? name | throwError "missing theorem {name}"
  let axs := (← collectAxioms name).toList.mergeSort Name.lt
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name}: unapproved axiom {ax}"
  let root ← entry (.thmInfo thm)
  let names ← closure cache 1000000 root.uses.toList
  let entries ← cache.get
  let edges (item : Entry) := (item.line, item.uses.map fun n => names.find? n)
  let lines := (Std.TreeMap.toList names).filterMap fun (n, i) =>
    (entries.find? n).map fun item => (i, edges item)
  let ordered := lines.mergeSort fun a b => a.1 ≤ b.1
  let env ← getEnv
  let modules := (Std.TreeMap.toList names).filterMap fun (n, _) => do
    guard (entries.contains n)
    return env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!.toString
  let signature := (← withCurrHeartbeats <| PrettyPrinter.ppSignature name).fmt.pretty 100
  return Json.mkObj [
    ("name", toJson name.toString),
    ("statement", toJson (signature.splitOn "\n")),
    ("premises", toJson (← withCurrHeartbeats <| premises 8192 thm.type)),
    ("axioms", toJson (axs.map toString)),
    ("modules", toJson modules.eraseDups.mergeSort),
    ("fingerprint", toJson (digest (toJson (edges root, ordered)).compress))]

def manifest (names : List String) : MetaM Json := do
  let cache ← IO.mkRef ({} : NameMap Entry)
  let rows ← names.mapM fun n => withCurrHeartbeats <| statement cache n.toName
  let index := (Std.TreeMap.toList (← cache.get)).map (·.2.line)
  return Json.mkObj [("theorems", .arr rows.toArray), ("definitions", toJson index.mergeSort)]

end PublishedStatements

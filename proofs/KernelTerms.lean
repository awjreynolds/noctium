import Lean

/-! Terms for kernel evaluation. `artifact_bytes` adds the bytes of a file as a literal, in parts
of 256 bytes, because the kernel refuses one long list. `kernel_copy` copies a definition with
another function in the place of one that the kernel reduces badly or not at all, and proves that
the copy is equal. -/
namespace KernelTerms

open Lean Elab Command

private abbrev Copies := NameMap (Option (Name × Name))

private def usesOf (value : Expr) (name : Name) : MetaM (Array Expr) := do
  let uses ← IO.mkRef #[]
  value.forEach fun e => do
    if e.isConstOf name && !(← uses.get).contains e then uses.modify (·.push e)
  uses.get

private def addCopy (info : DefinitionVal) (name equal : Name)
    (used : Array (Expr × Name × Name)) : MetaM Unit := do
  let types ← used.mapM fun (old, _) => return (`x, ← Meta.inferType old)
  let body ← Meta.withLocalDeclsDND types fun locals =>
    Meta.mkLambdaFVars locals (info.value.replace fun e =>
      (used.findIdx? (·.1 == e)).map (locals[·]!))
  let mut proof ← Meta.mkEqRefl body
  for (old, _, same) in used do
    proof ← Meta.mkCongr proof (mkConst same old.constLevels!)
  let levels := info.levelParams.map mkLevelParam
  addDecl <| .defnDecl { info with
    name, all := [name]
    value := body.beta (used.map fun (old, new, _) => mkConst new old.constLevels!) }
  addDecl <| .thmDecl {
    name := equal, levelParams := info.levelParams, value := proof
    type := ← Meta.mkEq (mkConst info.name levels) (mkConst name levels) }

private def copy (root : Name) : Nat → Name → StateRefT Copies MetaM (Option (Name × Name))
  | 0, name => throwError "{name} is nested too deeply"
  | depth + 1, name => do
    if let some known := (← get).find? name then return known
    let some (.defnInfo info) := (← getEnv).find? name | return none
    let mut used := #[]
    for constant in info.value.getUsedConstants do
      if let some pair ← copy root depth constant then
        used := used ++ (← usesOf info.value constant).map (·, pair)
    let made := if used.isEmpty then none else some (root ++ name, (root ++ name).str "equal")
    if let some (new, equal) := made then addCopy info new equal used
    modify (·.insert name made)
    return made

/-- `kernel_copy root of name using equal, ...` replaces the left constant of each equation by the
right one below `name`. It adds the copy `root.name` and the theorem `root.name.equal`. The
definitions after `keeping` stay as they are. A type that mentions one needs this. -/
elab "kernel_copy " root:ident " of " name:ident " using " equals:ident,+
    " keeping " kept:ident,+ : command => liftTermElabM do
    let mut copies : Copies := {}
    for name in kept.getElems do
      copies := copies.insert (← realizeGlobalConstNoOverload name) none
    for equal in equals.getElems do
      let equal ← realizeGlobalConstNoOverload equal
      let some (_, .const old _, .const new _) := (← getConstInfo equal).type.eq?
        | throwError "expected an equation of two constants"
      copies := copies.insert old (some (new, equal))
    let name ← realizeGlobalConstNoOverload name
    let (some _, _) ← (copy ((← getCurrNamespace) ++ root.getId) 1000 name).run copies
      | throwError "{name} uses no replaced constant"

private def bytesType : Expr := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
private def noBytes : Expr := mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)

private def bytesLiteral (bytes : List UInt8) : Expr :=
  bytes.foldr (fun byte rest => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``UInt8)
    (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit byte.toNat)) rest) noBytes

private def addBytes (name : Name) (bytes : List UInt8) : CoreM Unit := do
  let add (name : Name) (value : Expr) := addDecl <| .defnDecl {
    name, levelParams := [], type := bytesType, value, hints := .abbrev, safety := .safe }
  let mut whole := noBytes
  for i in (List.range ((bytes.length + 255) / 256)).reverse do
    let part := name.str s!"part{i}"
    add part (bytesLiteral ((bytes.drop (256 * i)).take 256))
    whole := mkApp3 (mkConst ``List.append [.zero]) (mkConst ``UInt8) (mkConst part) whole
  add name whole

elab "artifact_bytes " name:ident setting:str file:str : command => do
  let some directory ← IO.getEnv setting.getString
    | throwError "{setting.getString} must name the artifact directory"
  let bytes ← IO.FS.readBinFile (System.FilePath.mk directory / file.getString)
  liftCoreM <| addBytes ((← getCurrNamespace) ++ name.getId) bytes.data.toList

end KernelTerms

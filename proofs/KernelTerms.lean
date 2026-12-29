import Lean

/-! Terms for kernel evaluation. `artifact_bytes` adds the bytes of a file as a literal, in parts
of 256 bytes, because the kernel refuses one long list. `kernel_copy` copies a definition with another function
in the place of one that the kernel cannot reduce. -/
namespace KernelTerms

open Lean Elab Command

private abbrev Copies := NameMap (Option (Name × Name))

/-- Copy one definition over the copies of the definitions that it uses, and prove by congruence
that it equals the copy. A definition that does not reach the replaced constant has none. -/
private def copy (root : Name) : Nat → Name → StateRefT Copies MetaM (Option (Name × Name))
  | 0, name => throwError "{name} is nested too deeply"
  | depth + 1, name => do
    if let some known := (← get).find? name then return known
    let some (.defnInfo info) := (← getEnv).find? name | return none
    let mut olds := #[]
    let mut pairs := #[]
    for used in info.value.getUsedConstants do
      if let some pair ← copy root depth used then
        olds := olds.push used
        pairs := pairs.push pair
    let made ← if olds.isEmpty then pure none else do
      let types ← olds.mapM fun old => return (`x, (← getConstInfo old).type)
      let body ← Meta.withLocalDeclsDND types fun locals =>
        Meta.mkLambdaFVars locals (info.value.replace fun e => match e with
          | .const used _ => (olds.idxOf? used).map (locals[·]!)
          | _ => none)
      let mut proof ← Meta.mkEqRefl body
      for (_, equal) in pairs do proof ← Meta.mkCongr proof (mkConst equal)
      let result := (root ++ name, (root ++ name).str "equal")
      addDecl <| .defnDecl { info with
        name := result.1, value := body.beta (pairs.map (mkConst ·.1)), all := [result.1] }
      addDecl <| .thmDecl {
        name := result.2, levelParams := [], value := proof
        type := ← Meta.mkEq (mkConst name) (mkConst result.1) }
      pure (some result)
    modify (·.insert name made)
    return made

/-- `kernel_copy root of name using equal` replaces the left constant of `equal` by the right one
below `name`. It adds the copy `root.name` and the theorem `root.name.equal`. -/
elab "kernel_copy " root:ident " of " name:ident " using " equal:ident : command =>
  liftTermElabM do
    let equal ← realizeGlobalConstNoOverload equal
    let some (_, .const old _, .const new _) := (← getConstInfo equal).type.eq?
      | throwError "expected an equation of two constants"
    let name ← realizeGlobalConstNoOverload name
    let copies : Copies := ({} : Copies).insert old (some (new, equal))
    let (some _, _) ← (copy ((← getCurrNamespace) ++ root.getId) 1000 name).run copies
      | throwError "{name} does not use {old}"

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

elab "artifact_bytes " name:ident file:str : command => do
  let some directory ← IO.getEnv "EFFECT_CALL_ARTIFACTS"
    | throwError "EFFECT_CALL_ARTIFACTS must name the artifact directory"
  let bytes ← IO.FS.readBinFile (System.FilePath.mk directory / file.getString)
  liftCoreM <| addBytes ((← getCurrNamespace) ++ name.getId) bytes.data.toList

end KernelTerms

import proofs.ConfidentialTokenBurnFromSourceEncoding

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.MapUpdate

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open SourceEncoding (address entries encodeTree Encoder Tree)
open NativeEscrow (Entries)

variable {src : Tree} {dst : Entries} {f : Encoder} {addr : List Nat}
  {value : LedgerValue} {node : Node}

private theorem fresh {k : List Nat} {xs : Entries}
    (noneAt : xs.lookup k = none) (p : List Nat × Node → _root_.Bool) :
    (xs.filter p).lookup k = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair mem
  exact List.lookup_eq_none_iff.mp noneAt pair (List.mem_filter.mp mem).1

private theorem removed (xs : Entries) (k : List Nat) :
    (xs.filter (fun pair => !(pair.1 == k))).lookup k = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair mem
  apply bne_iff_ne.mpr
  have ne := (List.mem_filter.mp mem).2
  simp at ne
  exact Ne.symm ne

theorem erase (ok : entries f src = some dst) (k : List Nat) :
    entries f (src.filter fun pair => !(pair.1 == Value.bytes 32 k)) =
      some (dst.filter fun pair => !(pair.1 == k)) := by
  induction src generalizing dst with
  | nil => cases ok; rfl
  | cons pair rest ih =>
    obtain ⟨key,v⟩ := pair
    rw [entries] at ok
    obtain ⟨bs,h,restOk⟩ := Option.bind_eq_some_iff.mp ok
    have same : key = .bytes 32 bs := by
      unfold address at h
      split at h <;> try contradiction
      cases h
      rfl
    subst key
    obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp restOk
    obtain ⟨child,enc,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,sub,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,unique,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have noneAt : tail.lookup bs = none := by
      cases found : tail.lookup bs <;> simp [found,guard] at unique ⊢
    rw [List.filter_cons,List.filter_cons]
    have eq : (Value.bytes 32 bs == Value.bytes 32 k) = (bs == k) := rfl
    simp only [eq]
    split
    · rw [entries]
      simp only [address,Option.bind_eq_bind,Option.bind_some,valid,enc,ih sub,fresh noneAt,Option.isNone_none]
      rfl
    · exact ih sub

theorem update (ok : entries f src = some dst) (key : byteKey addr = Bool.true)
    (encoded : f value = some node) :
    entries f (updateAssoc (.bytes 32 addr) value src) = some (updateAssoc addr node dst) := by
  rw [updateAssoc,updateAssoc,entries]
  simp only [address,Option.bind_eq_bind,Option.bind_some,guard,key,encoded,erase ok,removed,Option.isNone_none,ite_true,Option.pure_def]

open ConfidentialTokenMintSupply MintTrace

/-- A successful two-key source write encodes to both nested updates,
including the source order of all untouched entries. -/
theorem tree_write {owner spender : List Nat} {children : Entries} {after : LedgerValue}
    (ok : entries (encodeTree f) src = some dst)
    (found : dst.lookup owner = some (.map children))
    (ow : byteKey owner = Bool.true) (sp : byteKey spender = Bool.true)
    (encoded : f value = some node)
    (written : (mint_semantics_helper% treeSet) (.map src)
      [.bytes 32 owner,.bytes 32 spender] value = some after) :
    encodeTree (encodeTree f) after = some (.map
      (updateAssoc owner (.map (updateAssoc spender node children)) dst)) := by
  change ((src.lookup (.bytes 32 owner)).bind fun child =>
    ((mint_semantics_helper% treeSet) child [.bytes 32 spender] value).bind fun changed =>
      some (.map (updateAssoc (.bytes 32 owner) changed src))) = some after at written
  obtain ⟨child,atOwner,written⟩ := Option.bind_eq_some_iff.mp written
  obtain ⟨n,childOk,atNode⟩ := SourceEncoding.present ok atOwner
  cases Option.some.inj (found.symm.trans atNode)
  cases child <;> try contradiction
  cases written
  apply SourceEncoding.tree_iff.mpr
  exact update ok ow (SourceEncoding.tree_iff.mpr
    (update (SourceEncoding.tree_iff.mp childOk) sp encoded))

private def nativeField (v : Value) : Option Scalar := do
  let .native n := v | none
  guard (n < Field.modulus)
  return scalar n

private theorem unpack (fields : List Scalar) :
    ((fields.map Fin.val).map Value.native).mapM nativeField = some fields := by
  induction fields with
  | nil => rfl
  | cons x xs ih =>
    have field : nativeField (.native x.val) = some x := by
      have back : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
      simp [nativeField,guard,x.isLt,back]
    rw [List.map_cons,List.map_cons,List.mapM_cons,field]
    simp only [Option.bind_eq_bind,Option.bind_some,ih,Option.pure_def]

theorem escrow_value {fields : List Scalar} (size : fields.length = 11) :
    SourceEncoding.escrow (.composite (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      ((fields.map Fin.val).map Value.native)) = some (.cell (.record .escrow fields)) := by
  have count : ((fields.map Fin.val).map Value.native).length =
      ConfidentialTokenMintImpactPlan.RecordKind.escrow.fields.length := by
    rw [List.length_map,List.length_map,size]
    rfl
  rw [SourceEncoding.escrow,record]
  simp only [count,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  change (((fields.map Fin.val).map Value.native).mapM nativeField).bind
    (fun values => some (Node.cell (.record .escrow values))) = _
  rw [unpack]
  rfl

theorem counter_value {n : Nat} (ok : n < 2^64) :
    SourceEncoding.epoch (.scalar (.uint (2^64-1) n)) = some (EpochInit.epochCell n) := by
  simp [SourceEncoding.epoch,Nat.le_sub_one_of_lt ok]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.MapUpdate

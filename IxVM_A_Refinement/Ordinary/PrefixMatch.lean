import IxVM_A_Refinement.Ordinary.OriginalPrefix

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W ixAddr kexprListEnum addrTy)

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 100000

theorem FlatValues.det {xs ys : List SV} {h : Heap F} {p : SV}
    (x : FlatValues h xs p) (y : FlatValues h ys p) : xs = ys := by
  induction x generalizing ys with
  | nil cell =>
    exact (Lib.rep_nil_of_load y (Lib.load_enum_cell cell)).symm
  | cons cell head _ ih =>
    obtain ⟨_, _, rfl, other, rest⟩ := Lib.rep_cons_of_load y (Lib.load_enum_cell cell)
    rw [ih rest]
    exact congrArg (fun u => u :: _) (Eq.trans head (Eq.symm other))

theorem Generated.prefix {calls : List (Call F)} {b : ByteAddr} {block flat off : SV}
    {entries : List SV} {endHeap : Heap F}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (only : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (generation : Generated calls b block flat off entries endHeap) :
    OriginalPrefix calls b endHeap ms.size entries := by
  obtain ⟨flatRep, _, _, _, base, after, inside, build⟩ := generation
  obtain ⟨xs, rep, front, aux, rfl, len, all, tail⟩ :=
    generatedPrefix unique hashed key read shape small only inside base build
  have same := FlatValues.det flatRep (FlatValues.mono after rep)
  exact ⟨front, aux, same, len, fun i v slot => OriginalAt.mono after (all i v slot), tail⟩

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

def indShape (ind : Ixon.Inductive) : Nat × List Nat :=
  (ind.indices.toNat, ind.ctors.toList.map (·.fields.toNat))

def recShape (r : Ixon.Recursor) : Nat × List Nat :=
  (r.indices.toNat, r.rules.toList.map (·.fields.toNat))

/-- The recursor for primary slot i targets precisely member i of the
same block, so its shape is computed from that member's actual constructors. -/
theorem originalShape {calls : List (Call F)} {b : ByteAddr} {h : Heap F}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {i : Nat} {item : SV} {r : Ixon.Recursor} {ind : Ixon.Inductive}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (atI : ms[i]? = some (.indc ind))
    (original : OriginalAt calls b h i item) (target : TargetShape calls h item r) :
    recShape r = indShape ind := by
  obtain ⟨ptr, params, us, a, rfl, repA, loc, hashedProj⟩ := original
  obtain ⟨a', expected, _, _, _, data, raw, projection, ip, parent, members, actual, eq, repB,
    hashedRead, addr, decoded, proj, hashedParent, blockKey, parse, muts, member, indices, sizes⟩ := target
  have same := (List.cons.inj (Value.tuple.inj eq)).1
  subst expected
  have sameAddr := Bytes.repAddressRef_inj U32.Goldilocks.compatible repA repB
  subst a'
  let p : Ixon.Constant := ⟨.iPrj ⟨i.toUInt64, ixAddr b⟩, #[], #[], #[], #[]⟩
  have wf : p.wireWF := Ingress.projConstant_wireWF_iPrj i.toUInt64 b
  have expectedHash : _root_.Address.blake3Pure raw = _root_.Address.blake3Pure (Ixon.serConstant p) :=
    addr.trans loc
  have eqProj := same_bytes unique hashedRead hashedProj expectedHash
  rw [eqProj] at decoded
  have record := Except.ok.inj (decoded.symm.trans (Ixon.Verify.deConstantExact_serConstant p wf))
  subst projection
  have projEq : ip = ⟨i.toUInt64, ixAddr b⟩ := Ixon.ConstantInfo.iPrj.inj proj.symm
  subst ip
  have eqBlock := same_bytes unique hashedParent hashed (blockKey.trans key.symm)
  subst data
  have ec := Except.ok.inj (parse.symm.trans read)
  subst parent
  have em := Ixon.ConstantInfo.muts.inj (muts.symm.trans shape)
  subst members
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have idI : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  change ms[i.toUInt64.toNat]? = some (.indc actual) at member
  rw [idI, atI] at member
  have eqInd := Ixon.MutConst.indc.inj (Option.some.inj member)
  subst actual
  exact Prod.ext indices sizes

end IxVM_A.Ordinary

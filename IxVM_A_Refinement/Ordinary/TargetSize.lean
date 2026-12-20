import IxVM_A_Refinement.Ordinary.SlotMetadata
import IxVM_A_Refinement.Ingress.TraceRecords

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

def TargetSize (calls : List (Call F)) (endHeap : Heap F) (entry : SV) (n : Nat) : Prop :=
  ∃ (a : ByteAddr) (expected aux args levels : SV)
      (bytes raw : ByteArray) (c : Ixon.Constant) (ip : Ixon.InductiveProj)
      (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive),
    entry = .tuple [expected, aux, args, levels] ∧ AddressRef endHeap a expected ∧
    Hashed calls raw ∧ _root_.Address.blake3Pure raw = Core.ixAddr a ∧
    Ixon.deConstantExact raw = .ok c ∧ c.info = .iPrj ip ∧
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ip.block ∧
    Ixon.deConstantExact bytes = .ok cb ∧ cb.info = .muts ms ∧
    ms[ip.idx.toNat]? = some (.indc ind) ∧ n = ind.ctors.size

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

theorem TargetSize.atRead {calls cs : List (Call F)} {h h' endHeap : Heap F}
    {expected aux args levels p v : SV} {n : Nat} (unique : ¬ HashConflict calls)
    (bounded : Bounded calls) (inside : ∀ cl ∈ cs, cl ∈ calls) (later : Heap.Extends h endHeap)
    (entry : TargetSize calls endHeap (.tuple [expected, aux, args, levels]) n)
    (read : ObsFn Obs.W "Ingress::get_ci" [expected] h p h' cs) (loaded : loadValue h' p = .ok v) :
    n < 72057594037927936 ∧
    ∃ nl ty np ni safe block idx,
      v = .construct Core.kciEnum "Induct" [nl, ty, np, ni, .field (n : F), safe, block, idx] := by
  obtain ⟨a, ptr, _, _, _, bytes, raw, c, ip, cb, ms, ind, eq, rep, hash, key, exactRaw,
    proj, hashBlock, owner, decoded, shape, slot, rfl⟩ := entry
  have ep := (List.cons.inj (Value.tuple.inj eq)).1
  subst ptr
  obtain ⟨_, _, _, load, _⟩ := Ingress.get_ci_verified_subcall read
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩ :=
    Obs.«Ingress::load_verified_constant».obs load
  have hv := Ingress.load_repAddressRef rep (Generic.Refinement.Stream.loadValue_extend later ld)
  rw [hv] at ld
  have earlier := Ingress.repAddressRef_of_load_digestV ld
  obtain ⟨_, data, projection, blobs, hashed, address, decode, _, _, _, facts⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono bounded inside) earlier read
  have same := same_bytes unique (Core.hashed_mono inside hashed) hash (address.trans key.symm)
  subst data
  have ec := Except.ok.inj (decode.symm.trans exactRaw)
  subst projection
  simp only [Ingress.GetCIRawResult, proj] at facts
  obtain ⟨_, data', cb', ms', ind', val, hs, loc, parse, _, info, mem, load', rawRep⟩ := facts
  have sameParent := same_bytes unique (Core.hashed_mono inside hs) hashBlock (loc.trans owner.symm)
  subst data'
  have sameBlock := Except.ok.inj (parse.symm.trans decoded)
  subst cb'
  have sameMembers := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  rw [Array.getElem?_toList, slot] at mem
  have sameInd := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have sameValue := Except.ok.inj (load'.symm.trans loaded)
  subst val
  obtain ⟨_, _, _, small, _, _, _, _, _, _, indicated, _⟩ := rawRep
  exact ⟨small, _, _, _, _, _, _, _, indicated⟩

end IxVM_A.Ordinary

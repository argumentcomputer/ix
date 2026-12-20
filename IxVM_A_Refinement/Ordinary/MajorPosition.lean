import IxVM_A_Refinement.Ordinary.CanonicalFields
import IxVM_A_Refinement.Ordinary.AddressProof

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 100000

/-- The type's major and the selected entry load the very same ordinary
projection. Its underlying member determines the recursor index count. -/
theorem majorIndex {calls cs : List (Call F)} {ty np nm nn ni expected aux args levels out : SV}
    {h m : Heap F} {raw bytes : ByteArray} {c cb : Ixon.Constant} {ip : Ixon.InductiveProj}
    {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    (unique : ¬ HashConflict calls) (bounded : Bounded calls)
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (seen : ObsFn Obs.W "KernelModeled::check_generated_major" [ty, np, nm, nn, ni, expected, aux, args, levels]
      h out m cs)
    (digest : DigestAt m expected raw)
    (hashed : Hashed calls raw) (decoded : Ixon.deConstantExact raw = .ok c) (shape : c.info = .iPrj ip)
    (hashedParent : Hashed calls bytes) (key : _root_.Address.blake3Pure bytes = ip.block)
    (parentRead : Ixon.deConstantExact bytes = .ok cb) (family : cb.info = .muts ms)
    (slot : ms[ip.idx.toNat]? = some (.indc ind)) :
    ni = .field (ind.indices.toNat : F) ∧
      ∃ a, AddressRef m a expected ∧ _root_.Address.blake3Pure raw = Core.ixAddr a := by
  match Obs.«KernelModeled::check_generated_major».obs seen with
  | .run (m_ojdazwmm := start) (ev_qayclaln := pins) (ev_lsutwlwt := same)
      (heq_fqzdfvrt := ok) (ev_bbmushaf := compare) (ev_fmalgkyh := lower)
      (sg_qdvzcjsr := branch) (he_aosuzxec := last) (hc_sgljalbe := children) .. =>
    rw [ok] at same
    have later : Heap.Extends start m := by
      rw [last]
      apply Heap.Extends.trans (same.heap_extends.trans (compare.heap_extends.trans lower.heap_extends))
      match branch with
      | .n0 (ev_xrmdenua := check) .. => exact check.heap_extends
      | .other (ev_nuczfsth := check) (he_cekgkvsa := eq) .. =>
        rw [eq]
        exact check.heap_extends
    match Obs.«KernelModeled::rec_major_pins».obs pins with
    | .run (cs155 := loads) (ev157 := read) (ld151 := load)
        (heq245 := equal) (ev270 := length) (ev324 := drop) (ev309 := index)
        (he359 := output) (ev399 := take) (ev385 := lowered) (he423 := finish)
        (hc424 := path) .. =>
      have sub : ∀ cl ∈ loads, cl ∈ calls := fun cl hit => inside cl (by rw [children, path]; simp [hit])
      obtain ⟨b, bytes', raw', c', ip', cb', ms', ind', _, _, digest', hash', decoded',
        shape', addr', hashBlock', key', read', fam', member', _, _, _, _, _, indexCount, _⟩ :=
        targetParent (RomBound.bounded_mono bounded sub) read load
      have selected := (List.cons.inj (Value.tuple.inj output)).1
      rw [selected] at same
      subst start
      have advance := read.heap_extends.trans <| length.heap_extends.trans <| drop.heap_extends.trans <|
        index.heap_extends.trans <| take.heap_extends.trans lowered.heap_extends
      have checked := DigestAt.mono advance digest'
      have eq := compared same later checked digest
      have sameBytes : raw' = raw := Classical.byContradiction fun ne =>
        unique ⟨_, _, Core.hashed_mono sub hash', hashed, ne, eq⟩
      subst raw'
      have sameC := Except.ok.inj (decoded'.symm.trans decoded)
      subst c'
      have sameIp := Ixon.ConstantInfo.iPrj.inj (shape'.symm.trans shape)
      subst ip'
      have equalParent : bytes' = bytes := Classical.byContradiction fun ne =>
        unique ⟨_, _, Core.hashed_mono sub hashBlock', hashedParent, ne, key'.trans (addr'.symm.trans key.symm)⟩
      subst bytes'
      have sameParent := Except.ok.inj (read'.symm.trans parentRead)
      subst cb'
      have sameRows := Ixon.ConstantInfo.muts.inj (fam'.symm.trans family)
      subst ms'
      have sameInd := Ixon.MutConst.indc.inj (Option.some.inj (member'.symm.trans slot))
      subst ind'
      obtain ⟨_, tail⟩ := comparedTail same
      obtain ⟨_, lhs, _⟩ := (tailLeft tail).base (Heap.Extends.refl _) checked
      obtain ⟨a, rhs, hash⟩ := (tailRight lhs tail).base later digest
      exact ⟨equal.symm.trans indexCount, a, Bytes.repAddressRef_heapMono₂ Core.addrTy later rhs, hash⟩

end IxVM_A.Ordinary

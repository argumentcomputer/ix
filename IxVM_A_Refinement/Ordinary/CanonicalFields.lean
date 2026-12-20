import IxVM_A_Refinement.Ordinary.RuleCoverage

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W ixAddr addrTy kciEnum kexprListEnum)

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 120000

/-- The checker generates one branch per constructor of the selected
class, then compares every stored rule at the same position and arity. -/
theorem canonical_fields {refs recur : List _root_.Address} {us : List Ixon.Univ}
    {sharing : List Ixon.Expr} {blobs : List (_root_.Address × ByteArray)}
    {rc flat slot block np nm nn lvls family own rules ty pty pnl pni elim off form out : SV}
    {h h' : Heap F} {calls cs : List (Call F)} {b : ByteAddr} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {idx : Nat} {ind : Ixon.Inductive} {bytes : ByteArray}
    {rs : List Ixon.RecursorRule}
    (unique : ¬ HashConflict calls) (bounded : Bounded calls)
    (hashed : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (member : ms[idx]? = some (.indc ind)) (small : idx < 72057594037927936)
    (size : ind.ctors.size < 72057594037927936)
    (raw : Ingress.RawRulesRep refs recur us sharing blobs h 0 rs rules)
    (base : AddressRef h b block) (inside : ∀ cl ∈ cs, cl ∈ calls)
    (seen : ObsFn W "KernelCheck::canonical_rules_at_pos"
      [rc, flat, slot, .field (ind.ctors.size : F), block, .field (idx : F), np, nm, nn, lvls,
       family, own, rules, ty, pty, pnl, pni, elim, off, form] h out h' cs) :
    rs.map (·.fields.toNat) = ind.ctors.toList.map (·.fields.toNat) := by
  match Obs.«KernelCheck::canonical_rules_at_pos».obs seen with
  | .run (cs432 := generated) (cs_qxhjvbns := checked) (m60 := typed) (m_uszksxrg := formed) (ev15 := select) (ev72 := build)
      (sg_xtajopni := branch) (ev236 := length) (ev271 := minors) (ev258 := count)
      (ev397 := offset) (ev434 := populate) (ev_fswvniux := compare) (hc671 := children) .. =>
    have extra : Heap.Extends typed formed := by
      cases branch with
      | n1_n1 _ _ evk _ _ hh _ => rw [hh]; exact evk.heap_extends
      | n1_other_n1 _ _ _ _ evk _ evw _ hh _ => rw [hh]; exact evk.heap_extends.trans evw.heap_extends
      | n1_other_other _ _ _ _ _ evk _ evw _ _ _ hh _ =>
        rw [hh]; exact evk.heap_extends.trans evw.heap_extends
      | other _ _ _ _ _ _ _ _ _ _ _ _ _ evk _ evrg _ evw _ _ eviz _ _ hh _ =>
        rw [hh]; exact evk.heap_extends.trans (evrg.heap_extends.trans (evw.heap_extends.trans eviz.heap_extends))
    have earlier := select.heap_extends.trans <| build.heap_extends.trans <| extra.trans <|
      length.heap_extends.trans <| minors.heap_extends.trans <| count.heap_extends.trans offset.heap_extends
    obtain ⟨bodies, card, rep⟩ :=
      populate_count bounded size ⟨_, rfl⟩ ind.ctors.size 0 (by omega)
        (fun cl (hit : cl ∈ generated) => inside cl (by rw [children]; simp [hit]))
        (Bytes.repAddressRef_heapMono₂ addrTy earlier base) (by simpa using populate)
    have ext := earlier.trans populate.heap_extends
    have pass := compare_fields unique bounded hashed owner read shape member small size rfl rs bodies 0
      (by omega) (Ingress.RawRulesRep.mono ext (fun _ hit => hit) raw) rep
      (Bytes.repAddressRef_heapMono₂ addrTy ext base)
      (fun cl (hit : cl ∈ checked) => inside cl (by rw [children]; simp [hit])) (by simpa using compare)
    simpa using pass

end IxVM_A.Ordinary

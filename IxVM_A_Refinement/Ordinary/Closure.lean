import Ix.IxVM_A.Consistency.StatementRel
import IxVM_A_Refinement.Ordinary.FamilyRefs
import IxVM_A_Refinement.Claim.ClaimSeam

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core
open private IxVM.Refinement.Claim.rankOfRecs
  IxVM.Refinement.Claim.rankOfRecs_le_of_mem IxVM.Refinement.Claim.exists_rec_eq_rankOfRecs
  from IxVM_A_Refinement.Claim.ClaimSeam

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000

variable {calls : List (Call F)} {binding target : _root_.Address}
    {t : Ix.Kernel.RoleTable} {env : Ixon.Env} {seeds : List _root_.Address}

private theorem ranksBounded (rs : List (Claim.WalkedRec calls binding t)) :
    ∃ cap, ∀ r ∈ rs, r.depth < cap := by
  induction rs with
  | nil => exact ⟨0, by simp⟩
  | cons r rs ih =>
    obtain ⟨n, bound⟩ := ih
    refine ⟨max n (r.depth + 1), ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    have := bound x later
    omega

/-- Extend the checked region in the same store without assuming an
order between the original walk and a second recursive walk. If they
overlap, the new walk supplies the ranks throughout the overlap. -/
theorem Reached.extend (reached : Reached calls t binding target)
    (walked : Claim.WalkedClaim calls t env seeds)
    (same : env.roleBinding.map (·.address) = some binding) :
    Claim.WalkedClaim calls t env (target :: seeds) := by
  obtain ⟨b, admitted, table, valid, blobs, records, region, rank, included, next, checked⟩ := walked
  have eq : b = binding := by
    obtain ⟨rb, found, address, _⟩ := admitted
    rw [found, Option.map_some, address] at same
    exact Option.some.inj same
  subst b
  obtain ⟨rs, start, closed⟩ := reached
  obtain ⟨cap, bound⟩ := ranksBounded rs
  have atRow : ∀ r ∈ rs, Ix.Cert.recordAt env r.addr = some r.c := by
    intro r _
    obtain ⟨lc, get, _, cached⟩ := records _ _ r.hhashed r.hsz r.hde r.hdeExact
    rw [r.hblake] at get
    rw [Ix.Cert.recordAt, get, Option.bind_some, cached]
  let joined := fun a => a ∈ rs.map (·.addr) ∨ region a
  let height := fun a => if a ∈ rs.map (·.addr) then IxVM.Refinement.Claim.rankOfRecs rs a else cap + rank a
  refine ⟨binding, admitted, table, valid, blobs, records, joined, height, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact .inl start
    · exact .inr (included _ mem)
  · intro a b seen step
    by_cases fromNew : a ∈ rs.map (·.addr)
    · obtain ⟨c, lookup, edge⟩ := step
      obtain ⟨row, inRows, k, d⟩ := IxVM.Refinement.Claim.exists_rec_eq_rankOfRecs fromNew
      have stored := atRow row inRows
      rw [k, lookup] at stored
      have hc := Option.some.inj stored
      obtain ⟨owner, refs⟩ := closed row inRows
      rw [k, ← hc] at owner
      rw [← hc] at refs
      have child : ∃ row' ∈ rs, row'.addr = b ∧ row'.depth < row.depth := by
        rcases edge with ⟨rfl, ne⟩ | ⟨i, used, ref⟩
        · exact owner ne
        · exact refs i used b ref
      obtain ⟨row', later, key, smaller⟩ := child
      have mem : b ∈ rs.map (·.addr) := List.mem_map.mpr ⟨row', later, key⟩
      have le := IxVM.Refinement.Claim.rankOfRecs_le_of_mem later
      rw [key] at le
      refine ⟨.inl mem, ?_⟩
      simp only [height, fromNew, mem, ↓reduceIte]
      omega
    · obtain ⟨seen', smaller⟩ := next a b (seen.resolve_left fromNew) step
      refine ⟨.inr seen', ?_⟩
      simp only [height, fromNew, ↓reduceIte]
      split
      · rename_i yes
        obtain ⟨row, mem, _, same⟩ := IxVM.Refinement.Claim.exists_rec_eq_rankOfRecs yes
        have := bound row mem
        omega
      · omega
  · intro a seen
    rcases seen with fresh | old
    · obtain ⟨row, mem, rfl⟩ := List.mem_map.mp fresh
      exact ⟨row.c, atRow row mem, row.hchecked⟩
    · exact checked a old


theorem fromHash {raw : ByteArray} {c : Ixon.Constant}
    (walked : Claim.WalkedClaim calls t env seeds) (hash : Hashed calls raw)
    (digest : _root_.Address.blake3Pure raw = target) (small : raw.size < 4294967296)
    (decoded : Ixon.deConstant raw = .ok c) (exactBytes : Ixon.deConstantExact raw = .ok c) :
    recordOf env target = some c ∧ target ∈ env.consts.keys := by
  obtain ⟨_, _, _, _, _, all, _⟩ := walked
  obtain ⟨lc, get, bytes, _⟩ := all _ _ hash small decoded exactBytes
  rw [digest] at get
  constructor
  · rw [recordOf, get, Option.bind_some, bytes, exactBytes]; rfl
  · apply Std.HashMap.mem_keys.mpr
    rw [Std.HashMap.get?_eq_getElem?] at get
    exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [get]; rfl)

theorem Reached.stored (reach : Reached calls t binding target)
    (walked : Claim.WalkedClaim calls t env seeds) : target ∈ env.consts.keys := by
  obtain ⟨_, mem, _⟩ := reach
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp mem
  exact (fromHash walked row.hhashed row.hblake row.hsz row.hde row.hdeExact).2

private theorem collectReached (walked : Claim.WalkedClaim calls t env seeds)
    (same : env.roleBinding.map (·.address) = some binding) (keys : List _root_.Address) :
    ∃ extra, Claim.WalkedClaim calls t env (extra ++ seeds) ∧
      ∀ x, x ∈ extra ↔ x ∈ keys ∧ Reached calls t binding x := by
  induction keys with
  | nil => exact ⟨[], walked, by simp⟩
  | cons a keys ih =>
    obtain ⟨extra, expanded, eq⟩ := ih
    by_cases yes : Reached calls t binding a
    · refine ⟨a :: extra, yes.extend expanded same, ?_⟩
      intro x
      rw [List.mem_cons, List.mem_cons, eq]
      by_cases hx : x = a <;> simp [hx, yes]
    · refine ⟨extra, expanded, ?_⟩
      intro x
      rw [List.mem_cons, eq]
      by_cases hx : x = a <;> simp [hx, yes]

/-- All recursive checks in the trace can be included in one finite
walk over the original store. Every new edge decreases a common rank. -/
theorem saturate (walked : Claim.WalkedClaim calls t env seeds)
    (same : env.roleBinding.map (·.address) = some binding) :
    ∃ extra, Claim.WalkedClaim calls t env (extra ++ seeds) ∧
      ∀ x, x ∈ extra ↔ Reached calls t binding x := by
  obtain ⟨extra, more, members⟩ := collectReached walked same env.consts.keys
  exact ⟨extra, more, fun x => (members x).trans
    ⟨fun h => h.2, fun h => ⟨h.stored walked, h⟩⟩⟩

/-- Every ordinary family uses the same extended walk. References within
its own block are authenticated projections of that block. -/
def FamilyClosure (calls : List (Call F)) (d : Digest) : Prop :=
  FamilyRefs calls d ∧
  (¬ HashConflict calls → ∀ t env seeds binding,
    Claim.WalkedClaim calls t env seeds → env.roleBinding.map (·.address) = some binding →
    ∃ extra, Claim.WalkedClaim calls t env (extra ++ seeds) ∧
      ∀ rc block h lim, Claim.RCFullRep t binding lim h rc →
        (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
        ∃ locator mid after b a c,
          Observed "KernelModeled::family_locator" [block] h locator mid ∧
          AddressRef mid b locator ∧ AddressRef h a block ∧
          CheckedRecord calls block locator b a after ∧ recordOf env (ixAddr b) = some c ∧
          ∀ i ∈ BaseSeams.usedRefIdxs c, ∀ child, c.refs[i]? = some child →
            ∃ dep, recordOf env child = some dep ∧ (LocalMember dep (ixAddr a) ∨ child ∈ extra))

theorem familyClosure_source : SourceSoundBounded FamilyClosure := by
  intro d value heap calls run bound
  have facts := familyRefs_source d value heap calls run bound
  refine ⟨facts, ?_⟩
  intro unique t env seeds binding walked same
  obtain ⟨extra, all, inside⟩ := saturate walked same
  refine ⟨extra, all, ?_⟩
  intro rc block h lim full selected
  obtain ⟨locator, mid, after, _, _, _, b, a, hint, loc, ptr, _, _, _,
    ⟨bytes, c, hashed, digest, small, decoded, exactBytes, trace, used⟩, linked⟩ :=
    facts.2 rc block h selected
  obtain ⟨checked, children⟩ := linked unique
  refine ⟨locator, mid, after, b, a, c, hint, loc, ptr, checked,
    (fromHash walked hashed digest small decoded exactBytes).1, ?_⟩
  intro i hit child ref
  obtain ⟨raw, dep, hash, addr, decodedChild, action⟩ :=
    (children bytes c hashed digest exactBytes).2 t binding lim full i hit child ref
  obtain ⟨_, _, _, _, raw', _, _, _, _, hash', addr', size, read, exactRead, _⟩ :=
    used i hit child ref
  have eq : raw' = raw := Classical.byContradiction fun ne =>
    unique ⟨_, _, hash', hash, ne, addr'.trans addr.symm⟩
  subst raw'
  cases Except.ok.inj (exactRead.symm.trans decodedChild)
  exact ⟨_, (fromHash walked hash addr size read exactRead).1,
    action.imp_right (inside child).mpr⟩

theorem familyClosure_circuit : CircuitSound FamilyClosure :=
  circuitSound_of_bounded circuitToSource familyClosure_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.familyClosure_circuit [propext, Classical.choice, Quot.sound]

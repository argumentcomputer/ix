import IxVM_A_Refinement.Ordinary.Closure
import IxVM_A_Refinement.Claim.TopWalkCheck

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 100000

variable {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {binding origin child : _root_.Address}
    {env : Ixon.Env} {seeds : List _root_.Address} {rc block : SV} {h : Heap F} {lim : Option Nat}

private theorem clearLim {m : Heap F} {clean : SV}
    (context : Claim.RCLimRep t binding lim h rc)
    (strip : Observed "KernelRoles::role_ctx_without_axioms" [rc] h clean m) :
    clean = rc := by
  obtain ⟨_, _, ⟨_, _, _, ld⟩ | ⟨_, ld⟩⟩ := context.cases
  all_goals
    obtain ⟨_, seen⟩ := strip
    cases Obs.«KernelRoles::role_ctx_without_axioms».obs seen <;> first
      | assumption
      | rename_i last; simp_all

def AtLimit (calls : List (Call F)) (t : Ix.Kernel.RoleTable) (binding : _root_.Address)
    (lim : Option Nat) (child : _root_.Address) : Prop :=
  ∃ rs : List (Claim.TopRec calls binding t lim), child ∈ rs.map (·.addr) ∧ Claim.TopRecsClosed rs

theorem CheckedRef.atLimit (context : Claim.RCLimRep t binding lim h rc)
    (store : Claim.WalkedClaim calls t env seeds)
    (edge : CheckedRef calls rc block h origin child) :
    Claim.RefAllowedIn calls t binding lim child ∧
    ∃ dep, recordOf env child = some dep ∧
      (LocalMember dep origin ∨ Claim.CoveredAt t lim child ∨ AtLimit calls t binding lim child) := by
  obtain ⟨_, _, _, _, raw, c, ext, ha, ⟨_, permit, sub⟩,
    hash, id, small, dec, read, action⟩ := edge
  refine ⟨⟨_, _, _, _, _, _, context.mono ext, ha, permit, sub⟩,
    c, (fromHash store hash id small dec read).1, ?_⟩
  have current := context.mono (ext.trans permit.heap_extends)
  have addr := BaseSeams.addr_mono permit.heap_extends ha
  rcases action with ⟨here, _⟩ | ⟨_, _, _, lift, ⟨_, cov⟩, ne⟩ |
    ⟨_, _, _, _, _, _, lift, ⟨_, cov⟩, ⟨_, ctx⟩, ⟨_, recursed, inside⟩, target, _⟩
  · exact .inl here
  · have covered := (Claim.walk_covered_lim_spec (current.mono lift)
      (BaseSeams.addr_mono lift addr) cov).2
    exact .inr (.inl (covered.resolve_left ne))
  · have passed := lift.trans cov.heap_extends
    obtain ⟨more, walk⟩ := Claim.walk_ctx_lim_spec (current.mono passed)
      (BaseSeams.addr_mono passed addr) ctx
    rcases walk with rfl | ⟨covered, _⟩
    · obtain ⟨_, rs, member, closed, _⟩ :=
        Claim.run_check_transitive_lim_spec (current.mono (passed.trans more)) target recursed
      refine .inr (.inr ⟨rs.map (Claim.TopRec.mono inside), ?_, closed.mono inside⟩)
      rwa [Claim.map_addr_topRec_mono]
    · exact .inr (.inl covered)


theorem CheckedRefIn.atLimit (context : Claim.RCLimRep t binding lim h rc)
    (store : Claim.WalkedClaim calls t env seeds)
    (edge : CheckedRefIn calls rc block h origin child) :
    Claim.RefAllowedIn calls t binding lim child ∧
    ∃ dep, recordOf env child = some dep ∧
      (LocalMemberGetCI calls dep origin child ∨ Claim.CoveredAt t lim child ∨
        AtLimit calls t binding lim child) := by
  obtain ⟨_, _, _, _, raw, c, ext, ha, ⟨_, permit, sub⟩,
    hash, id, small, dec, read, action⟩ := edge
  refine ⟨⟨_, _, _, _, _, _, context.mono ext, ha, permit, sub⟩,
    c, (fromHash store hash id small dec read).1, ?_⟩
  have current := context.mono (ext.trans permit.heap_extends)
  have addr := BaseSeams.addr_mono permit.heap_extends ha
  rcases action with here | ⟨_, _, _, lift, ⟨_, cov⟩, ne⟩ |
    ⟨_, _, _, _, _, _, lift, ⟨_, cov⟩, ⟨_, ctx⟩, ⟨_, recursed, inside⟩, target, _⟩
  · exact .inl here
  · have covered := (Claim.walk_covered_lim_spec (current.mono lift)
      (BaseSeams.addr_mono lift addr) cov).2
    exact .inr (.inl (covered.resolve_left ne))
  · have passed := lift.trans cov.heap_extends
    obtain ⟨more, walk⟩ := Claim.walk_ctx_lim_spec (current.mono passed)
      (BaseSeams.addr_mono passed addr) ctx
    rcases walk with rfl | ⟨covered, _⟩
    · obtain ⟨_, rs, member, closed, _⟩ :=
        Claim.run_check_transitive_lim_spec (current.mono (passed.trans more)) target recursed
      refine .inr (.inr ⟨rs.map (Claim.TopRec.mono inside), ?_, closed.mono inside⟩)
      rwa [Claim.map_addr_topRec_mono]
    · exact .inr (.inl covered)


private theorem allWalks (keys : List _root_.Address) :
    ∃ rs : List (Claim.TopRec calls binding t lim), Claim.TopRecsClosed rs ∧
      ∀ x ∈ keys, AtLimit calls t binding lim x → x ∈ rs.map (·.addr) := by
  induction keys with
  | nil => exact ⟨[], (fun _ mem => nomatch mem), by simp⟩
  | cons a keys ih =>
    obtain ⟨rs, closed, later⟩ := ih
    by_cases yes : AtLimit calls t binding lim a
    · obtain ⟨prefixRows, first, checked⟩ := yes
      refine ⟨prefixRows ++ rs, checked.append closed, ?_⟩
      intro x mem reached
      rw [List.map_append]
      rcases List.mem_cons.mp mem with rfl | tail
      · exact List.mem_append_left _ first
      · exact List.mem_append_right _ (later x tail reached)
    · refine ⟨rs, closed, ?_⟩
      intro x mem reached
      rcases List.mem_cons.mp mem with rfl | tail
      · contradiction
      · exact later x tail reached

/-- At a fixed role limit, all requested dependency walks can be composed.
Only projections of the current block (each carrying its `Ingress::get_ci` call
inside `calls`) and records explicitly covered by the role table may be absent
from the recursive walk. -/
def LimitedFamilies (calls : List (Call F)) (d : Digest) : Prop :=
  FamilyRefs calls d ∧ (¬ HashConflict calls →
    ∀ t env seeds, Claim.WalkedClaim calls t env seeds → ∀ binding lim,
    ∃ rs : List (Claim.TopRec calls binding t lim), Claim.TopRecsClosed rs ∧
    (∀ row ∈ rs, recordOf env row.addr = some row.c) ∧
    ∀ rc block h, Claim.RCLimRep t binding lim h rc →
      (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
      ∃ locator mid after b a c,
        Observed "KernelModeled::family_locator" [block] h locator mid ∧
        AddressRef mid b locator ∧ AddressRef h a block ∧
        CheckedRecord calls block locator b a after ∧ recordOf env (ixAddr b) = some c ∧
        SafetyTrace calls rc h c ∧
        ∀ i ∈ BaseSeams.usedRefIdxs c, ∀ x, c.refs[i]? = some x →
          Claim.RefAllowedIn calls t binding lim x ∧
          ∃ child, recordOf env x = some child ∧
            (LocalMemberGetCI calls child (ixAddr a) x ∨ Claim.CoveredAt t lim x ∨
              x ∈ rs.map (·.addr)))

theorem limitedFamilies_source : SourceSoundBounded LimitedFamilies := by
  intro d value heap calls run bound
  have facts := familyRefs_source d value heap calls run bound
  refine ⟨facts, ?_⟩
  intro unique t env seeds store binding lim
  obtain ⟨rs, closed, all⟩ := allWalks (calls := calls) (binding := binding) (t := t)
    (lim := lim) env.consts.keys
  refine ⟨rs, closed, ?_, ?_⟩
  · intro r _
    exact (fromHash store r.hhashed r.hblake r.hsz r.hde r.hdeExact).1
  intro rc block h context selected
  obtain ⟨out, after, cs, obsRun, sub⟩ := run.call_observed selected
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out after cs at obsRun
  obtain ⟨a, base⟩ := blockAddress bound sub obsRun
  match Obs.«KernelModeled::check_modeled_block».obs obsRun with
  | .run (v_duavfotk := locator) (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    obtain ⟨rawLoc, ldLoc⟩ := locator_load hint
    obtain ⟨_, _, _, _, extLoc, readLoc, _⟩ := locator_read check
    obtain ⟨_, _, _, _, _, _, _, _, _, pinsLoc, _⟩ :=
      Ingress.load_verified_constant_spec (Generic.Refinement.Stream.loadValue_extend extLoc ldLoc) readLoc
    have pointer := Ingress.repAddressRef_of_load_digestV (locator_digest hint ldLoc pinsLoc)
    have rows := siblings bound (fun cl hc => sub cl (by rw [parts]; simp [hc])) pointer
      (Bytes.repAddressRef_heapMono₂ addrTy hint.heap_extends base) check
    match Obs.«KernelModeled::check_family».obs check with
    | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (ev_spdgszmw := strip)
        (ev_txlftlfq := refs) (hc1474 := children) .. =>
      have through := check.call_heap_bounds
        (cl := ⟨"KernelModeled::check_family_refs", [clean, block, locator], start⟩)
        (by rw [children]; simp)
      have extendsTo : Heap.Extends h start := hint.heap_extends.trans through.1
      have usedRC := readChildren (calls := calls)
        ⟨a, Bytes.repAddressRef_heapMono₂ addrTy extendsTo base, rfl⟩
        ⟨_, Bytes.repAddressRef_heapMono₂ addrTy through.1 pointer, rfl⟩
        (fun cl mem => sub cl (by rw [parts, children]; simp [mem])) refs
      obtain ⟨bytes, c, hashed, digest, small, decoded, exactBytes, trace, _⟩ := usedRC
      obtain ⟨bytes', c', hashed', digest', small', decoded', exactBytes', usedIn⟩ :=
        check_family_refs_checkedIn (calls := calls)
          ⟨a, Bytes.repAddressRef_heapMono₂ addrTy extendsTo base, rfl⟩
          ⟨_, Bytes.repAddressRef_heapMono₂ addrTy through.1 pointer, rfl⟩
          (fun cl mem => sub cl (by rw [parts, children]; simp [mem])) refs
      have hbytesEq : bytes' = bytes := Classical.byContradiction fun ne =>
        unique ⟨_, _, hashed', hashed, ne, digest'.trans digest.symm⟩
      subst hbytesEq
      cases Except.ok.inj (exactBytes'.symm.trans exactBytes)
      have eq := clearLim (context.mono hint.heap_extends) ⟨_, strip⟩
      subst clean
      obtain ⟨_, _, _, _, _, extTrace, details⟩ := trace
      refine ⟨locator, _, _, _, a, c, ⟨_, hint⟩, pointer, base, rows.checked unique,
        (fromHash store hashed digest small decoded exactBytes).1,
        ⟨_, _, _, _, _, extendsTo.trans extTrace, details⟩, ?_⟩
      intro i hit x lookup
      have edge := usedIn i hit x lookup
      obtain ⟨allowed, dep, stored, action⟩ := edge.atLimit (context.mono extendsTo) store
      refine ⟨allowed, dep, stored, action.imp_right (Or.imp_right (all x ?_))⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hash, id, size, read, exactRead, _⟩ := edge
      exact (fromHash store hash id size read exactRead).2

theorem limitedFamilies_circuit : CircuitSound LimitedFamilies :=
  circuitSound_of_bounded circuitToSource limitedFamilies_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.limitedFamilies_circuit [propext, Classical.choice, Quot.sound]

import IxVM_A_Refinement.Ordinary.Local
import IxVM_A_Refinement.Core.CallHeaps

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000

/-- A role context with an empty axiom table survives clearing unchanged. -/
private theorem clearFull {h m : Heap F} {rc clean : SV}
    {t : Ix.Kernel.RoleTable} {b : _root_.Address} {lim : Nat}
    (full : Claim.RCFullRep t b lim h rc)
    (strip : Observed "KernelRoles::role_ctx_without_axioms" [rc] h clean m) :
    clean = rc := by
  obtain ⟨_, _, loaded, _⟩ := full
  obtain ⟨_, seen⟩ := strip
  match Obs.«KernelRoles::role_ctx_without_axioms».obs seen with
  | .Mk_Nil _ _ _ hr _ _ => exact hr
  | .Mk_Node _ _ _ _ _ _ _ ld .. | .Assumed_Nil _ ld ..
  | .Assumed_Node _ _ _ _ _ _ ld .. | .MkEval _ _ _ _ ld .. | .AssumedEval _ _ _ ld .. =>
    rw [loaded] at ld
    simp at ld

def UsedChildren (calls : List (Call F)) (rc block : SV) (h : Heap F)
    (origin : _root_.Address) (c : Ixon.Constant) : Prop :=
  ∀ i ∈ BaseSeams.usedRefIdxs c, ∀ child, c.refs[i]? = some child →
    CheckedRef calls rc block h origin child

/-- The safety guard consumes the same references and index set as the walk. -/
def SafetyTrace (calls : List (Call F)) (rc : SV) (h : Heap F) (c : Ixon.Constant) : Prop :=
  ∃ m rp used v after,
    Heap.Extends h m ∧ c.refs.toList.length < 8589934592 ∧
    RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem m c.refs.toList rp ∧
    Claim.RepSortedIdx m (BaseSeams.usedRefIdxs c) used ∧
    Inside calls "KernelModeled::assert_inner_refs_safe" [rc, rp, used] m v after

def ReadChildren (calls : List (Call F)) (rc block : SV) (h : Heap F)
    (origin address : _root_.Address) : Prop :=
  ∃ raw c, Hashed calls raw ∧ _root_.Address.blake3Pure raw = address ∧
    raw.size < 4294967296 ∧ Ixon.deConstant raw = .ok c ∧
    Ixon.deConstantExact raw = .ok c ∧ SafetyTrace calls rc h c ∧ UsedChildren calls rc block h origin c

theorem readChildren {calls cs : List (Call F)} {rc block locator out : SV}
    {h m : Heap F} {origin address : _root_.Address}
    (base : BaseSeams.addr h block origin) (loc : BaseSeams.addr h locator address)
    (sub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::check_family_refs" [rc, block, locator] h out m cs) :
    ReadChildren calls rc block h origin address := by
  match Obs.«KernelModeled::check_family_refs».obs ev with
  | .run (m_ykagbojo := hm) (x_refs := rp) (ev_crkizsgj := read) (ev_hrjqjhbj := idxs)
      (ev_cibsergi := safe) (ev_gpjwpkhv := walk) (hc_sgljalbe := parts) .. =>
    obtain ⟨ext, bytes, c, small, hashed, digest, unpacked, exactBytes, rep, _⟩ :=
      Claim.load_verified_constant_de loc read
    obtain ⟨next, sorted⟩ := Claim.const_idxs_of_spec rep idxs
    have order := next.trans safe.heap_extends
    have refs : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem hm
        c.refs.toList rp := by
      obtain ⟨_, _, _, _, _, eq, _, _, hrefs, _, _⟩ := rep
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at eq
      rcases eq with ⟨_, _, e, _, _⟩
      rw [← e] at hrefs
      exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ next hrefs
    have span := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound bytes c exactBytes
    have bound : 0 + c.refs.toList.length < 8589934592 := by
      have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
      rw [Array.length_toList]; omega
    refine ⟨bytes, c, Core.hashed_mono (fun cl mem => sub cl (by rw [parts]; simp [mem])) hashed,
      digest, small, unpacked, exactBytes, ⟨_, _, _, _, _, ext.trans next, by omega, refs,
      sorted, _, safe, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩, ?_⟩
    intro i used child atI
    obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp atI
    have visited := usedRefs (calls := calls) c.refs.toList 0 bound
      (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ safe.heap_extends refs)
      (sorted.mono safe.heap_extends) walk (fun cl mem => sub cl (by rw [parts]; simp [mem]))
      i (by simpa using hi) (by simpa using used)
    rw [Array.getElem_toList, eq] at visited
    obtain ⟨_, _, lift, addr, action⟩ := visited
    exact Visited.checked base ⟨_, _, (ext.trans order).trans lift, addr, action⟩

/-- The same locator, block and slot sequence witness both the generated
recursor checks and the walk on the recursor record's used references. -/
def FamilyRefs (calls : List (Call F)) (d : Digest) : Prop :=
  OrdinaryFamilies calls d ∧
  ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after clean changed start b a,
      Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid b locator ∧ AddressRef h a block ∧
      SiblingRows calls block locator b a after ∧
      Observed "KernelRoles::role_ctx_without_axioms" [rc] mid clean changed ∧
      Heap.Extends h start ∧
      ReadChildren calls clean block start (ixAddr a) (ixAddr b) ∧
      (¬ HashConflict calls →
        CheckedRecord calls block locator b a after ∧
        ∀ raw c, Hashed calls raw → _root_.Address.blake3Pure raw = ixAddr b →
          Ixon.deConstantExact raw = .ok c →
          UsedChildren calls clean block start (ixAddr a) c ∧
          ∀ t binding lim, Claim.RCFullRep t binding lim h rc →
          ∀ i ∈ BaseSeams.usedRefIdxs c, ∀ child, c.refs[i]? = some child →
            ∃ bytes dep, Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = child ∧
              Ixon.deConstantExact bytes = .ok dep ∧
              (LocalMember dep (ixAddr a) ∨ Reached calls t binding child))

theorem familyRefs_source : SourceSoundBounded FamilyRefs := by
  intro d value heap calls observed bound
  refine ⟨ordinaryFamilies_source d value heap calls observed bound, ?_⟩
  intro rc block h member
  obtain ⟨out, after, cs, run, sub⟩ := observed.call_observed member
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out after cs at run
  obtain ⟨a, base⟩ := blockAddress bound sub run
  match Obs.«KernelModeled::check_modeled_block».obs run with
  | .run (v_duavfotk := locator) (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    obtain ⟨raw, ld⟩ := locator_load hint
    obtain ⟨_, _, _, _, ext, read, _⟩ := locator_read check
    obtain ⟨bytes, _, _, _, _, _, _, _, _, pins, _⟩ :=
      Ingress.load_verified_constant_spec (Generic.Refinement.Stream.loadValue_extend ext ld) read
    have pointer := Ingress.repAddressRef_of_load_digestV (locator_digest hint ld pins)
    have rows := siblings bound (fun cl hc => sub cl (by rw [parts]; simp [hc])) pointer
      (Bytes.repAddressRef_heapMono₂ addrTy hint.heap_extends base) check
    match Obs.«KernelModeled::check_family».obs check with
    | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (ev_spdgszmw := strip)
        (ev_txlftlfq := refs) (hc1474 := children) .. =>
      have through := check.call_heap_bounds
        (cl := ⟨"KernelModeled::check_family_refs", [clean, block, locator], start⟩)
        (by rw [children]; simp)
      have extendsTo : Heap.Extends h start := hint.heap_extends.trans through.1
      have used := readChildren (calls := calls)
        ⟨a, Bytes.repAddressRef_heapMono₂ addrTy extendsTo base, rfl⟩
        ⟨_, Bytes.repAddressRef_heapMono₂ addrTy through.1 pointer, rfl⟩
        (fun cl mem => sub cl (by rw [parts, children]; simp [mem])) refs
      refine ⟨locator, _, _, clean, _, start, _, a, ⟨_, hint⟩, pointer, base,
        rows, ⟨_, strip⟩, extendsTo, used, fun ok => ⟨rows.checked ok, ?_⟩⟩
      obtain ⟨raw', _, hash', digest', _, _, read', _, allRefs⟩ := used
      intro bs c hash digest decoded
      have eq : raw' = bs := Classical.byContradiction fun ne =>
        ok ⟨_, _, hash', hash, ne, digest'.trans digest.symm⟩
      subst bs
      cases Except.ok.inj (read'.symm.trans decoded)
      refine ⟨allRefs, ?_⟩
      intro t binding lim full i idx child get
      have current := clearFull (full.mono hint.heap_extends) ⟨_, strip⟩
      have good := full.mono extendsTo
      rw [← current] at good
      exact (allRefs i idx child get).full good

theorem familyRefs_circuit : CircuitSound FamilyRefs :=
  circuitSound_of_bounded circuitToSource familyRefs_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.familyRefs_circuit [propext, Classical.choice, Quot.sound]

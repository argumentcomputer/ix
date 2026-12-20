import IxVM_A_Refinement.Ordinary.Surface
import IxVM_A.Obs.KernelCheck
import IxVM_A.Obs.KernelModeled
import Ix.IxVM_A.Consistency.CircuitToSource
import IxCK.Kernel.Audit.Axioms

/-! # Reconstruction in the call trace of an accepted claim -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.NativeReplay

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Consistency

/-- Model payloads are keyed by the inductive block address on I/O channel 7.
Disabling resolution leaves every other declaration and the static tables intact. -/
def withoutPayload (w : World F) : World F :=
  { w with prepare := fun name args =>
    if name = "KernelModeled::read_payload" then .error (.unboundVariable name)
    else w.prepare name args }

/-- The dispatch, native constructor and recursor checks, and the structural
part of mutual and nested family reconstruction. -/
def roots : List String :=
  ["KernelModeled::block_is_modeled", "KernelModeled::ctors_nested",
   "KernelCheck::check_block_member_kinds", "KernelCheck::check_ctor_return_type",
   "KernelCheck::nat_rec_check", "KernelCheck::nat_ctor", "KernelCheck::nat_positivity",
   "KernelCheck::nat_minors", "KernelCheck::nat_check_rules", "KernelCheck::nat_rule_rhs", "KernelModeled::reconstruct_flat",
   "KernelModeled::aux_count", "KernelModeled::aux_all_in",
    "KernelCheck::check_rec_major_plain", "KernelCheck::check_rec_header_lets",
    "KernelCheck::check_rec_major_spine", "KernelCheck::compute_k_target",
    "KernelCheck::get_result_sort_level", "KernelCheck::build_flat_block",
    "KernelCheck::canonical_flat",
    "KernelCheck::build_flat_originals", "KernelCheck::check_positivity_aug",
    "KernelCheck::check_positivity_fields", "KernelCheck::rec_to_parent_addr",
    "KernelModeled::rec_family_block", "KernelModeled::check_nested_aux",
    "KernelModeled::nested_walk", "KernelModeled::check_uniform_occs",
    "KernelModeled::check_rec_motive", "KernelModeled::check_carriers", "Ingress::get_ci"]

private def Avoids (calls : List (Call F)) : Prop :=
  ∀ c ∈ calls, c.name ≠ "KernelModeled::read_payload"

private theorem Avoids.left {xs ys : List (Call F)} (h : Avoids (xs ++ ys)) : Avoids xs :=
  fun c hc => h c (List.mem_append_left _ hc)

private theorem Avoids.right {xs ys : List (Call F)} (h : Avoids (xs ++ ys)) : Avoids ys :=
  fun c hc => h c (List.mem_append_right _ hc)

private theorem selectArm_disabled (w : World F) (types : Types) (h : Heap F)
    (v : SourceValue F) (arms : List (Pattern F × Expr F)) :
    selectArm (withoutPayload w) types h v arms = selectArm w types h v arms := by
  induction arms with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨pat, body⟩ := pair
    rw [selectArm, selectArm, ih]
    rfl

private theorem replay {w : World F} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn w name args h result h' calls)
    (root : name ≠ "KernelModeled::read_payload") (clean : Avoids calls) :
    ObsFn (withoutPayload w) name args h result h' calls := by
  revert root clean
  induction ev using ObsFn.rec
    (motive_1 := fun types locals e b v a cs _ =>
      Avoids cs → ObsExpr (withoutPayload w) types locals e b v a cs)
    (motive_2 := fun types locals es b vs a cs _ =>
      Avoids cs → ObsArgs (withoutPayload w) types locals es b vs a cs)
    (motive_4 := fun types locals e b tgt v a cs _ =>
      Avoids cs → ObsExit (withoutPayload w) types locals e b tgt v a cs)
    (motive_5 := fun types locals es b tgt v a cs _ =>
      Avoids cs → ObsArgsExit (withoutPayload w) types locals es b tgt v a cs) with
  | block _ ih clean => exact .block (ih clean)
  | blockExit _ ih clean => exact .blockExit (ih clean)
  | literal _ => exact .literal
  | var lookup _ => exact .var lookup
  | global lookup interpreted _ ih clean => exact .global lookup interpreted (ih clean)
  | tuple _ ih clean => exact .tuple (ih clean)
  | array _ ih clean => exact .array (ih clean)
  | «repeat» _ ih clean => exact .«repeat» (ih clean)
  | index _ projected ih clean => exact .index (ih clean) projected
  | slice _ sliced ih clean => exact .slice (ih clean) sliced
  | builtin _ applied ih clean => exact .builtin (ih clean) applied
  | update _ updated ih clean => exact .update (ih clean) updated
  | record _ ih clean => exact .record (ih clean)
  | member _ projected ih clean => exact .member (ih clean) projected
  | construct _ ih clean => exact .construct (ih clean)
  | constructAs _ ih clean => exact .constructAs (ih clean)
  | project _ projected ih clean => exact .project (ih clean) projected
  | letValue _ matched _ ih₁ ih₂ clean => exact .letValue (ih₁ clean.left) matched (ih₂ clean.right)
  | store _ ih clean => exact .store (ih clean)
  | load _ loaded ih clean => exact .load (ih clean) loaded
  | hint _ typed ih clean => exact .hint (ih clean) typed
  | neg _ operation ih clean => exact .neg (ih clean) operation
  | binary _ _ operation ih₁ ih₂ clean => exact .binary (ih₁ clean.left) (ih₂ clean.right) operation
  | call _ _ ih₁ ih₂ clean =>
    exact .call (ih₁ clean.left)
      (ih₂ (clean.right _ List.mem_cons_self)
        (fun c hc => clean.right c (List.mem_cons_of_mem _ hc)))
  | matchValue _ selected _ ih₁ ih₂ clean =>
    exact .matchValue (ih₁ clean.left) (by rw [selectArm_disabled]; exact selected) (ih₂ clean.right)
  | nil _ => exact .nil
  | cons _ _ ih₁ ih₂ clean => exact .cons (ih₁ clean.left) (ih₂ clean.right)
  | intro prepared _ ih =>
    intro ne clean
    exact .intro (by simp only [withoutPayload, ite_eq_right ne]; exact prepared) (ih clean)
  | returned prepared _ ih =>
    intro ne clean
    exact .returned (by simp only [withoutPayload, ite_eq_right ne]; exact prepared) (ih clean)
  | exit _ ih clean => exact .exit (ih clean)
  | exitPayload _ ih clean => exact .exitPayload (ih clean)
  | fromBlock different _ ih clean => exact .fromBlock different (ih clean)
  | fromGlobal lookup interpreted _ ih clean => exact .fromGlobal lookup interpreted (ih clean)
  | fromTuple _ ih clean => exact .fromTuple (ih clean)
  | fromArray _ ih clean => exact .fromArray (ih clean)
  | fromRepeat _ ih clean => exact .fromRepeat (ih clean)
  | fromIndex _ ih clean => exact .fromIndex (ih clean)
  | fromSlice _ ih clean => exact .fromSlice (ih clean)
  | fromBuiltin _ ih clean => exact .fromBuiltin (ih clean)
  | fromUpdate _ ih clean => exact .fromUpdate (ih clean)
  | fromRecord _ ih clean => exact .fromRecord (ih clean)
  | fromMember _ ih clean => exact .fromMember (ih clean)
  | fromConstruct _ ih clean => exact .fromConstruct (ih clean)
  | fromConstructAs _ ih clean => exact .fromConstructAs (ih clean)
  | fromProject _ ih clean => exact .fromProject (ih clean)
  | fromLetValue _ ih clean => exact .fromLetValue (ih clean)
  | letBody _ matched _ ih₁ ih₂ clean => exact .letBody (ih₁ clean.left) matched (ih₂ clean.right)
  | fromStore _ ih clean => exact .fromStore (ih clean)
  | fromLoad _ ih clean => exact .fromLoad (ih clean)
  | fromHint _ ih clean => exact .fromHint (ih clean)
  | fromNeg _ ih clean => exact .fromNeg (ih clean)
  | binaryLeft _ ih clean => exact .binaryLeft (ih clean)
  | binaryRight _ _ ih₁ ih₂ clean => exact .binaryRight (ih₁ clean.left) (ih₂ clean.right)
  | fromCall _ ih clean => exact .fromCall (ih clean)
  | fromMatchValue _ ih clean => exact .fromMatchValue (ih clean)
  | matchBody _ selected _ ih₁ ih₂ clean =>
    exact .matchBody (ih₁ clean.left) (by rw [selectArm_disabled]; exact selected) (ih₂ clean.right)
  | head _ ih clean => exact .head (ih clean)
  | tail _ _ ih₁ ih₂ clean => exact .tail (ih₁ clean.left) (ih₂ clean.right)

private theorem findFunction_read_payload :
    IxVM_A.program.findFunction? "KernelModeled::read_payload" = none := by
  cases h : IxVM_A.program.findFunction? "KernelModeled::read_payload" with
  | none => rfl
  | some f =>
    have hmem : f ∈ IxVM_A.program.functions := List.mem_of_find?_eq_some h
    have hname : f.name = "KernelModeled::read_payload" := by
      have hp := List.find?_some h
      exact beq_iff_eq.mp hp
    have hord := List.all_eq_true.mp IxVM_A.Ordinary.ordinaryIO_checked f hmem
    simp [IxVM_A.Ordinary.ordinaryIO, hname] at hord

private theorem findMap_read_payload :
    IxVM_A.coreTables.findMap? "KernelModeled::read_payload" = none := by
  decide

private theorem prepare_read_payload (args : List (SourceValue F)) :
    IxVM_A.source.world.prepare "KernelModeled::read_payload" args =
      .error (.unknownFunction "KernelModeled::read_payload") := by
  have hsym : Instance.ofSymbol "KernelModeled::read_payload" =
      .ok ⟨"KernelModeled::read_payload", []⟩ :=
    Instance.ofSymbol_symbol ⟨"KernelModeled::read_payload", []⟩ (by decide)
  have hfn : IxVM_A.program.sourceFunction? "KernelModeled::read_payload" = none := by
    simp [Program.sourceFunction?, hsym, Except.toOption, findFunction_read_payload]
  simp [Source.world, sourceWorld, IxVM_A.source, hfn, Aiur.lookupMap, findMap_read_payload,
    bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

private theorem no_obsFn_read_payload {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsFn IxVM_A.source.world "KernelModeled::read_payload" args h r h' cs) : False := by
  cases ev with
  | intro prep _ | returned prep _ =>
    rw [prepare_read_payload] at prep
    cases prep

/-- Every observed call under `IxVM_A.source.world` avoids `KernelModeled::read_payload`
and replays identically with `withoutPayload`. -/
theorem replay_ordinary {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsFn IxVM_A.source.world name args h r h' cs) :
    (∀ cl ∈ cs, cl.name ≠ "KernelModeled::read_payload") ∧
    ObsFn (withoutPayload IxVM_A.source.world) name args h r h' cs := by
  have hne : name ≠ "KernelModeled::read_payload" := by
    intro eq
    subst eq
    exact no_obsFn_read_payload ev
  have clean : Avoids cs := by
    intro cl hmem eq
    obtain ⟨_, _, _, evCl, _⟩ := ev.call_observed hmem
    rw [eq] at evCl
    exact no_obsFn_read_payload evCl
  exact ⟨clean, replay ev hne clean⟩

/-- The same observation occurs in the enclosing trace and replays with
the payload reader disabled, including every child call and heap update. -/
def Replayed (calls : List (Call F)) (name : String) (args : List (SourceValue F))
    (h : Heap F) (r : SourceValue F) (after : Heap F) : Prop :=
  ∃ children, (⟨name, args, h⟩ : Call F) ∈ calls ∧
    ObsFn IxVM_A.source.world name args h r after children ∧
    (∀ cl ∈ children, cl ∈ calls) ∧
    (∀ cl ∈ children, cl.name ≠ "KernelModeled::read_payload") ∧
    ObsFn (withoutPayload IxVM_A.source.world) name args h r after children

private theorem replayed {calls : List (Call F)} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsFn IxVM_A.source.world name args h r h' cs)
    (mem : (⟨name, args, h⟩ : Call F) ∈ calls) (sub : ∀ cl ∈ cs, cl ∈ calls) :
    Replayed calls name args h r h' :=
  ⟨cs, mem, ev, sub, replay_ordinary ev⟩

/-- At the parent loaded from the major premise, the dispatch, K check and
recursor comparison use the record and address supplied to the member check. -/
def NativeMember (calls : List (Call F)) (rc recInfo addr : SourceValue F) (h : Heap F) : Prop :=
  ∃ levels ty np ni motives minors rules k uns block pos parent scanHeap ptr loaded
      pLevels pType pParams pIndices nCtors pUnsafe parentBlock pIndex routed
      kHeap kAfter offset genHeap result genAfter,
    recInfo = .construct "KernelTypes::KConstantInfo" "Rec"
      [levels, ty, np, ni, motives, minors, rules, k, uns, block, pos] ∧
    Replayed calls "KernelCheck::rec_to_parent_addr" [ty, np, motives, minors, ni] h parent scanHeap ∧
    Replayed calls "Ingress::get_ci" [parent] scanHeap ptr loaded ∧
    let parentInfo := Aiur.Value.construct "KernelTypes::KConstantInfo" "Induct"
      [pLevels, pType, pParams, pIndices, nCtors, pUnsafe, parentBlock, pIndex]
    loadValue loaded ptr = .ok parentInfo ∧
    Replayed calls "KernelModeled::block_is_modeled" [parentBlock] loaded (.field 0) routed ∧
    Replayed calls "KernelCheck::compute_k_target" [rc, parentInfo, parent] kHeap k kAfter ∧
    Replayed calls "KernelCheck::nat_rec_check" [rc, recInfo, addr, parentInfo, parent, offset]
      genHeap result genAfter

theorem native_member {rc recInfo addr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn IxVM_A.source.world "KernelCheck::check_recursor_member" [rc, recInfo, addr] h r h' cs) :
    NativeMember cs rc recInfo addr h := by
  match Obs.«KernelCheck::check_recursor_member».obs ev with
  | .run (hv15 := header) (ev85 := scan) (ev142 := load) (ld136 := parent)
      (ev233 := route) (heq248 := native) (ev685 := kCheck) (heq737 := kEq)
      (ev835 := canon) (hc898 := children) .. =>
    rw [native] at route
    rw [← kEq] at kCheck
    match Obs.«KernelCheck::check_recursor_canonical_full».obs canon with
    | .other (hne568 := impossible) .. =>
      exact absurd rfl (impossible [_, _, _, _, _, _, _, _] rfl)
    | .Induct (ev518 := gen) (hc567 := canonCalls) .. =>
      refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        header, replayed scan ?_ ?_, replayed load ?_ ?_,
        parent, replayed route ?_ ?_, replayed kCheck ?_ ?_,
        replayed gen ?_ ?_⟩
      all_goals first
        | intro cl hm; rw [children, canonCalls]; simp [hm]
        | rw [children, canonCalls]; simp

/-- Only the candidate list depends on the recursor locator. The independent
generator reads the block's originals and scans the constructors at the same
elimination offset before demanding positional agreement. -/
def FamilyStructure (calls : List (Call F)) (block locator : SourceValue F) : Prop :=
  ∃ offset start flat mid stop real h₁ derived h₂ count h₃ h₄,
    Replayed calls "KernelCheck::build_flat_block" [locator, block, offset] start flat mid ∧
    Replayed calls "KernelModeled::check_nested_aux" [block, flat, offset] mid derived stop ∧
    Replayed calls "KernelModeled::reconstruct_flat" [block, offset] mid derived h₂ ∧
    Replayed calls "KernelCheck::build_flat_originals" [block, offset] mid real h₁ ∧
    Replayed calls "KernelModeled::nested_walk" [block, real, .field 0] h₁ derived h₂ ∧
    Replayed calls "KernelModeled::aux_count" [derived] h₂ count h₃ ∧
    Replayed calls "KernelModeled::aux_count" [flat] h₃ count h₄ ∧
    Replayed calls "KernelModeled::aux_all_in" [derived, flat] h₄ (.field 1) stop

theorem family_structure {rc block locator r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn IxVM_A.source.world "KernelModeled::check_family" [rc, block, locator] h r h' cs) :
    FamilyStructure cs block locator := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (ev_sxtmabtd := build) (ev_pwnldugi := check) (hc1474 := children) .. =>
    match Obs.«KernelModeled::check_nested_aux».obs check with
    | .run (ev_qdpidlal := gen) (ev75 := countDerived) (ev95 := countFlat)
        (heq104 := same) (ev129 := incl) (heq152 := inclOk) (he_kcelgdaj := result)
        (he_uupfqxod := final) (hc157 := checkCalls) .. =>
      rw [same] at countDerived
      rw [inclOk] at incl
      rw [result, final] at check
      match Obs.«KernelModeled::reconstruct_flat».obs gen with
      | .run (ev_nqkjgfrd := reals) (ev_spcuvnac := walk) (hc_sgljalbe := genCalls) .. =>
        refine ⟨_, _, _, _, _, _, _, _, _, _, _, _,
          replayed build ?_ ?_, replayed check ?_ ?_,
          replayed gen ?_ ?_, replayed reals ?_ ?_,
          replayed walk ?_ ?_, replayed countDerived ?_ ?_,
          replayed countFlat ?_ ?_, replayed incl ?_ ?_⟩
        all_goals
          first
          | intro cl hm
            rw [children]
            first | solve | simp [hm] | simp [checkCalls, hm] | simp [checkCalls, genCalls, hm]
          | rw [children]
            first | solve | simp | simp [checkCalls] | simp [checkCalls, genCalls]

/-- Each recursor member and every mutual or nested family checked in an
accepted claim performs its structural reconstruction with a replayable
trace. -/
def ReconstructionTrace (calls : List (Call F)) (_d : IxVM.Refinement.Digest) : Prop :=
  (∀ cl ∈ calls, cl.name ∈ roots →
    ∃ value heap, Replayed calls cl.name cl.args cl.heap value heap) ∧
  (∀ rc info addr h, (⟨"KernelCheck::check_recursor_member", [rc, info, addr], h⟩ : Call F) ∈ calls →
    ∃ result final cs, ObsFn IxVM_A.source.world "KernelCheck::check_recursor_member"
      [rc, info, addr] h result final cs ∧ (∀ cl ∈ cs, cl ∈ calls) ∧ NativeMember cs rc info addr h) ∧
  (∀ rc block locator h, (⟨"KernelModeled::check_family", [rc, block, locator], h⟩ : Call F) ∈ calls →
    ∃ result final cs, ObsFn IxVM_A.source.world "KernelModeled::check_family"
      [rc, block, locator] h result final cs ∧ (∀ cl ∈ cs, cl ∈ calls) ∧
        FamilyStructure cs block locator)

theorem native_reconstruction_source : SourceSoundBounded ReconstructionTrace := by
  intro _ _ _ _ run _
  refine ⟨?_, ?_, ?_⟩
  · intro cl mem _
    obtain ⟨value, heap, _, ev, inside⟩ := run.call_observed mem
    exact ⟨value, heap, replayed ev mem inside⟩
  · intro rc info addr h mem
    obtain ⟨_, _, _, ev, inside⟩ := run.call_observed mem
    exact ⟨_, _, _, ev, inside, native_member ev⟩
  · intro rc block locator h mem
    obtain ⟨_, _, _, ev, inside⟩ := run.call_observed mem
    exact ⟨_, _, _, ev, inside, family_structure ev⟩

theorem circuit_native_reconstruction : CircuitSound ReconstructionTrace :=
  circuitSound_of_bounded circuitToSource native_reconstruction_source

end IxVM.Refinement.NativeReplay

#guard_kernel_axioms IxVM.Refinement.NativeReplay.circuit_native_reconstruction [propext, Classical.choice, Quot.sound]

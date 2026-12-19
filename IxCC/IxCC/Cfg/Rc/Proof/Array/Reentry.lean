import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Cfg.Rc.Proof.Physical.NumericInputs
import IxCC.Own.Rc.Proof.LeakFreedom

/-! # Release, Reclamation and Re-entry on the Certified RC Array Route

Statements about the arena that a run of `ArrayPublic.lower`'s program leaves behind, over the
unified heap invariant `ArrHeapState`:
* `ArrHeapState.reclaimed`: with no external owners and no roots, every logical cell is dead.
* `ArrReturned.release_public`: the actual `cx_drop` export releases a returned root and restores
  `ArrHeapState` over no roots, changing no byte outside the arena `[base, bump)` and the class-head
  table (`Gen.ProtectedFrame`).
* `arr_recycled_entry`: any root with the boxed entry interface (`ArrBoxedEntry`, which every
  export has) may be entered again from any idle `ArrHeapState`, keeping
  the bump pointer and free lists of earlier calls; no initializer runs.
* `arr_recycled_call_and_release` and `arr_recycled_session`: a call followed by its release, and
  any finite sequence of them, either completes with the idle invariant restored or stops on a
  physical resource bound; `ArrRecycledPrefix` records a completed prefix, which composes
  (`append`) and ends idle (`final_heapState`, `next_entry`). The `_idle` forms fix
  `external = fun _ => 0`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc

/-- With no external owners, an idle arena holds no live logical cell. Free-list and arena facts
stay in the `ArrHeapState`. -/
theorem ArrHeapState.reclaimed {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory (fun _ => 0) []
      context base bump limit regionBytes slots lists) :
    ∀ location, location < H.size → H.cell? location = some .dead := by
  apply heapOk_zero_all_dead heap.ordered
  intro location
  simpa [holdRoots, refsIn, unifiedCursorTokens] using heap.ready.idle.balance location

/-- Numeric arguments own no heap edges, whatever the allocation history of the arena. -/
theorem ArrHeapState.numeric_reentry {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory external []
      context base bump limit regionBytes slots lists) (numbers : List Nat) :
    ArrHeapState P pairs H addresses memory external (Own.litArgs numbers)
      context base bump limit regionBytes slots lists ∧
      Balance H external (Own.litArgs numbers) := by
  have roots : holdRoots external (Own.litArgs numbers) = holdRoots external [] := by
    funext location
    simp [holdRoots, numeric_refs, refsIn]
  refine ⟨⟨roots ▸ heap.ready, heap.ordered, heap.compatible, heap.extent⟩, ?_⟩
  intro location
  simpa [holdRoots, refsIn, unifiedCursorTokens, numeric_refs] using
    heap.ready.idle.balance location

/-- Selecting the owned arguments of a list of numbers keeps only numbers. -/
private theorem selectOwned_numeric (bs : List Bool) (numbers : List Nat) :
    ∀ v ∈ Own.Plain.selectOwnedVals bs (Own.litArgs numbers), ∀ l, v ≠ .loc l := by
  intro v hv l
  have member : ∀ (bs : List Bool) (vs : List Own.RVal) (v : Own.RVal),
      v ∈ Own.Plain.selectOwnedVals bs vs → v ∈ vs := by
    intro bs
    induction bs with
    | nil => intro vs v hv; simpa [Own.Plain.selectOwnedVals] using hv
    | cons b bs ih =>
      intro vs v hv
      cases vs with
      | nil => cases hv
      | cons u us =>
        cases b with
        | true => exact List.mem_cons_of_mem _ (ih us v hv)
        | false =>
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih us v hv')
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp (member _ _ v hv)
  intro h; cases h

/-- An idle `ArrHeapState` with the numeric arguments as roots also holds with only the owned ones. -/
private theorem ArrHeapState.select_numeric {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory external []
      context base bump limit regionBytes slots lists) (bs : List Bool) (numbers : List Nat) :
    ArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals bs (Own.litArgs numbers))
      context base bump limit regionBytes slots lists := by
  have roots : holdRoots external (Own.Plain.selectOwnedVals bs (Own.litArgs numbers)) =
      holdRoots external [] := by
    funext location
    simp [holdRoots, numeric_selectOwned_refs, refsIn]
  exact ⟨roots ▸ heap.ready, heap.ordered, heap.compatible, heap.extent⟩

section Public
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout}

/-- Release the owned result of a source completion through the actual public drop export. The
`ArrReturned` witness supplies the single root occurrence; neither readback nor header shape is
used to establish ownership. -/
theorem ArrReturned.release_public
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {lp : Lir.Program} {origin : Own.Heap} {originAddresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (returned : ArrReturned P pairs lp origin originAddresses external context base limit
      regionBytes logical ctors retUniq priv) :
    ∃ H' memory' slots' lists' charges,
      dropAll returned.heap [returned.value] = some H' ∧
      ArrHeapState P pairs H' returned.addresses memory' external []
        context base returned.bump limit regionBytes slots' lists' ∧
      Gen.ProtectedFrame returned.memory memory' context base returned.bump ∧
      ∀ clock, 1 + charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop } clock
          [returned.word] returned.memory context = .ok ([1], memory') :=
  arr_public_drop_protected accepted admission.consuming admission.lowering
    returned.represented returned.state

/-- Enter a public root again from the idle arena a release left behind, keeping the bump pointer
and free lists; no initializer runs. The simulation is `arr_public_entry_eval_sim` at that idle
state. -/
theorem arr_recycled_entry
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory external []
      context base bump limit regionBytes slots lists)
    {root : Nat} {source : Fir.Fun} (entry : ArrBoxedEntry F uniqs root source)
    (sourceLookup : F.fun? root = some source)
    {numbers : List Nat} {words : List Lir.Word} (encoded : Rt.natWords numbers = some words)
    (arity : numbers.length = source.params.length) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Sim (ArrReturnedOutput P pairs raw H addresses external context base limit regionBytes)
      (arrPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs numbers))
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory
        context) := by
  have balance := (heap.numeric_reentry numbers).2
  exact arr_public_entry_eval_sim_boxed admission accepted entry sourceLookup
    (Own.dens_lits H numbers)
    (numeric_selectOwned_balance _ numbers balance)
    (fun v hv => numeric_selectBorrowed_reachable H _ _ numbers v hv)
    (fun v hv => numeric_selectUnique_uniq F.ctors H _ _ _ _ numbers v hv)
    (numeric_words encoded)
    (fun v hv => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv; trivial)
    (fun v hv => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv; exact .atom rfl rfl)
    (by simpa only [Own.litArgs, List.length_map] using arity)
    (heap.select_numeric _ numbers)

/-- Call a public root from an idle arena and release its result through `lowered.drop`: either
the call stops on a physical resource bound, or it returns an `ArrReturned` witness whose release
restores the idle `ArrHeapState`. -/
theorem arr_recycled_call_and_release
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory external []
      context base bump limit regionBytes slots lists)
    {root : Nat} {source : Fir.Fun} (entry : ArrBoxedEntry F uniqs root source)
    (sourceLookup : F.fun? root = some source)
    {numbers : List Nat} {words : List Lir.Word} (encoded : Rt.natWords numbers = some words)
    (arity : numbers.length = source.params.length)
    {sourceClock : Nat} {logical : Fir.Val}
    (success : Fir.run F sourceClock root (Fir.litArgs numbers) = .ok logical) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    (∃ (callClock : Nat)
        (returned : ArrReturned P pairs raw H addresses external context base limit regionBytes
          logical)
        (H' : Own.Heap) (memory' : X86.Memory) (slots' : List Slot)
        (lists' : Nat → List Lir.Word) (dropCharges : Nat),
      Lir.eval { lowered.runtime.program with main := root } callClock words memory context =
        .ok ([returned.word], returned.memory) ∧
      dropAll returned.heap [returned.value] = some H' ∧
      ArrHeapState P pairs H' returned.addresses memory' external []
        context base returned.bump limit regionBytes slots' lists' ∧
      Gen.ProtectedFrame returned.memory memory' context base returned.bump ∧
      ∀ dropClock, 1 + dropCharges ≤ dropClock →
        Lir.eval { lowered.runtime.program with main := lowered.drop } dropClock
          [returned.word] returned.memory context = .ok ([1], memory')) ∨
    ∃ callClock resource,
      Lir.eval { lowered.runtime.program with main := root } callClock words memory context =
        .resource resource := by
  dsimp only
  have sim := arr_recycled_entry admission accepted heap entry sourceLookup encoded arity
  obtain ⟨callClock, refined⟩ := sim.forward sourceClock (by rw [success]; intro h; cases h)
  rw [success] at refined
  cases hcall : Lir.eval { lowered.runtime.program with main := root } callClock words memory
      context with
  | ok output =>
    rw [hcall] at refined
    cases refined with
    | ok retained =>
      obtain ⟨returned, rfl⟩ := retained
      obtain ⟨H', memory', slots', lists', charges, released, ready, frame, dropEval⟩ :=
        returned.release_public admission accepted
      exact .inl ⟨callClock, returned, H', memory', slots', lists', charges,
        hcall, released, ready, frame, dropEval⟩
  | resource resource =>
    exact .inr ⟨callClock, resource, hcall⟩
  | timeout | trap | stuck =>
    rw [hcall] at refined
    cases refined

/-- A root call `(root, numbers)` at a root with the boxed entry interface (`ArrBoxedEntry`), the
right arity, encodable arguments and a successful source evaluation. -/
def ArrValidSessionCall (F : Fir.Program) (uniqs : Own.Plain.UniqSigs) (call : Nat × List Nat) :
    Prop :=
  ∃ source words clock logical,
    ArrBoxedEntry F uniqs call.1 source ∧
    F.fun? call.1 = some source ∧
    Rt.natWords call.2 = some words ∧
    call.2.length = source.params.length ∧
    Fir.run F clock call.1 (Fir.litArgs call.2) = .ok logical

/-- Outcome of a session of public root calls, each followed by the release of its result through
`lowered.drop`, from an idle arena: every call and release completes and restores the idle
`ArrHeapState`, or some call stops on a physical resource bound after a completed prefix. -/
inductive ArrRecycledSession (F : Fir.Program) (P : Program) (config : Rt.Config)
    (borrows : Own.Plain.BorrowSigs)
    (pairs : List (Nat × Cfg.Fun)) (lowered : Public.Lowered) (ll : ListLayout)
    (external : Nat → Nat) (context base limit : Lir.Word) (regionBytes : Nat) :
    List (Nat × List Nat) →
    Own.Heap → AddressMap → X86.Memory → Lir.Word → List Slot → (Nat → List Lir.Word) → Prop where
  | done {H addresses memory bump slots lists} :
      ArrHeapState P pairs H addresses memory external []
        context base bump limit regionBytes slots lists →
      ArrRecycledSession F P config borrows pairs lowered ll external context base limit regionBytes []
        H addresses memory bump slots lists
  | resource {call : Nat × List Nat} {calls : List (Nat × List Nat)}
      {H addresses memory bump slots lists}
      {source : Fir.Fun} {words : List Lir.Word} {callClock : Nat} {res : Sem.Resource} :
      ArrHeapState P pairs H addresses memory external []
        context base bump limit regionBytes slots lists →
      F.fun? call.1 = some source →
      Rt.natWords call.2 = some words →
      call.2.length = source.params.length →
      Lir.eval { lowered.runtime.program with main := call.1 } callClock words memory context =
        .resource res →
      ArrRecycledSession F P config borrows pairs lowered ll external context base limit regionBytes
        (call :: calls) H addresses memory bump slots lists
  | step {call : Nat × List Nat} {calls : List (Nat × List Nat)}
      {H addresses memory bump slots lists}
      {H' memory' slots' lists'}
      {source : Fir.Fun} {words : List Lir.Word} {sourceClock callClock dropCharges : Nat}
      {logical : Fir.Val}
      {returned : ArrReturned P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) call.1 ll)
        H addresses external context base limit regionBytes logical} :
      ArrHeapState P pairs H addresses memory external []
        context base bump limit regionBytes slots lists →
      F.fun? call.1 = some source →
      Rt.natWords call.2 = some words →
      call.2.length = source.params.length →
      Fir.run F sourceClock call.1 (Fir.litArgs call.2) = .ok logical →
      Lir.eval { lowered.runtime.program with main := call.1 } callClock words memory context =
        .ok ([returned.word], returned.memory) →
      dropAll returned.heap [returned.value] = some H' →
      ArrHeapState P pairs H' returned.addresses memory' external []
        context base returned.bump limit regionBytes slots' lists' →
      Gen.ProtectedFrame returned.memory memory' context base returned.bump →
      (∀ dropClock, 1 + dropCharges ≤ dropClock →
        Lir.eval { lowered.runtime.program with main := lowered.drop } dropClock
          [returned.word] returned.memory context = .ok ([1], memory')) →
      ArrRecycledSession F P config borrows pairs lowered ll external context base limit regionBytes calls
        H' returned.addresses memory' returned.bump slots' lists' →
      ArrRecycledSession F P config borrows pairs lowered ll external context base limit regionBytes
        (call :: calls) H addresses memory bump slots lists

/-- Any finite session of valid public root calls, each released through `lowered.drop`, runs from
an idle arena to an `ArrRecycledSession` outcome; the arena is threaded through the session
without re-initialization. -/
theorem arr_recycled_session
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {bump : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {calls : List (Nat × List Nat)} (valid : ∀ call ∈ calls, ArrValidSessionCall F uniqs call)
    (heap : ArrHeapState P pairs H addresses memory external []
      context base bump limit regionBytes slots lists) :
    ArrRecycledSession F P config borrows pairs lowered ll external context base limit regionBytes calls
      H addresses memory bump slots lists := by
  induction calls generalizing H addresses memory bump slots lists with
  | nil => exact .done heap
  | cons call rest ih =>
    obtain ⟨source, words, sourceClock, logical, entry, sourceLookup, encoded, arity, run⟩ :=
      valid call List.mem_cons_self
    rcases arr_recycled_call_and_release admission accepted heap entry sourceLookup encoded
        arity run with
      ⟨_, _, _, _, _, _, _, callEval, released, ready, frame, dropEval⟩ |
      ⟨_, _, resEval⟩
    · exact .step heap sourceLookup encoded arity run callEval released ready frame dropEval
        (ih (fun c hc => valid c (List.mem_cons_of_mem call hc)) ready)
    · exact .resource heap sourceLookup encoded arity resEval

/-- `arr_recycled_call_and_release` with no external owners (`external = fun _ => 0`). -/
theorem arr_recycled_call_and_release_idle
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : ArrHeapState P pairs H addresses memory (fun _ => 0) []
      context base bump limit regionBytes slots lists)
    {root : Nat} {source : Fir.Fun} (entry : ArrBoxedEntry F uniqs root source)
    (sourceLookup : F.fun? root = some source)
    {numbers : List Nat} {words : List Lir.Word} (encoded : Rt.natWords numbers = some words)
    (arity : numbers.length = source.params.length)
    {sourceClock : Nat} {logical : Fir.Val}
    (success : Fir.run F sourceClock root (Fir.litArgs numbers) = .ok logical) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    (∃ (callClock : Nat)
        (returned : ArrReturned P pairs raw H addresses (fun _ => 0) context base limit
          regionBytes logical)
        (H' : Own.Heap) (memory' : X86.Memory) (slots' : List Slot)
        (lists' : Nat → List Lir.Word) (dropCharges : Nat),
      Lir.eval { lowered.runtime.program with main := root } callClock words memory context =
        .ok ([returned.word], returned.memory) ∧
      dropAll returned.heap [returned.value] = some H' ∧
      ArrHeapState P pairs H' returned.addresses memory' (fun _ => 0) []
        context base returned.bump limit regionBytes slots' lists' ∧
      Gen.ProtectedFrame returned.memory memory' context base returned.bump ∧
      ∀ dropClock, 1 + dropCharges ≤ dropClock →
        Lir.eval { lowered.runtime.program with main := lowered.drop } dropClock
          [returned.word] returned.memory context = .ok ([1], memory')) ∨
    ∃ callClock resource,
      Lir.eval { lowered.runtime.program with main := root } callClock words memory context =
        .resource resource :=
  arr_recycled_call_and_release admission accepted heap entry sourceLookup encoded arity success

/-- `arr_recycled_session` with no external owners (`external = fun _ => 0`). -/
theorem arr_recycled_session_idle
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {context base limit : Lir.Word} {regionBytes : Nat}
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {bump : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {calls : List (Nat × List Nat)} (valid : ∀ call ∈ calls, ArrValidSessionCall F uniqs call)
    (heap : ArrHeapState P pairs H addresses memory (fun _ => 0) []
      context base bump limit regionBytes slots lists) :
    ArrRecycledSession F P config borrows pairs lowered ll (fun _ => 0) context base limit regionBytes
      calls H addresses memory bump slots lists :=
  arr_recycled_session admission accepted valid heap

/-- An exported root call satisfies `ArrValidSessionCall` given its arity, encoding and a
successful source run. -/
theorem arrValidSessionCall_of_export
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {call : Nat × List Nat} {source : Fir.Fun} {words : List Lir.Word} {clock : Nat}
    {logical : Fir.Val} (exported : call.1 ∈ F.exports) (sourceLookup : F.fun? call.1 = some source)
    (encoded : Rt.natWords call.2 = some words) (arity : call.2.length = source.params.length)
    (run : Fir.run F clock call.1 (Fir.litArgs call.2) = .ok logical) :
    ArrValidSessionCall F uniqs call :=
  ⟨source, words, clock, logical, ArrBoxedEntry.of_export admission exported sourceLookup,
    sourceLookup, encoded, arity, run⟩

/-- A completed prefix of public root calls, each followed by the release of its result through
`lowered.drop`, threading the arena `(H, addresses, memory, bump, slots, lists)` from an idle
state to an idle state. -/
inductive ArrRecycledPrefix (F : Fir.Program) (P : Program) (config : Rt.Config)
    (borrows : Own.Plain.BorrowSigs)
    (pairs : List (Nat × Cfg.Fun)) (lowered : Public.Lowered) (ll : ListLayout)
    (external : Nat → Nat) (context base limit : Lir.Word) (regionBytes : Nat) :
    List (Nat × List Nat) →
    Own.Heap → AddressMap → X86.Memory → Lir.Word → List Slot → (Nat → List Lir.Word) →
    Own.Heap → AddressMap → X86.Memory → Lir.Word → List Slot → (Nat → List Lir.Word) → Prop where
  | nil {H addresses memory bump slots lists} :
      ArrHeapState P pairs H addresses memory external []
        context base bump limit regionBytes slots lists →
      ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes []
        H addresses memory bump slots lists H addresses memory bump slots lists
  | cons {call : Nat × List Nat} {calls : List (Nat × List Nat)}
      {H addresses memory bump slots lists}
      {H₁ memory₁ slots₁ lists₁}
      {H₂ addresses₂ memory₂ bump₂ slots₂ lists₂}
      {source : Fir.Fun} {words : List Lir.Word} {sourceClock callClock dropCharges : Nat}
      {logical : Fir.Val}
      {returned : ArrReturned P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) call.1 ll)
        H addresses external context base limit regionBytes logical} :
      ArrHeapState P pairs H addresses memory external []
        context base bump limit regionBytes slots lists →
      F.fun? call.1 = some source →
      Rt.natWords call.2 = some words →
      call.2.length = source.params.length →
      Fir.run F sourceClock call.1 (Fir.litArgs call.2) = .ok logical →
      Lir.eval { lowered.runtime.program with main := call.1 } callClock words memory context =
        .ok ([returned.word], returned.memory) →
      dropAll returned.heap [returned.value] = some H₁ →
      ArrHeapState P pairs H₁ returned.addresses memory₁ external []
        context base returned.bump limit regionBytes slots₁ lists₁ →
      Gen.ProtectedFrame returned.memory memory₁ context base returned.bump →
      (∀ dropClock, 1 + dropCharges ≤ dropClock →
        Lir.eval { lowered.runtime.program with main := lowered.drop } dropClock
          [returned.word] returned.memory context = .ok ([1], memory₁)) →
      ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes calls
        H₁ returned.addresses memory₁ returned.bump slots₁ lists₁
        H₂ addresses₂ memory₂ bump₂ slots₂ lists₂ →
      ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes
        (call :: calls) H addresses memory bump slots lists
        H₂ addresses₂ memory₂ bump₂ slots₂ lists₂

/-- The state a completed prefix reaches is again an idle `ArrHeapState`. -/
theorem ArrRecycledPrefix.final_heapState {external : Nat → Nat} {context base limit : Lir.Word}
    {regionBytes : Nat} {calls : List (Nat × List Nat)}
    {H addresses memory bump slots lists}
    {H' addresses' memory' bump' slots' lists'}
    (trace : ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes
      calls H addresses memory bump slots lists H' addresses' memory' bump' slots' lists') :
    ArrHeapState P pairs H' addresses' memory' external []
      context base bump' limit regionBytes slots' lists' := by
  induction trace with
  | nil heap => exact heap
  | cons _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Completed prefixes compose. -/
theorem ArrRecycledPrefix.append {external : Nat → Nat} {context base limit : Lir.Word}
    {regionBytes : Nat} {calls₁ calls₂ : List (Nat × List Nat)}
    {H₀ addresses₀ memory₀ bump₀ slots₀ lists₀}
    {H₁ addresses₁ memory₁ bump₁ slots₁ lists₁}
    {H₂ addresses₂ memory₂ bump₂ slots₂ lists₂}
    (first : ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes
      calls₁ H₀ addresses₀ memory₀ bump₀ slots₀ lists₀ H₁ addresses₁ memory₁ bump₁ slots₁ lists₁)
    (second : ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes
      calls₂ H₁ addresses₁ memory₁ bump₁ slots₁ lists₁ H₂ addresses₂ memory₂ bump₂ slots₂ lists₂) :
    ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes
      (calls₁ ++ calls₂) H₀ addresses₀ memory₀ bump₀ slots₀ lists₀
      H₂ addresses₂ memory₂ bump₂ slots₂ lists₂ := by
  induction first with
  | nil _ => exact second
  | cons heap lookup encoded arity run callEval released ready frame dropEval _ ih =>
    exact .cons heap lookup encoded arity run callEval released ready frame dropEval (ih second)

/-- After any completed prefix, the next call at a root with the boxed entry interface simulates
`Fir.run` from the reached arena (`arr_recycled_entry`), without re-initialization. -/
theorem ArrRecycledPrefix.next_entry
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {calls : List (Nat × List Nat)}
    {H addresses memory bump slots lists}
    {H' addresses' memory' bump' slots' lists'}
    (trace : ArrRecycledPrefix F P config borrows pairs lowered ll external context base limit regionBytes
      calls H addresses memory bump slots lists H' addresses' memory' bump' slots' lists')
    {root : Nat} {source : Fir.Fun} (entry : ArrBoxedEntry F uniqs root source)
    (sourceLookup : F.fun? root = some source)
    {numbers : List Nat} {words : List Lir.Word} (encoded : Rt.natWords numbers = some words)
    (arity : numbers.length = source.params.length) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Sim (ArrReturnedOutput P pairs raw H' addresses' external context base limit regionBytes)
      (arrPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs numbers))
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory'
        context) :=
  arr_recycled_entry admission accepted trace.final_heapState entry sourceLookup encoded arity

end Public

end IxCC.Cfg.Rc.Proof.Array

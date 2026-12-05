import IxCC.Cfg.Rc.Proof.Entry
import IxCC.Cfg.Rc.Proof.Bounds
import IxCC.Cfg.Rc.Proof.Native.Consume
import IxCC.Rt.Proof.LayoutFun
import IxCC.Cfg.Rc.Proof.CheckN

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

theorem functionBounds_block {limit first : Nat} {fd : Cfg.Fun}
    (checked : functionBounds limit first fd = true) {index : Nat} {block : Cfg.Block}
    (lookup : fd.blocks[index]? = some block) :
    block.params.all (fun p => decide (p.1 < first)) = true ∧
      block.body.all (instrBound limit first) = true ∧
      termBound limit first fd.blocks.length block.term = true := by
  have each := List.all_eq_true.mp checked block (List.mem_of_getElem? lookup)
  simpa only [Bool.and_eq_true, and_assoc] using each

theorem functionBounds_params {limit first : Nat} {fd : Cfg.Fun}
    (checked : functionBounds limit first fd = true) {index : Nat} {block : Cfg.Block}
    (lookup : fd.blocks[index]? = some block) :
    ∀ x ∈ block.params.map Prod.fst, x < first := by
  intro x member
  obtain ⟨param, present, rfl⟩ := List.mem_map.mp member
  exact of_decide_eq_true (List.all_eq_true.mp (functionBounds_block checked lookup).1 param present)

theorem functionBounds_marker {limit first : Nat} {fd : Cfg.Fun}
    (checked : functionBounds limit first fd = true) {index : Nat} {block : Cfg.Block}
    (lookup : fd.blocks[index]? = some block) {instruction : Cfg.Instr}
    (member : instruction ∈ block.body) (reserved : Rc.reserved limit instruction = true)
    {slot : Nat} {action : Action} (decoded : decode limit instruction = some (slot, action)) :
    first ≤ slot ∧ (match action with | .inc x _ | .dec x => x < first) :=
  checked_action_operand reserved decoded
    (List.all_eq_true.mp (functionBounds_block checked lookup).2.1 instruction member)

/-- The register boundary separating real/reset-slot registers (`< funcFirst`) from
action marker dummy destinations (`≥ funcFirst`). -/
def funcFirst (bodies : Src.NatMap Own.Plain.Code) (f : Nat) (source : Fir.Fun) : Nat :=
  source.vars + match bodies.get? f with | some b => Own.Plain.slotBound b | none => 0

theorem funcFirst_eq {bodies : Src.NatMap Own.Plain.Code} {f : Nat} {source : Fir.Fun}
    {body : Own.Plain.Code} (h : bodies.get? f = some body) :
    funcFirst bodies f source = source.vars + Own.Plain.slotBound body := by
  simp [funcFirst, h]

/-- Every original block uses the function's real+slot bound (`funcFirst`). Marker
destinations remain above that bound even though the lowered function's
temporary namespace is larger. -/
theorem checked_source_boundsN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd) :
    functionBounds P.base.size (funcFirst bodies f source) fd = true := by
  obtain ⟨actual, table, actualLookup, _, source', body, sourceLookup', bodyLookup, lowering,
    bounds, _⟩ := generate_entry (checkScopedProgramN_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have ht : actual = fd := Option.some.inj (actualLookup.symm.trans lookup)
  subst source'; subst actual
  rw [generate_size (checkScopedProgramN_generate checked),
    funcFirst_eq bodyLookup]
  exact bounds

theorem checked_block_paramsN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    {index : Nat} {block : Cfg.Block} (blockLookup : fd.blocks[index]? = some block) :
    ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies f source :=
  functionBounds_params (checked_source_boundsN checked range sourceLookup lookup) blockLookup

/-- The real+slot bound is below every native temporary supply: lowering
retains `funcFirst` plus marker space, consumption retains vars, and supOf
includes the function vars field independently of syntactic occurrences. -/
theorem checked_consumed_supN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd actual : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    (consuming : consumeFunction P (layoutOf P) fd = .ok actual) :
    funcFirst bodies f source ≤ Rt.Proof.supOf actual := by
  obtain ⟨original, table, originalLookup, _, source', body, sourceLookup', bodyLookup, lowering, _⟩ :=
    generate_entry (checkScopedProgramN_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have ht : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst source'; subst original
  have vars : fd.vars = source.vars + Own.Plain.slotBound body + actionCount body := by
    rw [lowering]; rfl
  have retained := (consumeFunction_parts consuming).2.2.1
  rw [funcFirst_eq bodyLookup]
  unfold Rt.Proof.supOf
  omega

theorem checked_marker_boundsN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    {index : Nat} {block : Cfg.Block} (blockLookup : fd.blocks[index]? = some block)
    {instruction : Cfg.Instr} (member : instruction ∈ block.body)
    (reserved : Rc.reserved P.base.size instruction = true) {slot : Nat} {action : Action}
    (decoded : decode P.base.size instruction = some (slot, action)) :
    funcFirst bodies f source ≤ slot ∧
      (match action with | .inc x _ | .dec x => x < funcFirst bodies f source) := by
  cases action <;>
    exact functionBounds_marker (checked_source_boundsN checked range sourceLookup lookup)
      blockLookup member reserved decoded

/-- `Cfg.Proof.step_call` in either mode: a call enters block zero with the heap unchanged. -/
theorem _root_.IxCC.Cfg.Proof.step_callN {pol : Own.AllocPol} {P : Cfg.Program} {nc : Bool}
    {f : Fir.FunId} {args : List Own.RVal} {stk : List (Cfg.Frame × Fir.Var)} {H : Own.Heap nc}
    {fd : Cfg.Fun} {b : Cfg.Block} (hf : P.fun? f = some fd) (hb : fd.block? 0 = some b)
    (hl : args.length = b.params.length) :
    Cfg.step pol P (.call f args stk H) =
      .next (.run
        { fn := f, blk := 0, rest := b.body,
          env := Own.bindAll .leaf (b.params.map (·.1)) args } stk H) true := by
  cases nc <;> simp only [Cfg.step, hf, hb, hl, ↓reduceIte]

/-- `checked_entry_step` (`Cfg/Rc/Proof/Entry.lean`) in either mode: the simulation invariant at a
real checked function entry; the entry step leaves the heap unchanged. -/
theorem checked_entry_stepN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size)
    {source : Fir.Fun} {body : Own.Plain.Code} (sourceLookup : F.fun? f = some source)
    (bodyLookup : bodies.get? f = some body) (vs : List Own.RVal)
    (arity : vs.length = source.params.length) (stk : List (Cfg.Frame × Fir.Var))
    (H : Own.Heap nc) :
    ∃ fr, step P (.call f vs stk H) = .next (.run fr stk H) true ∧
      At F P fr (Own.bindAll .leaf (source.params.map (·.1)) vs) [] body .leaf := by
  obtain ⟨fd, table, targetLookup, tableLookup, source', body', sourceLookup', bodyLookup',
    lowering, bounds, collected⟩ := generate_entry (checkScopedProgramN_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have hc : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst source'; subst body'
  subst fd
  let first := source.vars + Own.Plain.slotBound body
  let ownFd : Own.Fun := { Own.immFun source with
    body := skeleton F.size first body F.ctors source.vars
    vars := first + actionCount body }
  obtain ⟨term, entry⟩ := Cfg.Proof.block_zero f ownFd
  have paramsEq : (ownFd.params.zip ownFd.sig.params).map (·.1) = ownFd.params :=
    Cfg.Proof.zip_fst (by simp [ownFd, Own.immFun])
  let fr : Cfg.Frame := {
    fn := f
    blk := 0
    rest := Cfg.Proof.spine ownFd.body
    env := Own.bindAll .leaf ownFd.params vs }
  have size := generate_size (checkScopedProgramN_generate checked)
  obtain ⟨lo, paramsBound, loSlot, scopedNames, vb, rc⟩ :=
    checked_names_fullN checked range sourceLookup bodyLookup
  refine ⟨fr, ?_, ?_⟩
  · have len : vs.length = (ownFd.params.zip ownFd.sig.params).length := by
      simp [ownFd, Own.immFun, arity]
    have actual := Cfg.Proof.step_callN (pol := Own.AllocPol.rc) targetLookup entry len (stk := stk)
      (H := H)
    cases nc <;>
    · change Cfg.step .rc P.base (.call f vs stk H) = _
      simpa only [paramsEq] using actual
  · refine ⟨_, [], ownFd.params.zip ownFd.sig.params, [], 1, first, lo, source.vars,
      targetLookup, range, ?_, ?_, ?_, ?_, loSlot, SlotSub.leaf source.vars _,
      scopedNames, vb, rc, .nil⟩
    · rw [size]
      exact Cfg.Proof.function_impl f ownFd
    · simp only [fr, ownFd, size]
    · exact fun _ _ h => h
    · exact Cfg.Proof.below_bindAll (Cfg.Proof.below_leaf lo) paramsBound vs

/-- Exact original block-zero data from the real checked lowering. -/
theorem checked_entry_blockN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body) :
    ∃ fd block, P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      block.params.map Prod.fst = source.params.map Prod.fst ∧
      block.params.length = source.params.length ∧
      block.body = Cfg.Proof.spine (skeleton P.base.size (funcFirst bodies f source) body F.ctors source.vars) ∧
      functionBounds P.base.size (funcFirst bodies f source) fd = true := by
  obtain ⟨fd, table, lookup, _, source', body', sourceLookup', bodyLookup', lowering,
    bounds, _⟩ := generate_entry (checkScopedProgramN_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have hc : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst source'; subst body'
  let first := source.vars + Own.Plain.slotBound body
  let ownFd : Own.Fun := {Own.immFun source with
    body := skeleton F.size first body F.ctors source.vars, vars := first + actionCount body}
  obtain ⟨terminal, entry⟩ := Cfg.Proof.block_zero f ownFd
  have params : (ownFd.params.zip ownFd.sig.params).map Prod.fst = ownFd.params :=
    Cfg.Proof.zip_fst (by simp [ownFd, Own.immFun])
  have size := generate_size (checkScopedProgramN_generate checked)
  refine ⟨fd, {
    params := ownFd.params.zip ownFd.sig.params
    body := Cfg.Proof.spine ownFd.body
    term := terminal }, lookup, ?_, params, ?_, ?_, ?_⟩
  · simpa only [lowering, lowerFunction, Cfg.Fun.block?, ownFd, first] using entry
  · simp [ownFd, Own.immFun]
  · dsimp only [ownFd, first]; rw [size, funcFirst_eq bodyLookup]
  · simpa only [size, funcFirst_eq bodyLookup] using bounds

theorem checked_entry_block {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body) :
    ∃ fd block, P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      block.params.map Prod.fst = source.params.map Prod.fst ∧
      block.params.length = source.params.length ∧
      block.body = Cfg.Proof.spine (skeleton P.base.size (funcFirst bodies f source) body F.ctors source.vars) ∧
      functionBounds P.base.size (funcFirst bodies f source) fd = true :=
  checked_entry_blockN checked range sourceLookup bodyLookup

/-- Construct At at the exact block-zero frame selected by actual admission.
The statement includes the real source entry step and has no naming premise. -/
theorem checked_entry_atN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[0]? = some block)
    (values : List Own.RVal) (arity : values.length = source.params.length)
    (callers : List (Cfg.Frame × Fir.Var)) (H : Own.Heap nc) :
    let entry : Cfg.Frame := {
      fn := f
      blk := 0
      rest := block.body
      env := Own.bindAll .leaf (source.params.map Prod.fst) values }
    step P (.call f values callers H) = .next (.run entry callers H) true ∧
      At F P entry (Own.bindAll .leaf (source.params.map Prod.fst) values) [] body .leaf := by
  obtain ⟨fd', block', lookup', blockLookup', params, length, _, _⟩ :=
    checked_entry_blockN checked range sourceLookup bodyLookup
  have sameFd : fd' = fd := Option.some.inj (lookup'.symm.trans lookup)
  subst fd'
  have sameBlock : block' = block := Option.some.inj (blockLookup'.symm.trans blockLookup)
  subst block'
  intro entry
  have actual : step P (.call f values callers H) = .next (.run entry callers H) true := by
    have called := Cfg.Proof.step_callN (pol := Own.AllocPol.rc) lookup blockLookup
      (arity.trans length.symm) (stk := callers) (H := H)
    rw [params] at called
    cases nc <;> exact called
  obtain ⟨frame, sourceStep, layout⟩ := checked_entry_stepN checked range sourceLookup bodyLookup
    values arity callers H
  have equal := sourceStep.symm.trans actual
  have frameEq := (Cfg.State.run.inj (Sem.Step.next.inj equal).1).1
  subst frame
  exact ⟨actual, layout⟩

theorem checked_entry_at {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[0]? = some block)
    (values : List Own.RVal) (arity : values.length = source.params.length)
    (callers : List (Cfg.Frame × Fir.Var)) (H : Own.Heap) :
    let entry : Cfg.Frame := {
      fn := f
      blk := 0
      rest := block.body
      env := Own.bindAll .leaf (source.params.map Prod.fst) values }
    step P (.call f values callers H) = .next (.run entry callers H) true ∧
      At F P entry (Own.bindAll .leaf (source.params.map Prod.fst) values) [] body .leaf :=
  checked_entry_atN checked range sourceLookup bodyLookup lookup blockLookup values arity callers H







/-! Today's statements: the `N` siblings with today's gate (`checkScopedProgramN false`). -/

theorem checked_source_bounds {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd) :
    functionBounds P.base.size (funcFirst bodies f source) fd = true :=
  checked_source_boundsN checked range sourceLookup lookup

theorem checked_block_params {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    {index : Nat} {block : Cfg.Block} (blockLookup : fd.blocks[index]? = some block) :
    ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies f source :=
  checked_block_paramsN checked range sourceLookup lookup blockLookup

theorem checked_consumed_sup {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd actual : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    (consuming : consumeFunction P (layoutOf P) fd = .ok actual) :
    funcFirst bodies f source ≤ Rt.Proof.supOf actual :=
  checked_consumed_supN checked range sourceLookup lookup consuming

theorem checked_marker_bounds {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {fd : Cfg.Fun}
    (sourceLookup : F.fun? f = some source) (lookup : P.base.fun? f = some fd)
    {index : Nat} {block : Cfg.Block} (blockLookup : fd.blocks[index]? = some block)
    {instruction : Cfg.Instr} (member : instruction ∈ block.body)
    (reserved : Rc.reserved P.base.size instruction = true) {slot : Nat} {action : Action}
    (decoded : decode P.base.size instruction = some (slot, action)) :
    funcFirst bodies f source ≤ slot ∧
      (match action with | .inc x _ | .dec x => x < funcFirst bodies f source) :=
  checked_marker_boundsN checked range sourceLookup lookup blockLookup member reserved decoded

end IxCC.Cfg.Rc.Native.Spec

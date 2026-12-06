import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarOutcomes
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarNat
import IxCC.Cfg.Rc.Proof.Physical.Bridge.NoNatCell

/-! # `x := op args` on the machine, in either mode (lane N, R-2b-1)

The physical simulation relates the source's evaluation to the machine; the Own heap and
environment are its ghost, moved by `Own.evalRhs` (`frame_step`). In the big mode the checker types a
scalar primitive by `PrimSig.bigNat` (operands read, a `Nat` result owned and statically unique), and
the ghost value of the result is the literal the default mode computes, at any size: below `2^63`
the machine computes it, at or above it the machine's tagged primitive stops (`frame_step`'s failing
branch, the resource clause `ResultAt.of_fails`). The ghost heap holds no natural's cell
(`HeapCtorOk.noNatCell`, from `HeapState.compatible`), so every operand is a literal
(`Own.immFact_of`: the tag test the big mode's lowering will place there passes) and the machine-side
lemmas, stated over the default reading, apply to `H.toDefault`. The heap is unchanged, so every
heap invariant is kept. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec IxCC.Rt.Rc.Procs IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Own.Plain (Ctx JCtx checkCode)

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs}

/-- **`x := op args` in the big mode**: the checker's `PrimSig.bigNat` step, the result the
default mode's literal, the heap unchanged. -/
theorem primitive_result_true
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs true)
    {x : Fir.Var} (op : Lam.Prim) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs true) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs true := by
  intro H addresses external retUniq priv rslots slotVals jUniqs live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  have notArr : op.isArr = false := by
    obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next head
    exact consume_prim_not_arr hcons
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) notArr with
    stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    obtain ⟨fresh, _, bodyScope⟩ := scope
    have noCell : Own.NoNatCell H := heap.compatible.noNatCell
    have pins := Own.Plain.checkBoolPins_sound (checkScopedProgramN_ownedParts admission.gate).2.1
    -- the checker's step: the big mode's signature
    obtain ⟨Γ', hstep, typed⟩ := Own.Plain.checkCode_bindStep before.typed
    have hsig : Own.Plain.primSig F.ctors op args.length true = Own.Plain.lamSig op args.length true := by
      cases op with
      | arr a => simp [Lam.Prim.isArr] at notArr
      | _ => rfl
    have hc : Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ' := by
      rw [← hsig]; exact hstep
    obtain ⟨Γ₁, hneed, _, _, _⟩ := Own.Plain.primStep_ok hc
    obtain ⟨values, logicalArgs, arguments, sourceArgs, denArgs⟩ :=
      Own.Plain.needArgs_sem before.owned.den (Own.Plain.Ctx.needArgs_avail hneed)
    have primitive : Fir.primResult F op logicalArgs = .ok logical := by
      simpa only [Fir.evalRhs, sourceArgs] using evaluation
    -- every operand is a literal (no natural's cell): the default mode's result
    obtain ⟨value, result, den, immediate⟩ :=
      Own.Plain.primResult_immUniqN noCell pins denArgs notArr primitive
    obtain ⟨owned', state, refs⟩ := Own.Plain.prim_step_pure before.owned fresh hc arguments den
      (Own.Plain.lamSig_pureSound_big immediate)
    have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (owned' ++ slotVals) :=
      Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
    -- the machine's step, on the heap's default reading
    have lexicalEffect : Own.evalRhs .rc ({ctors := F.ctors, known := F.known} : Own.Tables)
        ownedEnv H.toDefault (.fir (.prim op args)) = .ok (value, H.toDefault) := by
      simp [Own.evalRhs, arguments, result, Sem.Result.map]
    have sub := before.lexical.1
    have fullEffect : Own.evalRhs .rc P.base.tables source.env H.toDefault (.fir (.prim op args)) =
        .ok (value, H.toDefault) := by
      rw [generate_tables (checkScopedProgramN_generate admission.gate)]
      exact Cfg.Proof.evalRhs_sub_ok sub lexicalEffect
    obtain ⟨supply, real⟩ := checked_binding_boundsN admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨pow, gcd⟩ := source_stage_scalar_runtime P pairs (Public.Spec.rawSource config P pairs) main
    rcases (frame_step admission.consuming admission.rawOk pow gcd before.frame supply head trivial real
        fullEffect before.running memory context callers).2 with scalar | failed
    · obtain ⟨charge, after, running, trace, frame, fused⟩ := scalar
      have activation : Activation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value}
          after borrows uniqs retUniq priv rslots slotVals jUniqs (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused⟩
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals jUniqs (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function {source with rest := tail, env := source.env.insert x value}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ResultAt.of_fails failed

/-- **`x := op args`, in either mode**: today's `primitive_result` at the default, the big mode's
step at `true`. -/
theorem primitive_resultN {natCells : Bool}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs natCells)
    {x : Fir.Var} (op : Lam.Prim) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs natCells) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs natCells := by
  cases natCells with
  | false => exact primitive_result admission op args next
  | true => exact primitive_result_true admission op args next

end

end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar

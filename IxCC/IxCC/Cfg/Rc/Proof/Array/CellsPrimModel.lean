import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsRowHelpers

/-!
# The owned model of a primitive on the counted-cells route

The model's step at a primitive that is not an array primitive (`cells_prim_model`): the checker's
step, the owned state after the binding, the effect at the cells tables and the result's
denotation; the unique set and the available registers across the step; the shapes at the
binding; and the held references after it.
-/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- Erasing consumed arguments under an all-`imm` signature keeps the set. -/
theorem eraseConsumed_imm (U : Src.NatSet) :
    ∀ (n : Nat) (args : List Fir.Arg),
      ArrayUniq.eraseConsumed U (List.replicate n .imm) args = U
  | 0, _ => by simp [ArrayUniq.eraseConsumed]
  | _ + 1, [] => by simp [ArrayUniq.eraseConsumed]
  | n + 1, _ :: args => by
    simp only [List.replicate_succ, ArrayUniq.eraseConsumed]
    exact eraseConsumed_imm U n args

/-- **The unique set across a scalar primitive in the big-`Nat` mode**: the checker's step under
`lamSig … true` keeps every unique register and makes the result unique, as the set the default
mode's signature computes (`stepUniqBind`) says. -/
theorem uok_prim_true {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var} {op : Lam.Prim}
    {args : List Fir.Arg} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    (hna : ∀ a, op ≠ .arr a)
    (hc : Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ')
    (h : ArrayUniq.UOk Γ U) :
    ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind U x (.prim op args) uniqs ctors) := by
  have hsig : Own.Plain.primSig ctors op args.length =
      Own.Plain.PrimSig.scalar args.length := by
    cases op <;> first | rfl | exact absurd rfl (hna _)
  have hU : ArrayUniq.stepUniqBind U x (.prim op args) uniqs ctors = U.insert x := by
    simp only [ArrayUniq.stepUniqBind, hsig, Own.Plain.PrimSig.scalar, eraseConsumed_imm]
  rw [hU]
  obtain ⟨Γ₁, -, htake, -, rfl⟩ := Own.Plain.primStep_ok hc
  simp only [Own.Plain.lamSig, Own.Plain.PrimSig.natCell] at htake ⊢
  rw [Own.Plain.takeConsumed_noConsume Γ args (fun u hu => by
    rw [List.eq_of_mem_replicate hu]; exact fun h => by cases h)] at htake
  cases htake
  rw [Own.Plain.markImm_noImm Γ args (by simp)]
  cases Own.Plain.scalarImmResult op with
  | true => exact (show ArrayUniq.UOk (Γ.cutDunIf false) U from h).setImmUniq x
  | false => exact (show ArrayUniq.UOk (Γ.cutDunIf false) U from h).addUniqOwn x

/-- The base tables of a cell compile are the array route's tables. -/
theorem cellTables_base (l : Native.Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program)
    (slow : Rt.NatCells.NatSlow) (bounded bounded63 : Src.NatMap Src.NatSet) :
    (NatCells.cellTables l L consumed slow bounded bounded63).base =
      { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 } :=
  rfl

/-- The base tables of a cells compile are those of the array route. -/
theorem cellsTablesOf_base (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) : (cellsTablesOf F P pairs slow).base = arrTablesOf P pairs := by
  rw [cellsTablesOf_eq, cellTables_base]
  rfl

/-- The held references after binding `v` over roots that `owned'` replaces. -/
theorem holdRoots_bind {external : Nat → Nat} {owned' roots slotVals : List Own.RVal}
    {v : Own.RVal} (refs : Own.Plain.SameRefs owned' (v :: roots)) :
    Own.Rc.holdRoots external (owned' ++ slotVals) =
      fun k => Own.Rc.holdRoots external (roots ++ slotVals) k + Own.Rc.refsIn k [v] := by
  funext k
  have h1 := refs k
  have h2 : Own.Rc.refsIn k (v :: roots) = Own.Rc.refsIn k [v] + Own.Rc.refsIn k roots := by
    rw [show v :: roots = [v] ++ roots from rfl, Own.Rc.refsIn_append]
  simp only [Own.Rc.holdRoots, Own.Rc.refsIn_append]
  omega

/-- Consuming a non-array primitive in the cells mode keeps it. -/
theorem cellsConsume_prim (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat)
    {op : Lam.Prim} (h : ∀ a, op ≠ .arr a) (args : List Fir.Arg)
    (uniqSets : ArrayUniq.ProgramUniqSets) :
    ArrayNative.consume P l L f (.bind x (.fir (.prim op args))) uniqSets true true =
      .ok (.bind x (.fir (.prim op args))) := by
  cases op with
  | arr a => exact absurd rfl (h a)
  | _ => simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

/-- **The shapes at `x := op args`**: from the shape state of `.bind x (.prim op args) k`, the
shape facts of `k` with `x` bound and the bound value's shape at `x`'s declared shape. -/
theorem cellsShape_prim_bind {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg} {k : Own.Plain.Code}
    {logical : Fir.Val}
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.prim op args) k))
    (hwf : L.cert.WF)
    (evaluation : Fir.evalRhs F sourceEnv (.prim op args) = .ok logical) :
    (∃ fs : Fir.Shape.FunShapes,
      FsRefines fs (L.cert.fn f) ∧
      CellsCodeOk F L fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs (sourceEnv.insert x logical)) ∧
    Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) logical := by
  obtain ⟨fs, href, hco0, henvFs⟩ := hshape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F L.cert fs
      (.bind x (.prim op args) (Own.Plain.eraseCode k)) := by
    rcases hco0 with hco | ⟨_, _, _, _, _, hcase, _⟩
    · exact hco
    · cases hcase
  have key : Fir.Shape.RhsOk F L.cert fs (.prim op args) (fs.var x) ∧
      CellsCodeOk F L fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) := by
    generalize Own.Plain.eraseCode k = kc at hcodeOk ⊢
    cases hcodeOk with
    | bind hrhsOk hkOk => exact ⟨hrhsOk, .inl hkOk⟩
    | caseNatBound hfact hne hboolNe hrhsOk haltsB hd =>
      rename_i fact alts d
      refine ⟨hrhsOk, .inr ⟨x, fact, alts, d, logical, rfl,
        by rw [Src.NatMap.get?_insert_self], ?_, haltsB, hd⟩⟩
      intro key flds hasc hmatch
      obtain ⟨n, hget, hltN⟩ :=
        Fir.Proof.Shape.natBound_sound hfact hboolNe evaluation hasc hmatch
      exact ⟨n, by rw [Src.NatMap.get?_insert, ite_eq_right hne]; exact hget, hltN⟩
  have hvalOkFs := Fir.Proof.Shape.rhsSound hwf henvFs key.1 evaluation
  exact ⟨⟨fs, href, key.2, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩,
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ _ (href.var_le x) hvalOkFs⟩


/-- The registers the checker's step at a scalar primitive keeps available, besides the result. -/
theorem primStep_lamSig_avail_sub {Γ Γ' : Ctx} {x : Fir.Var} {op : Lam.Prim}
    {args : List Fir.Arg}
    (hc : Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ') :
    ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := by
  obtain ⟨Γ₁, -, htake, -, rfl⟩ := Own.Plain.primStep_ok hc
  simp only [Own.Plain.lamSig, Own.Plain.PrimSig.natCell] at htake ⊢
  rw [Own.Plain.takeConsumed_noConsume Γ args (fun u hu => by
    rw [List.eq_of_mem_replicate hu]; exact fun h => by cases h)] at htake
  cases htake
  rw [Own.Plain.markImm_noImm Γ args (by simp)]
  intro z hne hz
  cases h : Own.Plain.scalarImmResult op with
  | true =>
    rw [h] at hz
    exact cctx_setImmUniq_avail_ne (Γ := Γ.cutDunIf false) hne hz
  | false =>
    rw [h] at hz
    exact cctx_addUniqOwn_avail_ne (Γ := Γ.cutDunIf false) hne hz

/-- **The model's step at a natural primitive** on the counted-cells route: the checker's step,
the owned state after the binding, the effect at the cells tables over the frame's environment,
the result's denotation, and the operands' values. -/
theorem cells_prim_model {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {sets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {noEnsure : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg}
    {k : Own.Plain.Code}
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.prim op args) k) bound function source
      target borrows uniqs retUniq priv rslots slotVals jUniqs sets uniqVars noEnsure duns retDun
      jDuns)
    (fresh : x ∉ live) (notArr : op.isArr = false) {logical : Fir.Val}
    (evaluation : Fir.evalRhs F sourceEnv (.prim op args) = .ok logical) :
    ∃ Γ' v H' owned',
      checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs noEnsure true duns retDun
        jDuns = .ok () ∧
      Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ' ∧
      Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
        (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex Δ sourceJoins ownedJoins
        borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs noEnsure duns retDun
        jDuns ∧
      Own.Plain.ReachablePreserved H H' external ∧ Own.Plain.PrivPreserved H H' priv ∧
      Own.Plain.SameRefs owned' (v :: roots) ∧
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) ∧
      Own.Plain.evalRhs (ownTables (cellsTablesOf F P pairs slow).base) source.env H
        (.prim op args) = .ok (v, H') ∧
      Own.Proof.Den H' v logical ∧
      ∃ vs ws, Own.evalArgs source.env args = some vs ∧ Sem.Forall2 (Own.Proof.Den H) vs ws := by
  obtain ⟨Γ', hb, typed⟩ := Own.Plain.checkCode_bindStep_of_none before.typed
    (Own.Plain.succProj_of_not_proj (fun _ _ _ h => by cases h))
  have hc : Own.Plain.primStep Γ (Own.Plain.lamSig op args.length true) x args = .ok Γ' := by
    rw [← Own.Plain.primSig_of_not_arr F.ctors notArr]
    exact hb
  have pins := Own.Plain.checkBoolPins_sound
    (checkScopedProgramN_ownedParts adm.scopedProgram).2.1
  obtain ⟨v, H', owned', hev, st', reach, hpriv, refs, -⟩ :=
    Own.Plain.scalar_prim_step_refs pins before.owned fresh notArr hc evaluation
  obtain ⟨Γ₁, hneed, -, -, -⟩ := Own.Plain.primStep_ok hc
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := Own.Plain.needArgs_sem before.owned.den havail
  have hden := cells_hden pins notArr hvs hws hds hev evaluation
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hvs' := Cfg.Proof.evalArgs_sub sub hvs
  refine ⟨Γ', v, H', owned', typed, hc, st', reach, hpriv, refs, havail, ?_, hden, vs, ws, hvs',
    hds⟩
  rw [Own.Plain.evalRhs_prim_true _ _ _ notArr] at hev ⊢
  rw [hvs] at hev
  rw [hvs', cellsTablesOf_base, arrTablesOf_ownTables,
    generate_tables (checkScopedProgramN_generate adm.scopedProgram)]
  exact hev

end IxCC.Cfg.Rc.Proof.Array.Cells

import IxCC.Cfg.Rc.Proof.Array.CellsStepProjModel
import IxCC.Cfg.Rc.Proof.Array.CellsPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsHeapSteps

/-!
# The counted-cells projection

The binding `x := proj y c i` on the counted-cells route (`ProjResultSpec`):

* the checker's step and the model's binding (`cells_proj_model`), the key the lowering accepts
  (`CellsCursor.proj_key`), and the shapes across the binding (`cellsShape_proj_bind`);
* the result's representation in both branches (`valRepOk_of_placeNat` for `Nat.succ`,
  `cellsShape_proj_field_valRepOk` for a constructor field);
* the generic step wrapper over `CellsCursor.step_proj` (`cells_proj_step`), the per-activation
  composition (`cells_proj_at`), and `cells_proj_result`.
-/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- A projection reads only its operand from the environment. -/
theorem evalRhs_proj_env {T : Own.Tables} {ρ ρ' : Own.Env} {H : Own.Heap true} {y : Fir.Var}
    {c : Key.CtorKey} {i : Nat} (h : ρ'.get? y = ρ.get? y) :
    Own.Plain.evalRhs T ρ' H (.proj y c i) = Own.Plain.evalRhs T ρ H (.proj y c i) := by
  simp only [Own.Plain.evalRhs, Own.Plain.succField, Own.evalRhs, h]

/-- A borrowed binding leaves every other register's availability. -/
theorem cctx_setBorrow_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setBorrow x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

/-- **The checker's step at a projection** in the big-`Nat` mode: the operand is available, the
result is, and every other register available after was before. -/
theorem bindStepN_proj_avail {Γ Γ' : Ctx} {x y : Fir.Var} {c : Key.CtorKey} {i : Nat}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {duns : Own.Plain.DunSigs} {succ : Option Key.CtorKey}
    (h : Own.Plain.bindStepN Γ x (.proj y c i) borrows uniqs ctors true duns succ = .ok Γ') :
    Γ.avail y = true ∧ Γ'.avail x = true ∧
      ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := by
  unfold Own.Plain.bindStepN at h
  cases hs : Own.Plain.succProj true succ (.proj y c i) with
  | some y' =>
    rw [hs] at h
    have hy' : y' = y := by
      simp only [Own.Plain.succProj] at hs
      split at hs
      · cases hs; rfl
      · cases hs
    subst hy'
    obtain ⟨hy, rfl⟩ := Own.Plain.primStep_succSig h
    refine ⟨hy, ?_, fun z hne hz => cctx_addOwn_avail_ne hne hz⟩
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.tokens,
      Src.NatMap.getD, Src.NatMap.get?_insert_self]
  | none =>
    rw [hs] at h
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at h
    cases hn : Γ.need y "projected" with
    | error e => simp [hn, bind, Except.bind] at h
    | ok u =>
      simp only [hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨Own.Plain.Ctx.need_avail hn, ?_, fun z hne hz => ?_⟩
      · split
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setProj, Own.Plain.Ctx.setImmUniq,
            Own.Plain.Ctx.setImm, Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert,
            Src.NatMap.get?_insert_self]
        · split
          · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setProj, Own.Plain.Ctx.setPbrw,
              Own.Plain.Ctx.isPbrw, Src.NatMap.contains, Src.NatSet.insert,
              Src.NatMap.get?_insert_self]
          · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setProj, Own.Plain.Ctx.setBorrow,
              Own.Plain.Ctx.borrowed, Src.NatMap.get?_insert_self]
      · have hz1 : (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x
            else Γ.setBorrow x).avail z = true := by
          simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setProj, Own.Plain.Ctx.isImm,
            Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw] at hz ⊢
          exact hz
        split at hz1
        · exact cctx_setImmUniq_avail_ne hne hz1
        · split at hz1
          · exact cctx_setPbrw_avail_ne hne hz1
          · exact cctx_setBorrow_avail_ne hne hz1

/-- Consuming a projection in the cells mode keeps it. -/
theorem cellsConsume_proj (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x y : Nat)
    (c : Key.CtorKey) (i : Nat) (uniqSets : ArrayUniq.ProgramUniqSets) :
    ArrayNative.consume P l L f (.bind x (.proj y c i)) uniqSets true true =
      .ok (.bind x (.proj y c i)) := by
  simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

/-- A projection's target register is below the frame bound `funcFirst`. -/
theorem cells_proj_binding_lt {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramN true F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {sourceFd : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFd)
    {env : Own.Env} {joins : List Own.Plain.JEntry} {x y : Nat} {c : Key.CtorKey} {i : Nat}
    {cont : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBind : At F P source env joins (.bind x (.proj y c i) cont) rslots) :
    x < funcFirst bodies source.fn sourceFd := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    _, _, _, _, _, _, _, _⟩ := atBind
  obtain ⟨term, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block
    (checked_source_boundsN checked range sourceLookup lookup) blockLookup
  have member : Cfg.Instr.bind x (Own.immRhs (.proj y c i)) ∈
      acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.bind x (.proj y c i) cont) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have binding := List.all_eq_true.mp bound.2.1 _ member
  simp only [Own.immRhs, instrBound, reserved, isReuseOp, isEnsureUniqOp,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at binding
  exact binding.1

/-- **The key of a projection the cell lowering accepts** is not `.arr`: the predecessor of a
`Nat.succ` operand is under the tables' `natSucc` key, and any other projection is lowered by
`Lower.proj`, which needs the key in the constructor table. -/
theorem CellsCursor.proj_key {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {x y : Nat} {c : Key.CtorKey} {i : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y c i) :: tail)
    (hns : R.base.known.natSucc ≠ some .arr)
    (hct : ∀ info, Fir.CtorInfo.ofKey R.base.ctors .arr ≠ some info) : c ≠ .arr := by
  rintro rfl
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨b₁, st₁, hlow, -⟩ := restCells_cons lowering unfused
  obtain ⟨-, hcases⟩ := instrCells_proj_cases hlow
  have hnsB : (R.base.known.natSucc == some Key.CtorKey.arr) = false := by simpa using hns
  have key : ∀ (r : Lir.VReg) (st st' : St),
      (Rt.NatCells.projCells source.fn R r y .arr i).run st = .ok ((), st') → False := by
    intro r st st' h
    simp only [Rt.NatCells.projCells, hnsB, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at h
    rcases Rt.Proof.proj_run h with ⟨hs, -⟩ | ⟨-, -, info, hk, -⟩
    · exact hns hs
    · exact hct info hk
  rcases hcases with ⟨hs, -⟩ | ⟨-, ⟨w, s2, -, h, -⟩ | ⟨-, h⟩⟩
  · exact hns hs
  · exact key _ _ _ h
  · exact key _ _ _ h

/-- **The shapes at `x := proj y c i`**: from the shape state of `.bind x (.proj y c i) k`, the
function's refined shapes with the projection's shape rule, the shape facts of `k` with `x` bound,
and the bound value's shape at `x`'s declared shape. -/
theorem cellsShape_proj_bind {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x y : Fir.Var} {c : Key.CtorKey} {i : Nat} {k : Own.Plain.Code} {logical : Fir.Val}
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.proj y c i) k))
    (hwf : L.cert.WF)
    (evaluation : Fir.evalRhs F sourceEnv (.proj y c i) = .ok logical) :
    ∃ fs : Fir.Shape.FunShapes, FsRefines fs (L.cert.fn f) ∧
      Fir.Shape.RhsOk F L.cert fs (.proj y c i) (fs.var x) ∧
      CellsCodeOk F L fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs (sourceEnv.insert x logical) ∧
      Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) logical := by
  obtain ⟨fs, href, hco0, henvFs⟩ := hshape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F L.cert fs
      (.bind x (.proj y c i) (Own.Plain.eraseCode k)) := by
    rcases hco0 with hco | ⟨_, _, _, _, _, hcase, _⟩
    · exact hco
    · cases hcase
  generalize Own.Plain.eraseCode k = kc at hcodeOk ⊢
  cases hcodeOk with
  | bind hrhsOk hkOk =>
    have hv := Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk evaluation
    exact ⟨fs, href, hrhsOk, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hv,
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ _ (href.var_le x) hv⟩

/-- **The representation of a projected constructor field**, generic over the layout `L`:
from the operand's representation at a live non-array constructor cell and the projection's
`RhsOk` and dataflow check, field `i` satisfies `ValRepOk` at `x`'s declared shape. -/
theorem cellsShape_proj_field_valRepOk {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x y : Fir.Var} {c : Key.CtorKey} {i : Nat} {k : Own.Plain.Code}
    {fs : Fir.Shape.FunShapes} {ℓ rc : Nat} {m : Own.OMode} {b : Own.Body} {v : Own.RVal}
    (hshape : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.proj y c i) k))
    (hwf : L.cert.WF)
    (hallBoxed : Fir.ShapeInfer.allBoxedTableOk L.cert
      (Fir.ShapeInfer.allBoxedTable L.cert) = true)
    (href : FsRefines fs (L.cert.fn f))
    (hrhsOk : Fir.Shape.RhsOk F L.cert fs (.proj y c i) (fs.var x))
    (hns : F.known.natSucc ≠ some c) (hkey : c ≠ .arr)
    (hyAvail : Γ.avail y = true) (hvy : ownedEnv.get? y = some (.loc ℓ))
    (hcl : H.cell? ℓ = some (.live rc m b)) (hkeyB : b.ctor.key = c)
    (hget : b.fields[i]? = some v) :
    RawW.ValRepOk L.cert (arrRepModel H addresses mem) ((L.cert.fn f).var x) v := by
  have hvyRep : RawW.ValRepOk L.cert (arrRepModel H addresses mem)
      ((L.cert.fn f).var y) (.loc ℓ) := hshape.envRepOk y (.loc ℓ) hyAvail hvy
  have hneArrB : b.ctor ≠ Fir.arrInfo b.fields.length := fun heq =>
    hkey (by rw [← hkeyB, heq]; rfl)
  have hctorLoc : (arrRepModel H addresses mem).asCtor (.loc ℓ) = some (c, b.fields) := by
    simp [arrRepModel, hcl, hneArrB, hkeyB]
  have hnoArrLoc : (arrRepModel H addresses mem).asArr (.loc ℓ) = none := by
    simp [arrRepModel, hcl, hneArrB]
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have hflRhs := hflows.1
  have hprojRule : ∀ {r τ}, Fir.Shape.RhsOk F L.cert fs r τ → r = .proj y c i →
      τ = .any ∨
      (∃ d D fl σ, fs.var y = .data d ∧ L.cert.data? d = some D ∧ (c, fl) ∈ D.ctors ∧
        fl[i]? = some σ ∧ ShapeLeRep σ τ) := by
    intro r τ hr hEq
    induction hr with
    | projData hyD hD hmem hi' =>
      cases hEq
      exact .inr ⟨_, _, _, _, hyD, hD, hmem, hi', ShapeLeRep.refl _⟩
    | projNatLt hs' _ => cases hEq; exact absurd hs' hns
    | projNat hs' _ => cases hEq; exact absurd hs' hns
    | projAny => cases hEq; exact .inl rfl
    | @weaken _ _ τ' _ hle ih =>
      rcases ih hEq with rfl | ⟨d, D, fl, σ, hyD, hD, hmem, hi', hle'⟩
      · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
      · exact .inr ⟨d, D, fl, σ, hyD, hD, hmem, hi',
          ShapeLeRep.trans hle' (ShapeLeRep.of_le hle)⟩
    | _ => cases hEq
  rcases hprojRule hrhsOk rfl with hAny | ⟨d, D, fl, σ, hyD, hD, hmem, hi', hle⟩
  · have hAny0 : (L.cert.fn f).var x = .any :=
      (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
    rw [hAny0] at hflRhs ⊢
    cases hps : Fir.Shape.projShape F L.cert (L.cert.fn f) y c i with
    | none =>
      rw [hps] at hflRhs
      simp only [Bool.and_eq_true] at hflRhs
      have hboxY := RawW.valRepOk_allBoxed hallBoxed hvyRep hflRhs.1
      cases hboxY with
      | arr hA _ _ => rw [hnoArrLoc] at hA; cases hA
      | atom _ hC => rw [hctorLoc] at hC; cases hC
      | ctor _ hC hfsBox =>
        rw [hctorLoc] at hC; cases hC
        exact .any (hfsBox v (List.mem_of_getElem? hget))
    | some σ =>
      rw [hps] at hflRhs
      unfold Fir.Shape.projShape at hps
      cases hvyS : (L.cert.fn f).var y with
      | data d =>
        rw [hvyS] at hps hvyRep
        cases hD' : L.cert.data? d with
        | none => simp [hD'] at hps
        | some D' =>
          dsimp only at hps
          rw [hD'] at hps
          dsimp only at hps
          cases hcf : Fir.Shape.ctorFields D' c with
          | none => simp [hcf] at hps
          | some fl' =>
            rw [hcf] at hps
            cases hvyRep with
            | data hD2 hmem2 _ hC2 hfs2 =>
              rw [hD'] at hD2; cases hD2
              rw [hctorLoc] at hC2; cases hC2
              unfold Fir.Shape.ctorFields at hcf
              cases hf : D'.ctors.find? (·.1 == c) with
              | none => simp [hf] at hcf
              | some pr =>
                simp only [hf, Option.map_some, Option.some.injEq] at hcf
                subst hcf
                have hmPr := List.mem_of_find?_eq_some hf
                have hkPr : pr.1 = c :=
                  beq_iff_eq.mp (List.find?_some
                    (p := fun (z : Key.CtorKey × List Shape.Shape) => z.1 == c) hf)
                have hflEq := hwf d D' hD' c pr.2 _ (hkPr ▸ hmPr) hmem2
                subst hflEq
                exact flowOkRep_sound_rep hallBoxed (ShapeLeRep.to_any σ) hflRhs
                  (valsRepOk_get hfs2 hps hget)
      | natLt _ | word _ => simp [hvyS, beq_false_of_ne hns] at hps
      | any | irr | nat | enum _ | fn _ _ | arr _ _ | inter _ _ =>
        simp [hvyS, beq_false_of_ne hns] at hps
  · have hyD0 : (L.cert.fn f).var y = .data d :=
      (href.var_eq_of_not_natLt y (fun _ h => by rw [hyD] at h; cases h)).symm.trans hyD
    have hcf : Fir.Shape.ctorFields D c = some fl := by
      unfold Fir.Shape.ctorFields
      cases hf : D.ctors.find? (·.1 == c) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf (c, fl) hmem
        simp at this
      | some pr =>
        have hmPr := List.mem_of_find?_eq_some hf
        have hkPr : pr.1 = c :=
          beq_iff_eq.mp (List.find?_some
            (p := fun (z : Key.CtorKey × List Shape.Shape) => z.1 == c) hf)
        have hEq := hwf d D hD c pr.2 fl (hkPr ▸ hmPr) hmem
        simp [hEq]
    have hps : Fir.Shape.projShape F L.cert (L.cert.fn f) y c i = some σ := by
      simp [Fir.Shape.projShape, hyD0, hD, hcf, hi']
    rw [hps] at hflRhs
    rw [hyD0] at hvyRep
    cases hvyRep with
    | data hD2 hmem2 _ hC2 hfs2 =>
      rw [hD] at hD2; cases hD2
      rw [hctorLoc] at hC2; cases hC2
      have hflEq := hwf d D hD c _ fl hmem2 hmem
      subst hflEq
      exact flowOkRep_sound_rep hallBoxed
        (ShapeLeRep.trans hle (ShapeLeRep.of_le (href.var_le x))) hflRhs
        (valsRepOk_get hfs2 hi' hget)

/-- **The representation of `placeNat`'s result** at any shape its natural has. -/
theorem valRepOk_of_placeNat {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {σ : Shape.Shape} {n : Nat} {v : Own.RVal}
    {logical : Fir.Val} (hpl : Own.Plain.placeNat H n = (v, H'))
    (hden : Own.Proof.Den H' v logical)
    (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical) :
    RawW.ValRepOk cert (arrRepModel H' addresses mem) σ v := by
  unfold Own.Plain.placeNat at hpl
  split at hpl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
    have hlog : logical = .lit (.nat n) :=
      (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hden :
        Fir.Val.lit (.nat n) = logical).symm
    subst hlog
    exact valRepOk_of_lit_valOk hval
  · rename_i hlt
    have hge : Own.natCellMin ≤ n := Nat.le_of_not_lt hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
    have hc : (H.alloc .rc (Own.natBody n)).2.cell? H.size =
        some (.live 1 .dyn (Own.natBody n)) := Own.Proof.alloc_cell .rc H (Own.natBody n)
    have hlog : logical = .lit (.nat n) := by
      obtain ⟨r, m, b, hc', hcase⟩ := Own.Proof.den_locN hden
      have hEq : some (Own.Cell.live 1 .dyn (Own.natBody n)) = some (Own.Cell.live r m b) :=
        hc.symm.trans hc'
      cases hEq
      rcases hcase with ⟨n', hn', rfl⟩ | ⟨hnone, -⟩
      · simp [Own.natCell?, Own.natBody, hge] at hn'
        rw [hn']
      · simp [Own.natCell?, Own.natBody, hge] at hnone
    subst hlog
    exact valRepOk_of_natCell hc hval

/-- **The model's step at a projection** on the counted-cells route: the checker's step
(`bindStepN`, the field of a `Nat.succ` under `succSig`), the owned state after the binding, the
roots (the predecessor of a natural is owned by `x`; any other projection keeps the heap and the
roots), the effect at the cells tables over the frame's environment, and the result's
denotation. -/
theorem cells_proj_model {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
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
    {jDuns : Own.Plain.JDun} {x y : Fir.Var} {c : Key.CtorKey} {i : Nat}
    {k : Own.Plain.Code}
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.proj y c i) k) bound function source
      target borrows uniqs retUniq priv rslots slotVals jUniqs sets uniqVars noEnsure duns retDun
      jDuns)
    (fresh : x ∉ live) {logical : Fir.Val}
    (evaluation : Fir.evalRhs F sourceEnv (.proj y c i) = .ok logical) :
    ∃ Γ' v H' owned',
      checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs noEnsure true duns retDun
        jDuns = .ok () ∧
      Own.Plain.bindStepN Γ x (.proj y c i) borrows uniqs F.ctors true duns F.known.natSucc =
        .ok Γ' ∧
      Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
        (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex Δ sourceJoins ownedJoins
        borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs noEnsure duns retDun
        jDuns ∧
      Own.Plain.ReachablePreserved H H' external ∧ Own.Plain.PrivPreserved H H' priv ∧
      ((F.known.natSucc = some c ∧ i = 0 ∧ Own.Plain.SameRefs owned' (v :: roots)) ∨
        (¬ (F.known.natSucc = some c ∧ i = 0) ∧ H' = H ∧ owned' = roots)) ∧
      Own.Plain.evalRhs (ownTables (cellsTablesOf F P pairs slow).base) source.env H
        (.proj y c i) = .ok (v, H') ∧
      Own.Proof.Den H' v logical := by
  obtain ⟨Γ', hb, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  obtain ⟨hy, hx, -⟩ := bindStepN_proj_avail hb
  have pins := Own.Plain.checkBoolPins_sound
    (checkScopedProgramN_ownedParts adm.scopedProgram).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  obtain ⟨u, -, hu, -, -⟩ := before.owned.den y hy
  have hsrc : source.env.get? y = ownedEnv.get? y := (sub y u hu).trans hu.symm
  have hcells : ∀ {v : Own.RVal} {H' : Own.Heap true},
      Own.Plain.evalRhs { ctors := F.ctors, known := F.known } ownedEnv H (.proj y c i) =
        .ok (v, H') →
      Own.Plain.evalRhs (ownTables (cellsTablesOf F P pairs slow).base) source.env H
        (.proj y c i) = .ok (v, H') := by
    intro v H' hev
    rw [evalRhs_proj_env hsrc, cellsTablesOf_base, arrTablesOf_ownTables,
      generate_tables (checkScopedProgramN_generate adm.scopedProgram)]
    exact hev
  have hden : ∀ {v : Own.RVal} {H' : Own.Heap true} {owned' : List Own.RVal},
      Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [x]) Γ'
        (sourceEnv.insert x logical) (ownedEnv.insert x v) owned' lex Δ sourceJoins ownedJoins
        borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs noEnsure duns retDun
        jDuns → Own.Proof.Den H' v logical := by
    intro v H' owned' st
    obtain ⟨v', w', hv', hw', hd⟩ := st.den x hx
    rw [Src.NatMap.get?_insert_self] at hv' hw'
    cases hv'
    cases hw'
    exact hd
  by_cases hs : F.known.natSucc = some c ∧ i = 0
  · obtain ⟨hs1, rfl⟩ := hs
    have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c 0) = some y := by
      simp [Own.Plain.succProj, hs1]
    have hc : Own.Plain.primStep Γ Own.Plain.succSig x [.var y] = .ok Γ' := by
      have h := hb
      unfold Own.Plain.bindStepN at h
      rw [hsp] at h
      exact h
    obtain ⟨v, H', owned', hev, st', reach, hpriv, refs⟩ :=
      Own.Plain.succ_proj_step_refs pins before.owned fresh hs1 hc evaluation
    exact ⟨Γ', v, H', owned', typed, hb, st', reach, hpriv, .inl ⟨hs1, rfl, refs⟩, hcells hev,
      hden st'⟩
  · have hne : (F.known.natSucc == some c && i == 0) = false := by
      cases h : (F.known.natSucc == some c && i == 0)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact absurd h hs
    have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c i) = none := by
      simp only [Own.Plain.succProj, hne, Bool.false_eq_true, ↓reduceIte]
    have hc : Own.Plain.bindStep Γ x (.proj y c i) borrows uniqs F.ctors true = .ok Γ' := by
      have h := hb
      rw [Own.Plain.bindStepN_of_none hsp,
        Own.Plain.bindStep_duns_of_not_call (fun _ _ h => by cases h)] at h
      exact h
    obtain ⟨v, H', owned', hev, st', reach, hpriv, hsame⟩ :=
      Own.Plain.rhs_step_nonprimN_refs pins before.owned fresh (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h; exact .inr hne) hc evaluation
    obtain ⟨rfl, rfl⟩ := hsame y c i rfl
    exact ⟨Γ', v, _, _, typed, hb, st', reach, hpriv, .inr ⟨hs, rfl, rfl⟩, hcells hev,
      hden st'⟩

/-! ## Generic step wrapper -/

/-- **`CellsCursor.step_proj` at `source`**, over plain tables `R`: builds the raw-destination fit
from `keepsRaw` and `FunOk` inside, so no width-dependent predicate is reduced in the row
composition. -/
theorem cells_proj_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {x y : Nat} {c : Key.CtorKey} {i : Nat} {rest' : List Cfg.Instr}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp { source with rest := .bind x (.proj y c i) :: rest' } target)
    {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {bound : Nat} (real : x < bound) (supply : bound ≤ supOf fd)
    (himmT : ∀ z, R.immVar source.fn z =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains z)
    {T : Own.Tables} {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp T ok)
    (hentry : R.base.known.natSucc = some c → R.varWidth source.fn y = none →
      R.immVar source.fn y = false → (R.slow.entry .natPred).isSome = true)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, Own.natCellMin ≤ m → ok (Own.natBody m))
    {fns : IxCC.Rt.Rc.Array.Ops.Fns} (halloc : R.leafAlloc = some fns.alloc)
    (hfns : FnsOk lp fns (.packed .w64))
    {addresses : AddressMap} {H H' : Own.Heap true} {mem : X86.Memory}
    {ext ext' : Nat → Nat} {ctx base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (hbnd : Own.Plain.EnvBounded H.size source.env)
    {v : Own.RVal}
    (model : ProjModel R.base.known source.env H target.env addresses mem ext y c i v H' ext')
    {cert certL : Fir.Shape.ShapeCert} {logical : Fir.Val}
    (hcert : certL = cert)
    (keeps : ∀ w, R.varWidth source.fn x = some w →
      NatCells.keepsRaw w ((cert.fn source.fn).var x) (W.mem source.fn x) = true)
    (hden : Own.Proof.Den H' v logical)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn source.fn).var x) logical)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Lir.Frame) (mem' : X86.Memory) (addresses' : AddressMap) (bump' : Lir.Word)
        (slots' : List Slot) (lists' : Nat → List Lir.Word) (cost : Nat),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) cost
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := rest', env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem H' addresses' mem' ext' ctx base bump' limit regionBytes
        slots' lists' ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := rest', env := source.env.insert x v } after.env) ∨
    FailsHeap lp (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
  subst hcert
  obtain ⟨block, pre, blockLookup, hbody⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.proj y c i) :: rest' })
    lookup cursor
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.proj y c i) ∈ block.body := by
    rw [← hbody]; simp
  have hnw : W.mem source.fn x = false := by
    cases hm : W.mem source.fn x with
    | false => rfl
    | true =>
      have h := hfun.bind block hb x _ hi hm
      cases h
  have hfit : ∀ w, R.varWidth source.fn x = some w →
      ∃ n, v = .lit (.nat n) ∧ n < w.size ∧ n < 2 ^ 63 := by
    intro w hwx
    obtain ⟨n, hn, hlt, h63⟩ := instr_rawFit (keeps w hwx) hden hvalOk
      (fun hm => by rw [hnw] at hm; cases hm)
    exact ⟨n, hn, hlt, h63 hnw⟩
  exact CellsCursor.step_proj
    (source := { source with rest := .bind x (.proj y c i) :: rest' })
    lookup cursor hfun hdefs rfl real supply himmT hcover hentry hinc hu hwrap hp hok huq hnat
    halloc hfns (env.withRest _) hbnd model hfit inv callers

/-! ## Per-activation composition and top-level theorem -/

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}

/-- **`x := proj y c i; k` at one activation**, through `cells_proj_model`, `projModel_of_eval`,
`cells_proj_step`, and `cells_bind_continue`. -/
theorem cells_proj_at (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    {x y : Fir.Var} {c : Key.CtorKey} {i : Nat} {k : Own.Plain.Code}
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.proj y c i) k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins
        (Own.Plain.eraseCode (.bind x (.proj y c i) k)))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  rw [show Own.Plain.eraseCode (.bind x (.proj y c i) k) =
      .bind x (.proj y c i) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_proj]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.proj y c i) (by simp [Fir.Rhs.isArrPrim]) with
    stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧
      Own.Plain.rhsIn (Own.Plain.signatures F) live (.proj y c i) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', v, H', owned', typed, hb, state, reach, hpriv, hcase, heval, hden⟩ :=
    cells_proj_model adm before fresh evaluation
  obtain ⟨hyAvail, -, havailSub⟩ := bindStepN_proj_avail hb
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_proj_binding_lt adm.scopedProgram sourceLookup before.layout
  obtain ⟨t, halloc, hfa⟩ := prog.leaf
  obtain ⟨p, hwrap, hp⟩ := prog.incWrap _ (cellsTablesOf_inc F P pairs slow)
  obtain ⟨tS, wrapId, ll', hok, huq⟩ := prog.uniqWrap _ (cellsTablesOf_unique F P pairs slow)
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_proj P (layoutOf P) (cellsL F P) source.fn x y c i
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.proj y c i) :: rest' })
    lookup cursor
  have hbBlk : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.proj y c i) ∈ block.body := by
    rw [← hbody]; simp
  have hentry := (adm.entrySites source.fn function lookup
    (by rw [cellsTablesOf_slow]; exact adm.libraryOk.1.sharing _ before.user)).2.1
    block hbBlk x y c i hi
  have hnsArr : (cellsTablesOf F P pairs slow).base.known.natSucc ≠ some .arr := by
    rw [cellsTablesOf_base, arrTablesOf_known]
    exact adm.noArrNatSucc
  have hctArr : ∀ info, Fir.CtorInfo.ofKey (cellsTablesOf F P pairs slow).base.ctors .arr ≠
      some info := by
    intro info hof
    rw [cellsTablesOf_base, arrTablesOf_ctors] at hof
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == .arr) with
    | none => simp [hf] at hof
    | some ci =>
      have hany : P.base.ctors.any (·.key == .arr) = true :=
        List.any_eq_true.mpr ⟨ci, List.mem_of_find?_eq_some hf,
          List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
      have hna := adm.noArrCtor
      simp [hany] at hna
  have hkey : c ≠ .arr :=
    CellsCursor.proj_key (source := { source with rest := .bind x (.proj y c i) :: rest' })
      lookup cursor rfl hnsArr hctArr
  have hyNotFused : ¬ Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function y :=
    Rt.Proof.instr_live (T := (cellsTablesOf F P pairs slow).base) blockLookup hbody y
      (by simp [Cfg.Check.rhsVars])
  have hknown : (arrTablesOf P pairs).known =
      (ownTables (cellsTablesOf F P pairs slow).base).known := by
    rw [cellsTablesOf_base]
    rfl
  obtain ⟨ext', hmodel⟩ := projModel_of_eval (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
    hknown before.frame.env hyNotFused hkey heap.arr.ready heap.arr.compatible
    (fun u hu => before.canDup_avail heap.arr.ready hyAvail hu) heval
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  have hallBoxed : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true := by
    rw [cellsL_cert]
    exact hparts.allBoxedOk
  obtain ⟨fs, href, hrhsOk, hcoK, henvK, hvalOk⟩ :=
    cellsShape_proj_bind before.shape hwf evaluation
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  rcases cells_proj_step (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      lookup cursor hfun hdefs real supply himmT prog.entries hentry
      (cellsTablesOf_inc F P pairs slow) (cellsTablesOf_unique F P pairs slow)
      hwrap hp hok huq (fun _ => arrBodyCtorOk_natBody P pairs) halloc hfa
      before.frame.env before.frame.bounded hmodel rfl
      (cells_hkeeps (pairs := pairs) (slow := slow)) hden hvalOk inv callers with
    ⟨after, mem', addresses', bump', slots', lists', cost, hdsts, trace, hcur, hss, henv⟩ |
    failed
  · have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
        fusable (cellsTablesOf F P pairs slow).base (useCounts function) block' = none := by
      intro htail block' hblock'
      subst htail
      rw [blockLookup] at hblock'; cases hblock'
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
      subst hrest'
      cases hf : fusable (cellsTablesOf F P pairs slow).base (useCounts function) block with
      | none => rfl
      | some q =>
        obtain ⟨init, c', a, a'⟩ := q
        exact absurd hf (notFusable_of_last hbody (fun _ _ h => by cases h) init c' a a')
    have hknownEq : (ownTables (cellsTablesOf F P pairs slow).base).known = F.known := by
      rw [cellsTablesOf_base, arrTablesOf_ownTables]
      exact congrArg Own.Tables.known
        (generate_tables (checkScopedProgramN_generate adm.scopedProgram))
    rcases hcase with ⟨hs1, rfl, refs⟩ | ⟨hnotSucc, hHeq, hownedEq⟩
    · rcases hmodel with ⟨-, -, hext', u, n, -, -, -, hpl⟩ | ⟨hneR, -⟩
      · have hlb : LiveBack H H' := by
          have h := hpl
          unfold Own.Plain.placeNat at h
          split at h
          · obtain ⟨-, rfl⟩ := Prod.mk.inj h
            exact LiveBack.refl H
          · obtain ⟨-, rfl⟩ := Prod.mk.inj h
            exact LiveBack.of_alloc H .rc _
        have hbnd' : Own.Plain.Bounded H'.size v := by
          have h := hpl
          unfold Own.Plain.placeNat at h
          split at h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h
            trivial
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            show H.size < (H.alloc .rc (Own.natBody n)).2.size
            rw [Own.Proof.alloc_size]
            omega
        have hcompat : ArrValueCtorOk (arrTablesOf P pairs) v := by
          have h := hpl
          unfold Own.Plain.placeNat at h
          split at h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; trivial
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; trivial
        have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
            (((cellsL F P).cert.fn source.fn).var x) v :=
          valRepOk_of_placeNat hpl hden hvalOk
        have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c 0) = some y := by
          simp [Own.Plain.succProj, hs1]
        have hc : Own.Plain.primStep Γ Own.Plain.succSig x [.var y] = .ok Γ' := by
          have h := hb
          unfold Own.Plain.bindStepN at h
          rw [hsp] at h
          exact h
        have huok : ArrayUniq.UOk Γ'
            (ArrayUniq.stepUniqBind uniqVars x (.proj y c 0) uniqs F.ctors) := by
          obtain ⟨-, rfl⟩ := Own.Plain.primStep_succSig hc
          simp only [ArrayUniq.stepUniqBind]
          exact ((show ArrayUniq.UOk (Γ.cutDunIf true) uniqVars from before.uok).erase x).addOwn x 1
        have inv' := hss.inv
        rw [hext', ← holdRoots_bind (slotVals := slotVals) refs] at inv'
        exact cells_bind_continue (r := .proj y c 0) next sourceLookup before continuation
          bodyScope ⟨fs, href, hcoK, henvK⟩ state typed huok
          (before.projNotIn.of_insert (projOf_primStep hc)
            (projOf_none_of_fresh before.owned fresh).1
            (fun _ hz => ProjNotIn.stepUniqBind_sub hz))
          (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
            rw [rset_primStep hc] at hs; exact hs))
          havailSub heap.arr.ready heap.arr.ordered
          (CellsHeapState.of_slowHeap inv').1 hbnd' (fun _ => hcompat) hvalOk hden hrepOk reach hpriv
          (hss.history hlb.1) hlb hss.kinds
          (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
              exact trace)
          hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
          (fun block' hblock' => match tail with
            | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => FusedDoneCells.of_rest (by simp))
          (fun block' hblock' => match tail with
            | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => TestedWord.of_rest (by simp))
      · exact absurd (by rw [hknownEq]; exact hs1) hneR
    · subst H'
      subst owned'
      rcases hmodel with ⟨hsuccR, rfl, -⟩ | ⟨hnsR, -, hext', -⟩
      · exact absurd ⟨by rw [← hknownEq]; exact hsuccR, rfl⟩ hnotSucc
      · have hnsF : F.known.natSucc ≠ some c := by
          rw [← hknownEq]; exact hnsR
        have hownEv : Own.evalRhs .rc (ownTables (cellsTablesOf F P pairs slow).base)
            source.env H (.proj y c i) = .ok (v, H) := by
          have h := heval
          rw [Own.Plain.evalRhs_proj_of_not_succ _ _ _ (.inr (by simp [beq_false_of_ne hnsR]))] at h
          exact h
        obtain ⟨-, u, hySrc, hcell⟩ := ownProj_ok hownEv
        rcases hcell with ⟨hsuccT, -⟩ | ⟨ℓ, rc, m, b, rfl, hcl, -, hkeyB, hget⟩
        · exact absurd hsuccT hnsR
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
        obtain ⟨u₀, -, hu₀, -, -⟩ := before.owned.den y hyAvail
        have hvyOwn : ownedEnv.get? y = some (.loc ℓ) := by
          have hEq : u₀ = .loc ℓ := Option.some.inj ((sub y u₀ hu₀).symm.trans hySrc)
          rw [← hEq]; exact hu₀
        have hlb : LiveBack H H := LiveBack.refl H
        have hbnd' : Own.Plain.Bounded H.size v := by
          have hlt := Own.Proof.cell?_some hcl
          cases v with
          | lit _ | ctor0 _ | erased => trivial
          | loc ch =>
            have := (heap.arr.ordered ℓ rc m b hcl).2.2.2.2 ch (List.mem_of_getElem? hget)
            show ch < H.size; omega
        have hcompat : ArrValueCtorOk (arrTablesOf P pairs) v :=
          (heap.arr.compatible ℓ rc m b hcl).2 v (List.mem_of_getElem? hget)
        have hrepOk0 : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory)
            (((cellsL F P).cert.fn source.fn).var x) v :=
          cellsShape_proj_field_valRepOk before.shape hwf hallBoxed href hrhsOk hnsF hkey
            hyAvail hvyOwn hcl hkeyB hget
        have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses' mem')
            (((cellsL F P).cert.fn source.fn).var x) v :=
          ValRepOk_preserve heap.arr.ready heap.arr.ordered hss.kinds hlb.2 hrepOk0
            ⟨logical, hden⟩ hbnd'
        have hne : (F.known.natSucc == some c && i == 0) = false := by
          cases h : (F.known.natSucc == some c && i == 0)
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact absurd h hnotSucc
        have hsp : Own.Plain.succProj true F.known.natSucc (.proj y c i) = none := by
          simp only [Own.Plain.succProj, hne, Bool.false_eq_true, ↓reduceIte]
        have hc : Own.Plain.bindStep Γ x (.proj y c i) borrows uniqs F.ctors true = .ok Γ' := by
          have h := hb
          rw [Own.Plain.bindStepN_of_none hsp,
            Own.Plain.bindStep_duns_of_not_call (fun _ _ h => by cases h)] at h
          exact h
        have huok : ArrayUniq.UOk Γ'
            (ArrayUniq.stepUniqBind uniqVars x (.proj y c i) uniqs F.ctors) :=
          before.uok.bindStep
            (show Own.Plain.bindStep Γ x (.proj y c i) borrows uniqs F.ctors = .ok Γ' from hc)
            (fun z hu hi => (before.owned.uniqOk z hu).1 hi)
        have inv' := hss.inv
        rw [hext'] at inv'
        exact cells_bind_continue (r := .proj y c i) next sourceLookup before continuation
          bodyScope ⟨fs, href, hcoK, henvK⟩ state typed huok
          (before.projNotIn.of_bindStep (r := .proj y c i) (nc := true)
            (projOf_none_of_fresh before.owned fresh).1 hc)
          (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
            rw [rset_bindStep (r := .proj y c i) (nc := true) hc] at hs; exact hs))
          havailSub heap.arr.ready heap.arr.ordered
          (CellsHeapState.of_slowHeap inv').1 hbnd' (fun _ => hcompat) hvalOk hden hrepOk reach hpriv
          (hss.history hlb.1) hlb hss.kinds
          (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
              exact trace)
          hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
          (fun block' hblock' => match tail with
            | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => FusedDoneCells.of_rest (by simp))
          (fun block' hblock' => match tail with
            | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
            | _ :: _ => TestedWord.of_rest (by simp))
  · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

/-- **`x := proj y key i; k` on the cells route** (`ProjResultSpec`). -/
theorem cells_proj_result (facts : CellsFunFacts F bodies P pairs slow) :
    ProjResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x y key i adm prog sourceJoins k next H addresses external retUniq priv rslots slotVals
    jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction
    function source target memory context base bump limit regionBytes slots lists callers
    sourceLookup before heap
  exact cells_proj_at facts adm prog next sourceLookup before heap

end

end IxCC.Cfg.Rc.Proof.Array.Cells

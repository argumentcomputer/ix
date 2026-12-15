import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsStepArg
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarAdmission

/-! # Shared steps of the cells row results (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Facts every binding row of the cells induction reads:

* the range of a value the layout keeps raw (`instr_rawFit`);
* the consumed copy of a binding in the cells mode (`cellsConsume_arg`, `cellsConsume_alloc_eq`)
  and the consumed rest past the first instruction (`mapM_cons_ok`);
* the block and the prefix at a cursor (`CellsCursor.body_at`), and the end of a block that a
  non-primitive binding is last in (`notFusable_of_last`);
* a binding's register below the frame bound (`cells_binding_lt`) and the range of a source
  function (`cells_fun_range`);
* availability in the ownership context across a binding (`cctx_*`, `bindCtx_arg_avail'`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- A value at a shape the layout keeps raw at width `sw` is a natural literal below `sw.size`,
given that a word-defined one is a word; one not word-defined is below `2^63`. -/
theorem instr_rawFit {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {v : Own.RVal}
    {w : Fir.Val} {σ : Shape.Shape} {sw : Src.Width} {word : Bool}
    (hk : NatCells.keepsRaw sw σ word = true) (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hword : word = true → NatCells.WordLits.IsWord v) :
    ∃ n, v = .lit (.nat n) ∧ n < sw.size ∧ (word = false → n < 2 ^ 63) := by
  have hle : σ.le (.natLt sw.size) = true := by
    simp only [NatCells.keepsRaw, Bool.and_eq_true] at hk
    exact hk.1
  obtain ⟨n, hn, hin, hcase⟩ := ValOk_of_den_natLt_cells hden hv hle
  cases word with
  | true =>
    obtain ⟨m, -, rfl⟩ := hword rfl
    rcases hcase with h | ⟨-, l, -, -, h, -⟩
    · exact ⟨n, h, hn, fun h => by cases h⟩
    · cases h
  | false =>
    have h63 := (fit_of_keepsRaw hk hden hv n hin).2
    rcases hcase with h | ⟨hge, -⟩
    · exact ⟨n, h, hn, fun _ => h63⟩
    · unfold Own.natCellMin at hge
      omega

/-! ## The position of a binding -/

/-- Consuming a copy in the cells mode keeps it. -/
theorem cellsConsume_arg (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat)
    (a : Fir.Arg) (uniqSets : ArrayUniq.ProgramUniqSets) :
    ArrayNative.consume P l L f (.bind x (.fir (.arg a))) uniqSets true true =
      .ok (.bind x (.fir (.arg a))) := by
  simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

/-- The block a cell-lowering position is in, with the code before the position. -/
theorem CellsCursor.body_at {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target) :
    ∃ block pre, fd.blocks[source.blk]? = some block ∧ pre ++ source.rest = block.body := by
  obtain ⟨otherFd, block, _, _, _, _, _, _, sourceLookup, blockLookup, -, -, -, -, -, -, -, -, -,
    ⟨pre, body⟩, -⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  exact ⟨block, pre, blockLookup, body⟩

/-- A block whose last instruction binds no primitive is not fused. -/
theorem notFusable_of_last {T : Tables} {uses : Src.NatMap Nat} {b : Cfg.Block}
    {pre : List Cfg.Instr} {x : Nat} {r : Own.Rhs}
    (hbody : pre ++ [Cfg.Instr.bind x r] = b.body) (hr : ∀ op as, r ≠ .fir (.prim op as))
    (init : List Cfg.Instr) (c : Lir.Cond) (a a' : Fir.Arg) :
    fusable T uses b ≠ some (init, c, a, a') := by
  intro hf
  obtain ⟨y, op, _, _, heq, -⟩ := fused_last hf hbody
  simp only [Cfg.Instr.bind.injEq] at heq
  exact hr _ _ heq.2

/-- The consumed rest of a frame past its first instruction. -/
theorem mapM_cons_ok {α β ε : Type} {g : α → Except ε β} {a : α} {as : List α} {b : β}
    {rest : List β} (hg : g a = .ok b) (h : (a :: as).mapM g = .ok rest) :
    ∃ rest', as.mapM g = .ok rest' ∧ rest = b :: rest' := by
  cases hm : as.mapM g with
  | error e =>
    simp [List.mapM_cons, hg, hm, bind, Except.bind] at h
  | ok bs =>
    simp only [List.mapM_cons, hg, hm, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at h
    exact ⟨bs, rfl, h.symm⟩

/-- **A pure binding's register is below the frame bound** `funcFirst` (the cells analogue of the
second half of `arrChecked_binding_bounds`). -/
theorem cells_binding_lt {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramN true F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {sourceFd : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFd)
    {env : Own.Env} {joins : List Own.Plain.JEntry} {x : Nat} {rhs : Fir.Rhs}
    {cont : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBind : At F P source env joins (.bind x rhs cont) rslots)
    (pureRhs : Scalar.PureRhs (Own.immRhs rhs)) :
    x < funcFirst bodies source.fn sourceFd := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    _, _, _, _, _, _, _, _⟩ := atBind
  obtain ⟨term, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block
    (checked_source_boundsN checked range sourceLookup lookup) blockLookup
  have member : Cfg.Instr.bind x (Own.immRhs rhs) ∈
      acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.bind x rhs cont) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have binding := List.all_eq_true.mp bound.2.1 _ member
  have ordinary := Scalar.pure_unreserved P.base.size x pureRhs
  have nonReuse := Scalar.pure_nonReuse P.base.size x pureRhs
  have nonEnsureUniq : isEnsureUniqOp P.base.size (.bind x (Own.immRhs rhs)) = false := by
    cases rhs with
    | call _ _ => cases pureRhs
    | _ => simp [Own.immRhs, isEnsureUniqOp]
  simp only [instrBound, ordinary, nonReuse, nonEnsureUniq, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at binding
  exact binding.1

/-- A source function of an admitted compile is a function of the consumed program's range. -/
theorem cells_fun_range {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramN true F bodies P borrows uniqs = true)
    {f : Nat} {sourceFd : Fir.Fun} (sourceLookup : F.fun? f = some sourceFd) :
    f < P.base.size := by
  rw [generate_size (checkScopedProgramN_generate checked)]
  exact checkScopedProgramN_dense checked sourceLookup

/-! ## Copies -/

theorem cctx_setImm_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setImm x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImm, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.getD, Src.NatMap.get?_insert,
    Src.NatMap.get?_erase, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem cctx_setImmUniq_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setImmUniq x).avail z = true) : Γ.avail z = true :=
  cctx_setImm_avail_ne hne hz

theorem cctx_addOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} {n : Nat} (hne : z ≠ x)
    (hz : (Γ.addOwn x n).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem cctx_addUniqOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.addUniqOwn x).avail z = true) : Γ.avail z = true :=
  cctx_addOwn_avail_ne hne hz

theorem cctx_setPbrw_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setPbrw x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setPbrw, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem cctx_take_avail {Γ Γ' : Ctx} {x : Fir.Var} (h : Γ.take x = .ok Γ') :
    Γ.avail x = true := by
  rcases Own.Plain.Ctx.take_ok h with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
  · simp [Own.Plain.Ctx.avail_eq, hi]
  · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens, Src.NatMap.getD, hn]

theorem bindCtx_arg_avail' {Γ Γ' : Ctx} {x : Fir.Var} {a : Fir.Arg}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    (hb : Own.Plain.bindCtx Γ x (.arg a) borrows uniqs ctors = .ok Γ') :
    (∀ y, a = .var y → Γ.avail y = true) ∧
    (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true) := by
  cases a with
  | lit _ | erased =>
    simp only [Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb
    exact ⟨fun _ h => (by cases h), fun z hne hz => cctx_setImmUniq_avail_ne hne hz⟩
  | var y =>
    simp only [Own.Plain.bindCtx] at hb
    split at hb
    · rename_i himm
      simp only [Except.ok.injEq] at hb; subst hb
      refine ⟨fun _ h => (by cases h; simp [Own.Plain.Ctx.avail_eq, himm]), fun z hne hz => ?_⟩
      split at hz
      · exact cctx_setImmUniq_avail_ne hne hz
      · exact cctx_setImm_avail_ne hne hz
    · split at hb
      · rename_i hp
        simp only [Except.ok.injEq] at hb; subst hb
        simp only [Bool.and_eq_true] at hp
        exact ⟨fun _ h => (by cases h; simp [Own.Plain.Ctx.avail_eq, hp.2]),
          fun z hne hz => cctx_setPbrw_avail_ne hne hz⟩
      · obtain ⟨Γ₁, htake, hret⟩ := Own.Plain.except_bind_ok hb
        have hΓ' := Own.Plain.except_pure_ok hret; subst hΓ'
        have hyAvail : Γ.avail y = true := cctx_take_avail htake
        refine ⟨fun _ h => (by cases h; exact hyAvail), fun z hne hz => ?_⟩
        have hz1 : Γ₁.avail z = true := by
          split at hz
          · exact cctx_addUniqOwn_avail_ne hne hz
          · exact cctx_addOwn_avail_ne hne hz
        exact (Own.Plain.Ctx.take_weaker htake).avail hz1


/-- Consuming an allocation in the cells mode is consuming it in the default mode. -/
theorem cellsConsume_alloc_eq (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat)
    (c : Fir.CtorInfo) (args : List Fir.Arg) (kind : Own.Kind)
    (uniqSets : ArrayUniq.ProgramUniqSets) :
    ArrayNative.consume P l L f (.bind x (.alloc c args kind)) uniqSets true true =
      ArrayNative.consume P l L f (.bind x (.alloc c args kind)) uniqSets true := rfl

end IxCC.Cfg.Rc.Proof.Array.Cells

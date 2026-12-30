import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarRaw
import IxCC.Rt.Proof.Fused
import IxCC.Rt.Proof.Prune
import IxCC.Lir.Proof.Split
import IxCC.Rt.Rc.Array.Proof.ArrKinds
import IxCC.Fir.Proof.Shape
import IxCC.Own.Proof.Heap

/-! # Width-Parametric `Rt.LowerRaw` Layout/Cursor Layer & `ValRepOk` Heap Preservation

Provides two self-contained building blocks for the certified RC array route:

1. **`Rt.LowerRaw` layout, program, and cursor layer**:
   - `restActRaw`, `mono_instrRaw`, `mono_instrsRaw`, `mono_chainRaw`, `mono_chainOrRaw`,
     `mono_switchRaw`, `mono_fusedSwitchRaw`, `mono_termRaw`, `mono_fusedEndRaw`,
     `mono_blockCodeRaw`, `restRaw_cons`, `restRaw_grows`, `restRaw_body`;
   - `LoweredRaw`, `chunksRaw_spec`, `functionRaw'_lowered`, `functionRaw_spec`,
     `functionsRaw_spec`, `functionRaw_params`, `functionRaw_pruned`, `pruned_split_raw`;
   - `CursorRaw` with `withEnvs`, `head`, `step_arg`, `step_word`, `step_prim_nonWord`,
     `step_call` (all 4 `(R.varWidth f x, R.retWidth g)` delivery cases + `withCoercedArgs`),
     `step_alloc`, and `step_proj`.

2. **`arrRepModel`, `ValRepOk` heap preservation, and `arrLayoutOk_parts`**:
   - `cellShapeElemKind` & `arrRepModel`;
   - `ValRepOk_liveArrKind`, `ValRepOk_allBoxed_liveArrKind`;
   - `ValRepOk_preserve`, `AllBoxed_preserve` (plus monotone-heap corollaries);
   - `ValOk_of_den_natLt`;
   - `ArrLayoutOkParts` & `arrLayoutOk_parts`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Rt IxCC.Rt.Lower IxCC.Rt.Proof IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Lir (Word VReg)
open IxCC.Src (NatMap)

/-! ## Section 1: `Rt.LowerRaw` Monotonicity & `restActRaw` -/

private theorem withCoercedArgs_mono {f : Fir.FunId} {R : LowerRaw.RawTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    (hk : ∀ las, Mono (k las)) {st st' : St}
    (h : (LowerRaw.withCoercedArgs f R ws as k).run st = .ok (true, st'))
    (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ Open st' := by
  rcases withCoercedArgs_run h with ⟨las, st₁, hco, _, hrun⟩ | ⟨_, _, hf, _⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs f R ws as hco hl ho
    obtain ⟨hg2, hl2, ho2⟩ := hk las hrun hl1 ho1
    exact ⟨hg1.trans hg2, hl2, ho2⟩
  · cases hf

private theorem withCoercedArgs_false {f : Fir.FunId} {R : LowerRaw.RawTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St}
    (h : (LowerRaw.withCoercedArgs f R ws as k).run st = .ok (false, st'))
    (hl : Labels st) (ho : Open st) :
    ∃ s, Grows st s ∧ Labels s ∧ Open s ∧ st' = closeSt s (.fail .natOverflow) := by
  rcases withCoercedArgs_run h with ⟨_, _, _, ht, _⟩ | ⟨st₁, hco, _, rfl⟩
  · cases ht
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs f R ws as hco hl ho
    exact ⟨st₁, hg1, hl1, ho1, rfl⟩

private theorem proj_mono (f : Fir.FunId) (T : Tables) (x y : Nat) (c : Key.CtorKey) (i : Nat) :
    Mono (Lower.proj f T x y c i) := by
  intro st _ st' h hl ho
  rcases proj_run h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact ⟨grows_acc _ _ (Nat.le_refl _), labels_acc _ _ hl, open_acc _ _ ho⟩
  · exact ⟨grows_acc _ _ (Nat.le_refl _), labels_acc _ _ hl, open_acc _ _ ho⟩

private theorem mono_temp (r : Lir.Rhs) : Mono (Lower.temp r) := by
  unfold Lower.temp assign
  exact Mono.bind' Mono.freshReg' fun _ => Mono.bind' (Mono.emit' _) fun _ => Mono.pure' _

private theorem mono_natRaw64 (f : Fir.FunId) (x : Nat) (checked : Bool) (op : Lam.Prim)
    (las : List Lir.Arg) : Mono (LowerRaw.natRaw64 f x checked op las) := by
  cases op with
  | natAdd =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      split
      · exact Mono.check' _ _
      · unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natMul =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      split
      · split
        · exact Mono.bind' (Mono.check' _ _) fun _ => by unfold assign; exact Mono.emit' _
        · exact Mono.check' _ _
      · unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natLand | natLor | natXor =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]; unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natSub =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      exact Mono.bind' (mono_temp _) fun _ => by unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natDiv =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · cases b with
      | imm k =>
        dsimp only [LowerRaw.natRaw64]
        split <;> (unfold assign; exact Mono.emit' _)
      | v y =>
        dsimp only [LowerRaw.natRaw64]
        exact mono_divModRawW .w64 x .udiv false a (.v y)
    · cases b <;> exact Mono.throw' _
  | natMod =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · cases b with
      | imm k =>
        dsimp only [LowerRaw.natRaw64]
        split <;> (unfold assign; exact Mono.emit' _)
      | v y =>
        dsimp only [LowerRaw.natRaw64]
        exact mono_divModRawW .w64 x .urem true a (.v y)
    · cases b <;> exact Mono.throw' _
  | natPred =>
    rcases las with _ | ⟨a, _ | ⟨_, _⟩⟩
    · exact Mono.throw' _
    · dsimp only [LowerRaw.natRaw64]
      exact Mono.bind' (mono_temp _) fun _ => by unfold assign; exact Mono.emit' _
    · exact Mono.throw' _
  | natShr =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact Mono.throw' _
    · exact Mono.throw' _
    · cases b with
      | imm k =>
        dsimp only [LowerRaw.natRaw64]
        split <;> (unfold assign; exact Mono.emit' _)
      | v y =>
        dsimp only [LowerRaw.natRaw64]
        exact Mono.bind' (mono_temp _) fun _ => by unfold assign; exact Mono.emit' _
    · cases b <;> exact Mono.throw' _
  | _ => exact Mono.throw' _

private theorem mono_natRaw64At (f : Fir.FunId) (x : Nat) (checked : Bool) (cap : Option Word)
    (op : Lam.Prim) (las : List Lir.Arg) : Mono (LowerRaw.natRaw64At f x checked cap op las) := by
  unfold LowerRaw.natRaw64At
  split
  · split
    · exact Mono.bind' (Mono.check' _ _) fun _ => by unfold assign; exact Mono.emit' _
    · exact mono_natRaw64 f x _ _ _
  · exact mono_natRaw64 f x _ _ _

/-- **An instruction under `LowerRaw` that continues its block keeps it open and grows the chunk.** -/
theorem mono_instrRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {i : Cfg.Instr} {st st' : St}
    (h : (LowerRaw.instrRaw f R i).run st = .ok (true, st')) (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ Open st' := by
  match i, h with
  | .bind x (.fir (.arg a)), h =>
    refine withCoercedArgs_mono (fun las => ?_) h hl ho
    rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩
    · exact Mono.pure' _
    · unfold assign; exact Mono.emit' _
    · exact Mono.pure' _
  | .bind x (.fir (.prim (.word w op) as)), h =>
    refine withCoercedArgs_mono (fun las => ?_) h hl ho
    split
    · exact mono_wordRawW f x w op las
    · exact Mono.bind' Mono.freshReg' fun r =>
        Mono.bind' (mono_wordRawW f r w op las) fun _ =>
          mono_deliverRaw x none (op.resultWidth w) (.v r)
  | .bind x (.fir (.prim op as)), h =>
    cases op with
    | word w o =>
      refine withCoercedArgs_mono (fun las => ?_) h hl ho
      split
      · exact mono_wordRawW f x w o las
      · exact Mono.bind' Mono.freshReg' fun r =>
          Mono.bind' (mono_wordRawW f r w o las) fun _ =>
            mono_deliverRaw x none (o.resultWidth w) (.v r)
    | _ =>
      dsimp only [LowerRaw.instrRaw] at h
      split at h
      · split at h
        · refine withCoercedArgs_mono (fun las => ?_) h hl ho
          rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
          · exact Mono.pure' _
          · exact Mono.pure' _
          · cases R.base.bools with
            | none => exact Mono.throw' _
            | some te => unfold assign; exact Mono.emit' _
          · exact Mono.pure' _
        · exact withCoercedArgs_mono (fun las => primitive_mono f R.base x _ las) h hl ho
      · split at h
        · exact withCoercedArgs_mono (fun las => mono_natRaw64At f x _ _ _ las) h hl ho
        · refine withCoercedArgs_mono (fun las => ?_) h hl ho
          split
          · exact Mono.bind' Mono.freshReg' fun t =>
              Mono.bind' (primitive_mono f R.base t _ las) fun _ => by
                unfold assign; exact Mono.emit' _
          · exact primitive_mono f R.base x _ las
  | .bind x (.fir (.call g as)), h =>
    refine withCoercedArgs_mono (fun las => ?_) h hl ho
    split
    · exact Mono.emit' _
    · exact Mono.emit' _
    · exact Mono.bind' Mono.freshReg' fun t =>
        Mono.bind' (Mono.emit' _) fun _ => by unfold assign; exact Mono.emit' _
    · exact Mono.bind' Mono.freshReg' fun t =>
        Mono.bind' (Mono.emit' _) fun _ => mono_deliverRaw x none _ (.v t)
  | .bind _ (.fir (.ctor ..)), h =>
    simp [LowerRaw.instrRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind,
      bind, StateT.run] at h
  | .bind _ (.fir (.proj ..)), h =>
    simp [LowerRaw.instrRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind,
      bind, StateT.run] at h
  | .bind x (.alloc c as _), h =>
    exact withCoercedArgs_mono (fun las => alloc_mono f R.base x c las) h hl ho
  | .bind x (.proj y c i), h =>
    dsimp only [LowerRaw.instrRaw] at h
    split at h
    · split at h
      · cases hwx : R.varWidth f x with
        | some _ =>
          simp only [hwx] at h
          obtain ⟨_, st1, hass, hpure⟩ := run_bind h
          obtain ⟨hg1, hl1, ho1⟩ := (by unfold assign; exact Mono.emit' _ : Mono (assign x _)) hass hl ho
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
          obtain ⟨-, rfl⟩ := hpure
          exact ⟨hg1, hl1, ho1⟩
        | none =>
          simp only [hwx] at h
          obtain ⟨t, st0, ht, hrest⟩ := run_bind h
          obtain ⟨hg0, hl0, ho0⟩ := Mono.freshReg' ht hl ho
          obtain ⟨_, st1, hass, hrest1⟩ := run_bind hrest
          obtain ⟨hg1, hl1, ho1⟩ := (by unfold assign; exact Mono.emit' _ : Mono (assign t _)) hass hl0 ho0
          obtain ⟨_, st2, hdel, hpure⟩ := run_bind hrest1
          obtain ⟨hg2, hl2, ho2⟩ := mono_deliverRaw x none _ (.v t) hdel hl1 ho1
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
          obtain ⟨-, rfl⟩ := hpure
          exact ⟨(hg0.trans hg1).trans hg2, hl2, ho2⟩
      · obtain ⟨_, _, hthrow, _⟩ := run_bind h
        exact absurd (by rw [hthrow]; rfl) (throw_not_ok _ _)
    · split at h
      · obtain ⟨t, st0, ht, hrest⟩ := run_bind h
        obtain ⟨hg0, hl0, ho0⟩ := Mono.freshReg' ht hl ho
        obtain ⟨_, st1, hp, hrest1⟩ := run_bind hrest
        obtain ⟨hg1, hl1, ho1⟩ := proj_mono f R.base t y c i hp hl0 ho0
        obtain ⟨_, st2, hass, hpure⟩ := run_bind hrest1
        obtain ⟨hg2, hl2, ho2⟩ := (by unfold assign; exact Mono.emit' _ : Mono (assign x _)) hass hl1 ho1
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
        obtain ⟨-, rfl⟩ := hpure
        exact ⟨(hg0.trans hg1).trans hg2, hl2, ho2⟩
      · obtain ⟨_, st1, hp, hpure⟩ := run_bind h
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
        obtain ⟨-, rfl⟩ := hpure
        exact proj_mono f R.base x y c i hp hl ho

/-- When `LowerRaw.instrRaw` returns `false`, it ran `coerceArgs` into an open state `s` and closed
`s` with `.fail .natOverflow`. -/
theorem instrRaw_false {f : Fir.FunId} {R : LowerRaw.RawTables} {i : Cfg.Instr} {st st' : St}
    (h : (LowerRaw.instrRaw f R i).run st = .ok (false, st')) (hl : Labels st) (ho : Open st) :
    ∃ s, Grows st s ∧ Labels s ∧ Open s ∧ st' = closeSt s (.fail .natOverflow) := by
  match i, h with
  | .bind _ (.fir (.arg _)), h => exact withCoercedArgs_false h hl ho
  | .bind _ (.fir (.prim (.word _ _) _)), h => exact withCoercedArgs_false h hl ho
  | .bind _ (.fir (.prim op _)), h =>
    cases op with
    | word _ _ => exact withCoercedArgs_false h hl ho
    | _ =>
      dsimp only [LowerRaw.instrRaw] at h
      split at h
      · split at h
        · exact withCoercedArgs_false h hl ho
        · exact withCoercedArgs_false h hl ho
      · split at h
        · exact withCoercedArgs_false h hl ho
        · exact withCoercedArgs_false h hl ho
  | .bind _ (.fir (.call _ _)), h => exact withCoercedArgs_false h hl ho
  | .bind _ (.fir (.ctor ..)), h =>
    simp [LowerRaw.instrRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind,
      bind, StateT.run] at h
  | .bind _ (.fir (.proj ..)), h =>
    simp [LowerRaw.instrRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind,
      bind, StateT.run] at h
  | .bind _ (.alloc _ _ _), h => exact withCoercedArgs_false h hl ho
  | .bind x (.proj _ _ _), h =>
    dsimp only [LowerRaw.instrRaw] at h
    split at h
    · split at h
      · cases hwx : R.varWidth f x with
        | some _ =>
          simp only [hwx] at h
          obtain ⟨_, _, _, h2⟩ := run_bind h
          simp [StateT.run, pure, StateT.pure, Except.pure] at h2
        | none =>
          simp only [hwx] at h
          obtain ⟨_, _, _, h1⟩ := run_bind h
          obtain ⟨_, _, _, h2⟩ := run_bind h1
          obtain ⟨_, _, _, h3⟩ := run_bind h2
          simp [StateT.run, pure, StateT.pure, Except.pure] at h3
      · obtain ⟨_, _, hthrow, _⟩ := run_bind h
        exact absurd (by rw [hthrow]; rfl) (throw_not_ok _ _)
    · split at h
      · obtain ⟨_, _, _, h1⟩ := run_bind h
        obtain ⟨_, _, _, h2⟩ := run_bind h1
        obtain ⟨_, _, _, h3⟩ := run_bind h2
        simp [StateT.run, pure, StateT.pure, Except.pure] at h3
      · obtain ⟨_, _, _, h2⟩ := run_bind h
        simp [StateT.run, pure, StateT.pure, Except.pure] at h2

theorem instrsRaw_cons_run {f : Fir.FunId} {R : LowerRaw.RawTables} {i : Cfg.Instr}
    {is : List Cfg.Instr} {st st' : St} {b : Bool}
    (h : (LowerRaw.instrsRaw f R (i :: is)).run st = .ok (b, st')) :
    ∃ b₁ st₁, (LowerRaw.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ (LowerRaw.instrsRaw f R is).run st₁ = .ok (b, st')) ∨
       (b₁ = false ∧ b = false ∧ st' = st₁)) := by
  simp only [LowerRaw.instrsRaw] at h
  obtain ⟨b₁, st₁, h₁, h₂⟩ := run_bind h
  refine ⟨b₁, st₁, h₁, ?_⟩
  cases b₁ with
  | true => exact .inl ⟨rfl, h₂⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h₂
    exact .inr ⟨rfl, h₂.1.symm, h₂.2.symm⟩

/-- **A list of instructions under `LowerRaw` grows the chunk**; if it returns `true`, the block
stays open; if `false`, it closed some intermediate open state with `.fail .natOverflow`. -/
theorem mono_instrsRaw {f : Fir.FunId} {R : LowerRaw.RawTables} :
    ∀ {is : List Cfg.Instr} {st st' : St} {b : Bool},
      (LowerRaw.instrsRaw f R is).run st = .ok (b, st') → Labels st → Open st →
      Grows st st' ∧ (b = true → Labels st' ∧ Open st') ∧
      (b = false → ∃ s, Grows st s ∧ Labels s ∧ Open s ∧ st' = closeSt s (.fail .natOverflow))
  | [], st, st', b, h, hl, ho => by
    simp only [LowerRaw.instrsRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, fun _ => ⟨hl, ho⟩, fun h => by cases h⟩
  | i :: is, st, st', b, h, hl, ho => by
    obtain ⟨b₁, st₁, h₁, ⟨rfl, h₂⟩ | ⟨rfl, rfl, rfl⟩⟩ := instrsRaw_cons_run h
    · obtain ⟨hg₁, hl₁, ho₁⟩ := mono_instrRaw h₁ hl ho
      obtain ⟨hg₂, hb₂, hf₂⟩ := mono_instrsRaw h₂ hl₁ ho₁
      refine ⟨hg₁.trans hg₂, hb₂, fun hb => ?_⟩
      obtain ⟨s, hgs, hls, hos, rfl⟩ := hf₂ hb
      exact ⟨s, hg₁.trans hgs, hls, hos, rfl⟩
    · obtain ⟨s, hgs, hls, hos, rfl⟩ := instrRaw_false h₁ hl ho
      exact ⟨hgs.trans (grows_close hos _), (fun h => by cases h), fun _ => ⟨s, hgs, hls, hos, rfl⟩⟩

private theorem coerceAt_keys_raw (f : Fir.FunId) (R : LowerRaw.RawTables)
    (want : Option Src.Width) (a : Fir.Arg) {s1 s2 : St} {o : Option Lir.Arg}
    (h : (LowerRaw.coerceAt f R want a).run s1 = .ok (o, s2)) (_hl : Labels s1) (_ho : Open s1) :
    NewKeys s1 s2 ∧ (s2.cur = s1.cur ∨ s1.next ≤ s2.cur) := by
  -- `toRaw` only modifies `acc`/`fresh`; `toTagged` only modifies `acc`/`fresh` or uses `checked64`
  -- which closes `s1.cur` and opens `s1.next + 1` while inserting `s1.next`.
  cases want with
  | some w =>
    simp only [LowerRaw.coerceAt] at h
    cases a with
    | var y =>
      cases hvy : R.varWidth f y with
      | some sw =>
        simp only [LowerRaw.toRaw, hvy, StateT.run, pure] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun hj => .inl hj, .inl rfl⟩
      | none =>
        simp only [LowerRaw.toRaw, hvy, bin, temp, assign, emit, freshReg, StateT.run, bind,
          pure, modify, modifyGet, MonadStateOf.modifyGet] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun hj => .inl hj, .inl rfl⟩
    | lit l =>
      cases l with
      | nat n =>
        simp only [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun hj => .inl hj, .inl rfl⟩
      | str s =>
        simp [LowerRaw.toRaw, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind,
          bind, StateT.run] at h
    | erased =>
      simp only [LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨fun hj => .inl hj, .inl rfl⟩
  | none =>
    simp only [LowerRaw.coerceAt] at h
    cases a with
    | var y =>
      cases hvy : R.varWidth f y with
      | none =>
        simp only [LowerRaw.toTagged, hvy, StateT.run, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun hj => .inl hj, .inl rfl⟩
      | some sw =>
        cases sw with
        | w8 | w16 | w32 =>
          simp only [LowerRaw.toTagged, hvy, retag, temp, assign, emit, freshReg, StateT.run,
            bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨fun hj => .inl hj, .inl rfl⟩
        | w64 =>
          simp only [LowerRaw.toTagged, hvy] at h
          obtain ⟨t, stA, ht, hchk⟩ := run_bind h
          have hfr : freshReg.run s1 = .ok (s1.fresh, { s1 with fresh := s1.fresh + 1 }) := rfl
          rw [hfr] at ht
          simp only [Except.ok.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          obtain ⟨_, stB, hchk', hp⟩ := run_bind hchk
          rw [checked64_state] at hchk'
          simp only [Except.ok.injEq, Prod.mk.injEq] at hchk'
          obtain ⟨-, rfl⟩ := hchk'
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hp
          obtain ⟨-, rfl⟩ := hp
          refine ⟨fun {j b} hj => ?_, .inr (by simp [CheckSt])⟩
          simp only [CheckSt, NatMap.get?_insert] at hj
          split at hj
          · rename_i heq; exact .inr (.inl heq)
          · split at hj
            · rename_i heq; exact .inr (.inr (by omega))
            · exact .inl hj
    | lit l =>
      simp only [LowerRaw.toTagged, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift,
        bind, Except.bind] at h
      cases hop : Lower.operand f (.lit l) with
      | error e => simp [hop] at h
      | ok _ =>
        simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨fun hj => .inl hj, .inl rfl⟩
    | erased =>
      simp only [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
        monadLift, StateT.lift, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨fun hj => .inl hj, .inl rfl⟩

private theorem coerceArgs_keys_raw (f : Fir.FunId) (R : LowerRaw.RawTables) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {s1 s2 : St} {o : Option (List Lir.Arg)},
      (LowerRaw.coerceArgs f R ws as).run s1 = .ok (o, s2) → Labels s1 → Open s1 →
      NewKeys s1 s2 ∧ (s2.cur = s1.cur ∨ s1.next ≤ s2.cur)
  | _, [], s1, s2, _, h, _, _ => by
    simp only [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun hj => .inl hj, .inl rfl⟩
  | ws, a :: as, s1, s2, _, h, hl, ho => by
    simp only [LowerRaw.coerceArgs] at h
    obtain ⟨oa, sM, h1, h2⟩ := run_bind h
    obtain ⟨hg1, hlM, hoM⟩ := mono_coerceAt f R (ws.headD none) a h1 hl ho
    obtain ⟨hk1, hc1⟩ := coerceAt_keys_raw f R (ws.headD none) a h1 hl ho
    cases oa with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact ⟨hk1, hc1⟩
    | some la =>
      obtain ⟨oas, s3, h3, hp⟩ := run_bind h2
      obtain ⟨hk2, hc2⟩ := coerceArgs_keys_raw f R h3 hlM hoM
      have hs2 : s2 = s3 := by
        cases oas <;>
          (simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hp; exact hp.2.symm)
      subst hs2
      refine ⟨fun {j b} hj => ?_, ?_⟩
      · rcases hk2 hj with hM | rfl | hge
        · exact hk1 hM
        · rcases hc1 with hce | hge
          · exact .inr (.inl hce)
          · exact .inr (.inr hge)
        · exact .inr (.inr (Nat.le_trans hg1.next hge))
      · rcases hc2 with hce | hge
        · rw [hce]; exact hc1
        · exact .inr (Nat.le_trans hg1.next hge)

private theorem edgeRaw_newKeys {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {e : Cfg.Edge}
    {st st' : St} {pe : PEdge}
    (h : (LowerRaw.edgeRaw f R src e).run st = .ok (pe, st')) (hl : Labels st) :
    ∀ (j : Nat) (b : PBlock), st'.done.get? j = some b → st.done.get? j = some b ∨ st.next ≤ j := by
  unfold LowerRaw.edgeRaw at h
  by_cases hb : (e.back == decide (e.target ≤ src)) = true
  · simp only [hb, ↓reduceIte] at h
    cases hnc : LowerRaw.edgeNeedsCoerce R f (R.paramWidths f e.target) e.args with
    | false =>
      simp only [hnc, Bool.not_false, ↓reduceIte] at h
      unfold LowerRaw.edgeDirect at h
      simp only [hb, ↓reduceIte] at h
      cases hop : Lower.operandsAt f ((R.paramWidths f e.target).map Option.isSome) e.args with
      | error _ =>
        simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
          StateT.lift, Except.bind] at h
      | ok o =>
        cases o with
        | some las =>
          simp only [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
            StateT.lift, Except.bind, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact fun _ _ hj => .inl hj
        | none =>
          simp only [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
            StateT.lift, Except.bind, pure, StateT.pure, Except.pure, coldBlock, newLabel, put,
            modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          intro j b hj
          simp only [NatMap.get?_insert] at hj
          split at hj
          · rename_i heq; exact .inr (by omega)
          · exact .inl hj
    | true =>
      simp only [hnc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      let stT : St :=
        { done := st.done, cur := st.next, params := [], acc := [],
          next := st.next + 1, fresh := st.fresh }
      have hstT : (do
          let savedCur ← get
          let tramp ← newLabel
          openAt tramp
          let ok ← LowerRaw.withCoercedArgs f R (R.paramWidths f e.target) e.args
            fun las => close (.jump ⟨.blk e.target, las⟩)
          let _ := ok
          modify fun s => { s with cur := savedCur.cur, params := savedCur.params, acc := savedCur.acc }
          pure (loc tramp) : M PEdge).run st =
          (do
            let ok ← LowerRaw.withCoercedArgs f R (R.paramWidths f e.target) e.args
              fun las => close (.jump ⟨.blk e.target, las⟩)
            let _ := ok
            modify fun s => { s with cur := st.cur, params := st.params, acc := st.acc }
            pure (loc st.next) : M PEdge).run stT := rfl
      rw [hstT] at h
      obtain ⟨ok, stE, hwca, hrest⟩ := run_bind h
      simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hrest
      obtain ⟨-, rfl⟩ := hrest
      have hlT : Labels stT := {
        cur := Nat.lt_succ_self st.next
        done := fun hj => Nat.lt_succ_of_lt (hl.done hj)
      }
      have hoT : Open stT := by
        simp only [Open, stT]
        cases hq : st.done.get? st.next with
        | none => rfl
        | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _)
      intro j b hj
      rcases withCoercedArgs_run hwca with ⟨las, st₁, hco, rfl, hk⟩ | ⟨st₁, hco, rfl, rfl⟩
      · rw [close_run] at hk
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk
        obtain ⟨hk1, hc1⟩ := coerceArgs_keys_raw f R hco hlT hoT
        simp only [NatMap.get?_insert] at hj
        split at hj
        · rename_i heq; subst heq
          rcases hc1 with hce | hge
          · exact .inr (by simp [stT] at hce; omega)
          · exact .inr (by simp [stT] at hge; omega)
        · rcases hk1 hj with h0 | rfl | hge
          · exact .inl h0
          · exact .inr (by simp [stT])
          · exact .inr (by simp [stT] at hge; omega)
      · obtain ⟨hk1, hc1⟩ := coerceArgs_keys_raw f R hco hlT hoT
        simp only [closeSt, NatMap.get?_insert] at hj
        split at hj
        · rename_i heq; subst heq
          rcases hc1 with hce | hge
          · exact .inr (by simp [stT] at hce; omega)
          · exact .inr (by simp [stT] at hge; omega)
        · rcases hk1 hj with h0 | rfl | hge
          · exact .inl h0
          · exact .inr (by simp [stT])
          · exact .inr (by simp [stT] at hge; omega)
  · simp only [Bool.not_eq_true] at hb
    simp [hb, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
      StateT.bind, StateT.run] at h

/-- **A `chainRaw` finishes its open block, grows the chunk, and only closes `st.cur` or fresh
labels `≥ st.next`.** -/
theorem mono_chainRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {x : Lir.Arg} :
    ∀ {tests : List (Lir.Arg × Cfg.Edge)} {els : Cfg.Edge} {st st' : St},
      (LowerRaw.chainRaw f R src x tests els).run st = .ok ((), st') → Labels st → Open st →
      Grows st st' ∧ Labels st' ∧ ¬ Open st' ∧ NewKeys st st'
  | [], els, st, st', h, hl, ho => by
    simp only [LowerRaw.chainRaw] at h
    obtain ⟨pe, st₁, h1, h2⟩ := run_bind h
    rw [close_run] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h2
    subst h2
    obtain ⟨_, hg1, hl1, hc1, _, _, _, ho1, _⟩ := edgeRaw_facts h1 hl
    have hk1 := edgeRaw_newKeys h1 hl
    refine ⟨hg1.trans (grows_close (ho1 ho) _), labels_close hl1 _, not_open_close _ _,
      fun {j b} hj => ?_⟩
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; subst heq; exact .inr (.inl hc1)
    · rcases hk1 j b hj with h0 | hge
      · exact .inl h0
      · exact .inr (.inr hge)
  | [(w, e)], els, st, st', h, hl, ho => by
    simp only [LowerRaw.chainRaw] at h
    obtain ⟨pe, st₁, h1, hrest⟩ := run_bind h
    obtain ⟨pels, st₂, h2, h3⟩ := run_bind hrest
    rw [close_run] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h3
    subst h3
    obtain ⟨_, hg1, hl1, hc1, _, _, _, ho1, _⟩ := edgeRaw_facts h1 hl
    obtain ⟨_, hg2, hl2, hc2, _, _, _, ho2, _⟩ := edgeRaw_facts h2 hl1
    have hk1 := edgeRaw_newKeys h1 hl
    have hk2 := edgeRaw_newKeys h2 hl1
    refine ⟨(hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) _), labels_close hl2 _,
      not_open_close _ _, fun {j b} hj => ?_⟩
    simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; subst heq; exact .inr (.inl (hc2.trans hc1))
    · rcases hk2 j b hj with h1' | hge
      · rcases hk1 j b h1' with h0 | hge'
        · exact .inl h0
        · exact .inr (.inr hge')
      · exact .inr (.inr (Nat.le_trans hg1.next hge))
  | (w, e) :: (w₂, e₂) :: rest, els, st, st', h, hl, ho => by
    simp only [LowerRaw.chainRaw] at h
    obtain ⟨pe, st₁, h1, hrest1⟩ := run_bind h
    obtain ⟨_, hg1, hl1, hc1, _, _, _, ho1, _⟩ := edgeRaw_facts h1 hl
    have hk1 := edgeRaw_newKeys h1 hl
    let st₂ : St := { closeSt { st₁ with next := st₁.next + 1 } (.br .eq x w pe (loc st₁.next)) with
      cur := st₁.next, params := [], acc := [] }
    have hstep : (do
        let l ← newLabel
        close (.br .eq x w pe (loc l))
        openAt l
        LowerRaw.chainRaw f R src x ((w₂, e₂) :: rest) els : M Unit).run st₁ =
        (LowerRaw.chainRaw f R src x ((w₂, e₂) :: rest) els).run st₂ := rfl
    rw [hstep] at hrest1
    have hg12 : Grows st₁ st₂ := {
      next := Nat.le_succ _
      fresh := Nat.le_refl _
      done := fun {j b} hj => by
        simp only [st₂, closeSt, NatMap.get?_insert]
        rw [ite_eq_right (by intro eq; subst eq; rw [ho1 ho] at hj; cases hj)]
        exact hj
      cur := fun _ => .inr
        ⟨{ params := st₁.params, body := st₁.acc.reverse, term := .br .eq x w pe (loc st₁.next) },
         by simp [st₂, closeSt, NatMap.get?_insert], rfl, List.prefix_refl _⟩
    }
    have hl₂ : Labels st₂ := {
      cur := Nat.lt_succ_self st₁.next
      done := fun {j b} hj => by
        simp only [st₂, closeSt, NatMap.get?_insert] at hj
        dsimp only [st₂, closeSt]
        split at hj
        · have := hl1.cur; omega
        · exact Nat.lt_succ_of_lt (hl1.done hj)
    }
    have ho₂ : Open st₂ := by
      simp only [Open, st₂, closeSt, NatMap.get?_insert]
      rw [ite_eq_right (by have := hl1.cur; omega)]
      cases hq : st₁.done.get? st₁.next with
      | none => rfl
      | some b => exact absurd (hl1.done hq) (Nat.lt_irrefl _)
    obtain ⟨hg3, hl3, hno3, hk3⟩ := mono_chainRaw hrest1 hl₂ ho₂
    refine ⟨(hg1.trans hg12).trans hg3, hl3, hno3, fun {j b} hj => ?_⟩
    rcases hk3 hj with h2 | h2 | h2
    · simp only [st₂, closeSt, NatMap.get?_insert] at h2
      split at h2
      · rename_i heq; subst heq; exact .inr (.inl hc1)
      · rcases hk1 j b h2 with h0 | hge
        · exact .inl h0
        · exact .inr (.inr hge)
    · exact .inr (.inr (by simp [st₂] at h2; have := hg1.next; omega))
    · exact .inr (.inr (by simp [st₂, closeSt] at h2; have := hg1.next; omega))

/-- **`chainOrRaw` finishes its open block, grows the chunk, and keeps `NewKeys`.** -/
theorem mono_chainOrRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {x : Lir.Arg}
    {tests : List (Lir.Arg × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (h : (LowerRaw.chainOrRaw f R src x tests d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ ¬ Open st' ∧ NewKeys st st' := by
  cases d with
  | some e => exact mono_chainRaw h hl ho
  | none =>
    simp only [LowerRaw.chainOrRaw] at h
    cases hu : unsnoc tests with
    | some p =>
      rw [hu] at h
      exact mono_chainRaw h hl ho
    | none =>
      rw [hu, close_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      refine ⟨grows_close ho _, labels_close hl _, not_open_close _ _, fun {j b} hj => ?_⟩
      simp only [NatMap.get?_insert] at hj
      split at hj
      · rename_i heq; exact .inr (.inl heq)
      · exact .inl hj

private theorem mapM_switchKindRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {st st' : St} {es : List (KeyKind × Cfg.Edge)},
      (alts.mapM (LowerRaw.switchKindRaw f R src)).run st = .ok (es, st') → st' = st
  | [], st, st', _, h => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact h.2.symm
  | ke :: alts, st, st', _, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨kp, st₁, h1, h2⟩ := run_bind h
    unfold LowerRaw.switchKindRaw at h1
    cases hk : keyKind R.base ke.1 with
    | none =>
      simp [hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
        StateT.run] at h1
    | some k =>
      simp only [hk, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨rest, st₂, h3, h4⟩ := run_bind h2
      have hst2 := mapM_switchKindRaw h3
      subst hst2
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
      exact h4.2.symm

private theorem mapM_edgeRaw_nat {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} :
    ∀ {es : List (KeyKind × Cfg.Edge)} {st st' : St} {es' : List (KeyKind × PEdge)},
      (es.mapM fun p => (do pure (p.1, ← LowerRaw.edgeRaw f R src p.2) : M (KeyKind × PEdge))).run st =
        .ok (es', st') →
      Labels st → Grows st st' ∧ Labels st' ∧ (Open st → Open st')
  | [], st, st', _, h, hl => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨Grows.refl _, hl, id⟩
  | (k, e) :: es, st, st', _, h, hl => by
    simp only [List.mapM_cons] at h
    obtain ⟨p1, st₁, h1, h2⟩ := run_bind h
    obtain ⟨pe, st₁', he, hp1⟩ := run_bind h1
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp1
    obtain ⟨-, rfl⟩ := hp1
    obtain ⟨_, hg1, hl1, _, _, _, _, ho1, _⟩ := edgeRaw_facts he hl
    obtain ⟨rest, st₂, h3, h4⟩ := run_bind h2
    obtain ⟨hg2, hl2, ho2⟩ := mapM_edgeRaw_nat h3 hl1
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    exact ⟨hg1.trans hg2, hl2, ho2 ∘ ho1⟩

private theorem opt_edgeRaw_facts {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat}
    {d : Option Cfg.Edge} {st st' : St} {dd : Option PEdge}
    (h : (d.mapM (LowerRaw.edgeRaw f R src)).run st = .ok (dd, st')) (hl : Labels st) :
    Grows st st' ∧ Labels st' ∧ (Open st → Open st') := by
  cases d with
  | none =>
    simp only [Option.mapM_none, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨Grows.refl _, hl, id⟩
  | some e =>
    simp only [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind,
      Except.bind, pure, Except.pure] at h
    cases he : LowerRaw.edgeRaw f R src e st with
    | error _ => simp [he] at h
    | ok p =>
      obtain ⟨pe, st₁⟩ := p
      simp only [he, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨_, hg, hl', _, _, _, _, ho, _⟩ :=
        edgeRaw_facts (st' := st₁) (by rw [StateT.run, he]) hl
      exact ⟨hg, hl', ho⟩

theorem natSwitchRaw_grows {x : Nat} {es : List (KeyKind × PEdge)}
    {dd : Option PEdge} {st st' : St}
    (h : (Lower.natSwitchRaw x es dd).run st = .ok ((), st')) :
    ∃ t, st' = closeSt st t := by
  unfold Lower.natSwitchRaw at h
  split at h <;> (rw [close_run] at h; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; exact ⟨_, h.symm⟩)

/-- **`switchRaw` grows the chunk.** -/
theorem mono_switchRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src x : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (h : (LowerRaw.switchRaw f R src x alts d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  unfold LowerRaw.switchRaw at h
  obtain ⟨es, st₀, h0, h1⟩ := run_bind h
  have hst0 : st₀ = st := mapM_switchKindRaw h0
  rw [hst0] at h1
  dsimp only at h1
  split at h1
  · split at h1
    · obtain ⟨es', st₁, he1, h2⟩ := run_bind h1
      obtain ⟨hg1, hl1, ho1⟩ := mapM_edgeRaw_nat he1 hl
      obtain ⟨dd, st₂, hd2, h3⟩ := run_bind h2
      obtain ⟨hg2, _, ho2⟩ := opt_edgeRaw_facts hd2 hl1
      split at h3
      · obtain ⟨t, rfl⟩ := natSwitchRaw_grows h3
        exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) t)
      · obtain ⟨t, rfl⟩ := natSwitch_grows h3
        exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) t)
    · obtain ⟨_, _, hthrow, _⟩ := run_bind h1
      exact absurd (by rw [hthrow]; rfl) (throw_not_ok _ _)
  · have hmixed : ∀ (cells imms : List (Lir.Arg × Cfg.Edge)) (dd' : Option Cfg.Edge),
        (do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          LowerRaw.chainOrRaw f R src (← loadTag x) cells dd'
          openAt i
          LowerRaw.chainOrRaw f R src (.v x) imms dd' : M Unit).run st = .ok ((), st') →
        Grows st st' := by
      intro cells imms dd' hm
      have key : (do
          let p ← newLabel
          let i ← newLabel
          close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
          openAt p
          LowerRaw.chainOrRaw f R src (← loadTag x) cells dd'
          openAt i
          LowerRaw.chainOrRaw f R src (.v x) imms dd' : M Unit).run st =
          (do
            LowerRaw.chainOrRaw f R src (.v st.fresh) cells dd'
            openAt (st.next + 1)
            LowerRaw.chainOrRaw f R src (.v x) imms dd' : M Unit).run (mixSt st x) := rfl
      rw [key] at hm
      obtain ⟨_, s₄, hm1, hm2⟩ := run_bind hm
      obtain ⟨_, s₅, hm3, hm4⟩ := run_bind hm2
      rw [openAt_run] at hm3
      cases hm3
      have hl₃ := labels_mixSt hl x
      have ho₃ := open_mixSt hl x
      obtain ⟨hg₄, hl₄, hno₄, hk₄⟩ := mono_chainOrRaw hm1 hl₃ ho₃
      have hl₅ : Labels (wordSt st x s₄) := {
        cur := by have := hg₄.next; simp [wordSt, mixSt, closeSt] at this ⊢; omega
        done := hl₄.done
      }
      have ho₅ : Open (wordSt st x s₄) := by
        simp only [Open, wordSt]
        cases hj : s₄.done.get? (st.next + 1) with
        | none => rfl
        | some b =>
          rcases hk₄ hj with hj' | hj' | hj'
          · simp only [mixSt, closeSt, NatMap.get?_insert] at hj'
            split at hj'
            · have := hl.cur; omega
            · have := hl.done hj'; omega
          · simp [mixSt] at hj'
          · simp [mixSt, closeSt] at hj'
      have hg₅ : Grows s₄ (wordSt st x s₄) := {
        next := Nat.le_refl _
        fresh := Nat.le_refl _
        done := id
        cur := fun h => absurd h hno₄
      }
      obtain ⟨hg₆, -, -, -⟩ := mono_chainOrRaw hm4 hl₅ ho₅
      exact (((grows_mixSt hl ho x).trans hg₄).trans hg₅).trans hg₆
    have hcells : ∀ (cells : List (Lir.Arg × Cfg.Edge)),
        (do LowerRaw.chainOrRaw f R src (← loadTag x) cells none : M Unit).run st = .ok ((), st') →
        Grows st st' := by
      intro cells hc
      have key : (do LowerRaw.chainOrRaw f R src (← loadTag x) cells none : M Unit).run st =
          (LowerRaw.chainOrRaw f R src (.v st.fresh) cells none).run (loadSt st x) := rfl
      rw [key] at hc
      exact (grows_acc _ _ (Nat.le_succ _)).trans
        (mono_chainOrRaw hc (labels_acc _ _ hl) (open_acc _ _ ho)).1
    split at h1
    · exact (mono_chainOrRaw h1 hl ho).1
    · exact hcells _ h1
    · exact hmixed _ _ _ h1

/-- **`fusedSwitchRaw` grows the chunk.** -/
theorem mono_fusedSwitchRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {c : Lir.Cond}
    {la lb : Lir.Arg} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (h : (LowerRaw.fusedSwitchRaw f R src c la lb alts d).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  unfold LowerRaw.fusedSwitchRaw at h
  obtain ⟨te, st₁, h1, h2⟩ := run_bind h
  obtain ⟨fe, st₂, h3, h4⟩ := run_bind h2
  obtain ⟨hg1, hl1, ho1⟩ := opt_edgeRaw_facts h1 hl
  obtain ⟨hg2, _, ho2⟩ := opt_edgeRaw_facts h3 hl1
  obtain ⟨t, rfl, -⟩ := fusedClose_run h4
  exact (hg1.trans hg2).trans (grows_close (ho2 (ho1 ho)) t)

private theorem withCoercedArgs_term_grows {f : Fir.FunId} {R : LowerRaw.RawTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    (hk : ∀ las st st', (k las).run st = .ok ((), st') → Labels st → Open st → Grows st st')
    {st st' : St} {b : Bool}
    (h : (LowerRaw.withCoercedArgs f R ws as k).run st = .ok (b, st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  rcases withCoercedArgs_run h with ⟨las, st₁, hco, _, hrun⟩ | ⟨st₁, hco, _, rfl⟩
  · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs f R ws as hco hl ho
    exact hg1.trans (hk las st₁ st' hrun hl1 ho1)
  · obtain ⟨hg1, _, ho1⟩ := mono_coerceArgs f R ws as hco hl ho
    exact hg1.trans (grows_close ho1 _)

/-- **`termRaw` grows the chunk.** -/
theorem mono_termRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {t : Cfg.Term}
    {st st' : St} (h : (LowerRaw.termRaw f R src t).run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  match t, h with
  | .jump e, h =>
    simp only [LowerRaw.termRaw] at h
    by_cases hb : (e.back == decide (e.target ≤ src)) = true
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨_, st₁, h1, h2⟩ := run_bind h
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      refine withCoercedArgs_term_grows (fun las s1 s2 hr _ ho1 => ?_) h1 hl ho
      rw [close_run] at hr
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
      subst hr
      exact grows_close ho1 _
    · simp only [Bool.not_eq_true] at hb
      simp [hb, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
        StateT.bind, StateT.run] at h
  | .switch x alts d, h => exact mono_switchRaw h hl ho
  | .ret a, h =>
    simp only [LowerRaw.termRaw] at h
    obtain ⟨_, st₁, h1, h2⟩ := run_bind h
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    refine withCoercedArgs_term_grows (fun las s1 s2 hr _ ho1 => ?_) h1 hl ho
    rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩
    · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr; exact Grows.refl _
    · rw [close_run] at hr
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
      subst hr; exact grows_close ho1 _
    · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr; exact Grows.refl _
  | .tcall g as, h =>
    simp only [LowerRaw.termRaw] at h
    obtain ⟨_, st₁, h1, h2⟩ := run_bind h
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    refine withCoercedArgs_term_grows (fun las s1 s2 hr hl1 ho1 => ?_) h1 hl ho
    split at hr
    · rw [close_run] at hr
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
      subst hr; exact grows_close ho1 _
    · rw [close_run] at hr
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
      subst hr; exact grows_close ho1 _
    · obtain ⟨t, sA, hA, hB⟩ := run_bind hr
      obtain ⟨hgA, hlA, hoA⟩ := Mono.freshReg' hA hl1 ho1
      obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
      obtain ⟨hgB, hlB, hoB⟩ := Mono.emit' _ hB1 hlA hoA
      obtain ⟨u, sC, hC1, hC2⟩ := run_bind hB2
      have hbin : Mono (bin .shr (.v t) (.imm 1)) := by unfold bin temp assign; mono
      obtain ⟨hgC, _, hoC⟩ := hbin hC1 hlB hoB
      rw [close_run] at hC2
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hC2
      subst hC2
      exact ((hgA.trans hgB).trans hgC).trans (grows_close hoC _)
    · obtain ⟨t, sA, hA, hB⟩ := run_bind hr
      obtain ⟨hgA, hlA, hoA⟩ := Mono.freshReg' hA hl1 ho1
      obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
      obtain ⟨hgB, hlB, hoB⟩ := Mono.emit' _ hB1 hlA hoA
      obtain ⟨r, sC, hC1, hC2⟩ := run_bind hB2
      obtain ⟨hgC, hlC, hoC⟩ := Mono.freshReg' hC1 hlB hoB
      obtain ⟨_, sD, hD1, hD2⟩ := run_bind hC2
      obtain ⟨hgD, _, hoD⟩ := mono_deliverRaw r none _ (.v t) hD1 hlC hoC
      rw [close_run] at hD2
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hD2
      subst hD2
      exact (((hgA.trans hgB).trans hgC).trans hgD).trans (grows_close hoD _)
  | .trap, h =>
    simp only [LowerRaw.termRaw, close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact grows_close ho _

/-- **`fusedEndRaw` grows the chunk.** -/
theorem mono_fusedEndRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {src : Nat} {b : Cfg.Block}
    {c : Lir.Cond} {a a' : Fir.Arg} {st st' : St}
    (h : (LowerRaw.fusedEndRaw f R src b c a a').run st = .ok ((), st'))
    (hl : Labels st) (ho : Open st) : Grows st st' := by
  unfold LowerRaw.fusedEndRaw at h
  obtain ⟨_, st₁, h1, h2⟩ := run_bind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  refine withCoercedArgs_term_grows (fun las s1 s2 hr hl1 ho1 => ?_) h1 hl ho
  rcases las with _ | ⟨la, _ | ⟨la', _ | ⟨_, _⟩⟩⟩
  · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr; exact Grows.refl _
  · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr; exact Grows.refl _
  · cases ht : b.term with
    | switch _ alts d =>
      simp only [ht] at hr
      exact mono_fusedSwitchRaw hr hl1 ho1
    | jump _ | ret _ | tcall _ _ | trap =>
      simp only [ht] at hr
      exact mono_termRaw hr hl1 ho1
  · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr; exact Grows.refl _

/-- The rest of a block's lowering under `LowerRaw`, from its remaining instructions `is` on. -/
def restActRaw (f : Fir.FunId) (R : LowerRaw.RawTables) (uses : NatMap Nat) (src : Nat)
    (b : Cfg.Block) (is : List Cfg.Instr) : M Unit :=
  match fusable R.base uses b with
  | some (_, c, a, a') => do
    if ← LowerRaw.instrsRaw f R is.dropLast then LowerRaw.fusedEndRaw f R src b c a a'
  | none => do
    if ← LowerRaw.instrsRaw f R is then LowerRaw.termRaw f R src b.term

theorem restRaw_body (f : Fir.FunId) (R : LowerRaw.RawTables) (uses : NatMap Nat) (src : Nat)
    (b : Cfg.Block) :
    restActRaw f R uses src b b.body = LowerRaw.blockCodeRaw f R uses src b := by
  unfold restActRaw LowerRaw.blockCodeRaw
  cases h : fusable R.base uses b with
  | none => rfl
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    obtain ⟨_, _, _, _, hbody, _⟩ := fusable_some h
    simp only [hbody, List.dropLast_concat]

private theorem instrsRaw_then {f : Fir.FunId} {R : LowerRaw.RawTables} {i : Cfg.Instr}
    {is : List Cfg.Instr} {k : M Unit} {st stF : St}
    (h : (do if ← LowerRaw.instrsRaw f R (i :: is) then k : M Unit).run st = .ok ((), stF)) :
    ∃ b₁ st₁, (LowerRaw.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ (do if ← LowerRaw.instrsRaw f R is then k : M Unit).run st₁ = .ok ((), stF)) ∨
       (b₁ = false ∧ stF = st₁)) := by
  obtain ⟨bb, st₂, h₁, h₂⟩ := run_bind h
  obtain ⟨b₁, st₁, h₃, h₄⟩ := instrsRaw_cons_run h₁
  rcases h₄ with ⟨hb₁, h₄⟩ | ⟨hb₁, hbb, hst⟩
  · exact ⟨b₁, st₁, h₃, .inl ⟨hb₁, run_bind_of h₄ h₂⟩⟩
  · subst hbb; subst hst
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h₂
    exact ⟨b₁, st₂, h₃, .inr ⟨hb₁, h₂.2.symm⟩⟩

/-- An instruction under `LowerRaw`, then the rest of the block. -/
theorem restRaw_cons {f : Fir.FunId} {R : LowerRaw.RawTables} {uses : NatMap Nat} {src : Nat}
    {b : Cfg.Block} {i : Cfg.Instr} {is : List Cfg.Instr} {st stF : St}
    (h : (restActRaw f R uses src b (i :: is)).run st = .ok ((), stF))
    (hfused : (fusable R.base uses b).isSome = true → is ≠ []) :
    ∃ b₁ st₁, (LowerRaw.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ (restActRaw f R uses src b is).run st₁ = .ok ((), stF)) ∨
       (b₁ = false ∧ stF = st₁)) := by
  unfold restActRaw at h ⊢
  cases hf : fusable R.base uses b with
  | none => simp only [hf] at h ⊢; exact instrsRaw_then h
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    simp only [hf] at h ⊢
    have hne := hfused (by simp [hf])
    rw [List.dropLast_cons_of_ne_nil hne] at h
    exact instrsRaw_then h

/-- **Whatever remains of a block's lowering under `LowerRaw` grows the chunk.** -/
theorem restRaw_grows {f : Fir.FunId} {R : LowerRaw.RawTables} {uses : NatMap Nat} {src : Nat}
    {b : Cfg.Block} {is : List Cfg.Instr} {st stF : St}
    (h : (restActRaw f R uses src b is).run st = .ok ((), stF))
    (hl : Labels st) (ho : Open st) : Grows st stF := by
  unfold restActRaw at h
  split at h
  · obtain ⟨bb, st₁, h₁, h₂⟩ := run_bind h
    obtain ⟨hg, hb, _⟩ := mono_instrsRaw h₁ hl ho
    cases bb with
    | true =>
      obtain ⟨hl₁, ho₁⟩ := hb rfl
      simp only [↓reduceIte] at h₂
      exact hg.trans (mono_fusedEndRaw h₂ hl₁ ho₁)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h₂
      exact h₂.2 ▸ hg
  · obtain ⟨bb, st₁, h₁, h₂⟩ := run_bind h
    obtain ⟨hg, hb, _⟩ := mono_instrsRaw h₁ hl ho
    cases bb with
    | true =>
      obtain ⟨hl₁, ho₁⟩ := hb rfl
      simp only [↓reduceIte] at h₂
      exact hg.trans (mono_termRaw h₂ hl₁ ho₁)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h₂
      exact h₂.2 ▸ hg

/-- **`blockCodeRaw` grows the chunk.** -/
theorem mono_blockCodeRaw {f : Fir.FunId} {R : LowerRaw.RawTables} {uses : NatMap Nat} {src : Nat}
    {b : Cfg.Block} {st stF : St}
    (h : (LowerRaw.blockCodeRaw f R uses src b).run st = .ok ((), stF))
    (hl : Labels st) (ho : Open st) : Grows st stF := by
  rw [← restRaw_body] at h
  exact restRaw_grows h hl ho

/-! ## Section 2: `LoweredRaw` & Function/Program Layout Lemmas -/

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl max acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => Nat.le_trans (Nat.le_max_left acc x) (foldl_max_ge_init xs (max acc x))

private theorem foldl_max_ge_mem : ∀ {xs : List Nat} {a : Nat}, a ∈ xs → ∀ acc, a ≤ xs.foldl max acc
  | [], _, h, _ => nomatch h
  | x :: xs, a, h, acc => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right acc a) (foldl_max_ge_init xs (max acc a))
    · exact foldl_max_ge_mem hrest (max acc x)

/-- Every block parameter register of `fd` is strictly below `supOf fd`. -/
theorem param_lt_supOf_raw {fd : Cfg.Fun} {i : Nat} {b : Cfg.Block} {p : Nat}
    (hb : fd.blocks[i]? = some b) (hp : p ∈ b.params.map Prod.fst) : p < supOf fd := by
  have hmem : p ∈ fd.blocks.flatMap Cfg.Check.blockDefs :=
    List.mem_flatMap.mpr ⟨b, List.mem_of_getElem? hb, List.mem_append_left _ hp⟩
  have hle : p ≤ maxVar fd := foldl_max_ge_mem hmem 0
  unfold supOf
  omega

/-- A loop-header `PtrEq` guard at Block `1` on the plain-RC `LowerRaw` route. -/
def LoopGuardAtRaw (fd : Cfg.Fun) (F : Lir.Func) (b0 : Cfg.Block) (starts : NatMap Nat) : Prop :=
  mergedOf fd = false ∧ starts.get? 0 = some 1 ∧
  F.blocks[0]? = some { term := .jump { target := 1, args := F.params.map .v } } ∧
  F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length ∧
  ∃ (prefixLen : Nat) (gp : List VReg) (ga gb : VReg),
    gp.Nodup ∧ (∀ p ∈ gp, supOf fd ≤ p) ∧ (∀ q ∈ gp, ∀ p ∈ F.params, p < q) ∧
    gp.length = b0.params.length ∧
    gp.length = prefixLen + 2 ∧ gp[prefixLen]? = some ga ∧ gp[prefixLen + 1]? = some gb ∧
    F.blocks[1]? = some
      { params := gp, body := #[],
        term := .br .eq .w64 (.v ga) (.v gb) ⟨2, []⟩ ⟨3, gp.map .v⟩,
        cold := false }

/-- `LoopGuardAtRaw` is incompatible with Block `1` carrying `b0`'s source parameters. -/
theorem not_loopGuardAtRaw_of_head1 {fd : Cfg.Fun} {F : Lir.Func} {b0 : Cfg.Block}
    {starts : NatMap Nat} {tb : Lir.Block}
    (hb0 : fd.blocks[0]? = some b0)
    (h1 : F.blocks[1]? = some tb) (hp : tb.params = headParams fd 0 b0) :
    ¬ LoopGuardAtRaw fd F b0 starts := by
  intro ⟨hm, _, _, _, _, _, pfx, gp, ga, gb, _, hgpSup, _, _, _, hga, _, hbr1⟩
  rw [h1, Option.some.injEq] at hbr1
  have hgpEq : gp = b0.params.map Prod.fst := by
    have := congrArg Lir.Block.params hbr1
    simpa [hp, headParams, hm] using this.symm
  have hgaMem : ga ∈ gp := List.mem_of_getElem? hga
  have hge := hgpSup ga hgaMem
  have hlt := param_lt_supOf_raw hb0 (hgpEq ▸ hgaMem)
  omega

/-- **What a function's `LowerRaw` lowering lays out** (mirror of `Rt.Proof.Lowered`). -/
structure LoweredRaw (R : LowerRaw.RawTables) (f : Fir.FunId) (fd : Cfg.Fun) (F : Lir.Func)
    (starts : NatMap Nat) : Prop where
  edges : ∀ {i : Nat} {b : Cfg.Block} {e : Cfg.Edge}, fd.blocks[i]? = some b → e ∈ b.term.edges →
    e.back = decide (e.target ≤ i)
  chunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
    (∃ eoff, starts.get? i = some eoff ∧
      (mergedOf fd = false → 0 < i → 2 ≤ eoff) ∧
      (off = eoff ∨ (i = 0 ∧ eoff = 1 ∧ off = 3 ∧ LoopGuardAtRaw fd F b starts))) ∧
    Holds f F off starts C ∧ supOf fd ≤ fr ∧
    (LowerRaw.blockCodeRaw f R (useCounts fd) i b).run (openSt fr (headParams fd i b)) = .ok ((), stF) ∧
    Ext C stF ∧ ¬ Open stF ∧ (mergedOf fd = false → off = 1 → ∀ pb ∈ C, pb.term.noLoc0 = true)
  mono : ∀ {i j oi oj : Nat}, starts.get? i = some oi → starts.get? j = some oj → i ≤ j → oi ≤ oj
  head : ∀ {i : Nat} {b : Cfg.Block} {oi : Nat}, fd.blocks[i]? = some b → starts.get? i = some oi →
    (∃ tb, F.blocks[oi]? = some tb ∧ tb.params = headParams fd i b) ∨
    (i = 0 ∧ oi = 1 ∧ LoopGuardAtRaw fd F b starts ∧
      ∃ tb, F.blocks[3]? = some tb ∧ tb.params = headParams fd 0 b)
  entry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 → ∃ o0, starts.get? 0 = some o0 ∧
    ((mergedOf fd = true ∧ o0 = 0 ∧ F.params = b0.params.map (·.1)) ∨
     (mergedOf fd = false ∧ F.blocks[0]? = some { term := .jump { target := o0, args := F.params.map .v } } ∧
      0 < o0 ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length) ∨
     (∃ pa pb,
       F.blocks[0]? = some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ } ∧
       ((mergedOf fd = true ∧ o0 = 2 ∧ F.params = b0.params.map (·.1)) ∨
        (mergedOf fd = false ∧ F.blocks[2]? = some { term := .jump { target := o0, args := F.params.map .v } } ∧
         2 < o0 ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length))) ∨
     LoopGuardAtRaw fd F b0 starts)

private theorem blockRaw_run (f : Fir.FunId) (R : LowerRaw.RawTables) (uses : NatMap Nat)
    (i : Nat) (e : Bool) (b : Cfg.Block) (fr : Nat) :
    (LowerRaw.blockRaw f R uses i e b).run { fresh := fr } =
      (LowerRaw.blockCodeRaw f R uses i b).run (openSt fr (if e then [] else b.params.map (·.1))) := rfl

/-- **Each Cfg block's chunk under `LowerRaw`**, from the supply threaded so far. -/
theorem chunksRaw_spec {f : Fir.FunId} {R : LowerRaw.RawTables} {uses : NatMap Nat}
    {merged : Bool} :
    ∀ {bs : List Cfg.Block} {k fresh : Nat} {cs : List (List PBlock)} {fresh' : Nat},
      LowerRaw.chunksRaw f R uses merged (bs.zipIdx k) fresh = .ok (cs, fresh') →
      cs.length = bs.length ∧ ∀ {i : Nat} {b : Cfg.Block}, bs[i]? = some b →
        ∃ C fr stF, cs[i]? = some C ∧ fresh ≤ fr ∧
          (LowerRaw.blockCodeRaw f R uses (k + i) b).run
            (openSt fr (if merged && k + i == 0 then [] else b.params.map (·.1))) = .ok ((), stF) ∧
          chunkBlocks f stF = .ok C
  | [], k, fresh, cs, fresh', h => by
    simp only [List.zipIdx_nil, LowerRaw.chunksRaw, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun hb => by simp at hb⟩
  | b :: bs, k, fresh, cs, fresh', h => by
    simp only [List.zipIdx_cons, LowerRaw.chunksRaw, bind, Except.bind] at h
    cases hb : (LowerRaw.blockRaw f R uses k (merged && k == 0) b).run { fresh } with
    | error e => simp [hb] at h
    | ok p =>
      obtain ⟨u, st⟩ := p
      simp only [hb] at h
      cases hC : chunkBlocks f st with
      | error e => simp [hC] at h
      | ok C =>
        simp only [hC] at h
        cases hr : LowerRaw.chunksRaw f R uses merged (bs.zipIdx (k + 1)) st.fresh with
        | error e => simp [hr] at h
        | ok q =>
          obtain ⟨rest, fr'⟩ := q
          simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          rw [blockRaw_run] at hb
          have hg := mono_blockCodeRaw hb (labels_openSt _ _) (open_openSt _ _)
          obtain ⟨hlen, hrest⟩ := chunksRaw_spec hr
          refine ⟨by simp [hlen], fun {i b'} hb' => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
            subst hb'
            exact ⟨C, fresh, st, rfl, Nat.le_refl _, by simpa using hb, hC⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hb'
            obtain ⟨C', fr, stF, hC', hfr, hrun, hcb⟩ := hrest hb'
            refine ⟨C', fr, stF, by simpa using hC', Nat.le_trans hg.fresh hfr, ?_, hcb⟩
            rw [show k + (i + 1) = k + 1 + i by omega]
            exact hrun

private theorem loweredRaw_of {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun} {F : Lir.Func}
    {cs : List (List PBlock)} {sup' fr' first : Nat} {entry body : List Lir.Block}
    (hm : misordered fd = none)
    (hc : LowerRaw.chunksRaw f R (useCounts fd) (mergedOf fd) fd.blocks.zipIdx sup' = .ok (cs, fr'))
    (hno0 : (cs.headD []).all (fun b => b.term.noLoc0) = true)
    (hr : resolveChunks f (chunkStarts first cs).1 cs.zipIdx = .ok body) (hsup : supOf fd ≤ sup')
    (hF : F.blocks = (entry ++ body).toArray) (hfirst : entry.length = first)
    (hentry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 →
      (mergedOf fd = true ∧ first = 0 ∧ F.params = b0.params.map (·.1)) ∨
      (mergedOf fd = false ∧ F.blocks[0]? = some { term := .jump { target := first, args := F.params.map .v } } ∧
        0 < first ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length)) :
    LoweredRaw R f fd F (chunkStarts first cs).1 ∧ cs.length = fd.blocks.length ∧
      ∀ i < cs.length, (chunkStarts first cs).1.get? i = some (chunkOff first cs i) := by
  obtain ⟨hlen, hcs⟩ := chunksRaw_spec (k := 0) hc
  have hst : ∀ i < cs.length, (chunkStarts first cs).1.get? i = some (chunkOff first cs i) := by
    intro i hi
    rw [chunkStarts_get, ite_eq_left hi]
  have hfirstGe : ∀ {i : Nat}, mergedOf fd = false → 0 < i → i < cs.length →
      2 ≤ chunkOff first cs i := by
    intro i hmf hiPos hiLt
    have h0Lt : 0 < fd.blocks.length := by omega
    obtain ⟨b0, hb0⟩ : ∃ b0, fd.blocks[0]? = some b0 := ⟨_, List.getElem?_eq_getElem h0Lt⟩
    have hfirstPos : 0 < first := by
      rcases hentry hb0 with ⟨hmt, _, _⟩ | ⟨_, _, hpos, _, _, _⟩
      · rw [hmf] at hmt; cases hmt
      · exact hpos
    obtain ⟨C0, fr0, stF0, hC0, _, hrun0, hcb0⟩ := hcs hb0
    obtain ⟨hext0, hnoOpen0, -⟩ := chunkBlocks_ok hcb0
    have hg0 := mono_blockCodeRaw hrun0 (labels_openSt _ _) (open_openSt _ _)
    have hC0Pos : 0 < C0.length := by
      rcases hg0.cur (open_openSt _ _) with ⟨_, hopen, _, _⟩ | ⟨pb0, hq, _, _⟩
      · exact absurd hopen hnoOpen0
      · exact (List.getElem?_eq_some_iff.mp (hext0.done hq)).1
    cases hcsL : cs with
    | nil => simp [hcsL] at hiLt
    | cons hd tl =>
      rw [hcsL] at hC0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hC0
      subst hd
      cases i with
      | zero => omega
      | succ i' =>
        simp only [chunkOff, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
  have hchunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
      (∃ eoff, (chunkStarts first cs).1.get? i = some eoff ∧
        (mergedOf fd = false → 0 < i → 2 ≤ eoff) ∧
        (off = eoff ∨ (i = 0 ∧ eoff = 1 ∧ off = 3 ∧ LoopGuardAtRaw fd F b (chunkStarts first cs).1))) ∧
      Holds f F off (chunkStarts first cs).1 C ∧ supOf fd ≤ fr ∧
      (LowerRaw.blockCodeRaw f R (useCounts fd) i b).run (openSt fr (headParams fd i b)) = .ok ((), stF) ∧
      Ext C stF ∧ ¬ Open stF ∧ (mergedOf fd = false → off = 1 → ∀ pb ∈ C, pb.term.noLoc0 = true) := by
    intro i b hb
    obtain ⟨C, fr, stF, hC, hfr, hrun, hcb⟩ := hcs hb
    have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hC).1
    obtain ⟨hext, hno, -⟩ := chunkBlocks_ok hcb
    refine ⟨chunkOff first cs i, C, fr, stF,
      ⟨chunkOff first cs i, hst i hi, fun hmf hiPos => hfirstGe hmf hiPos hi, .inl rfl⟩,
      fun {j b'} hj => ?_, Nat.le_trans hsup hfr, by simpa [headParams] using hrun, hext, hno, ?_⟩
    · obtain ⟨lb, hres, hbody⟩ := resolveChunks_spec (k := 0) hr hC hj
      refine ⟨lb, ?_, ?_⟩
      · rw [Nat.zero_add] at hres
        simpa [NatMap.getD, hst i hi] using hres
      · rw [hF, List.getElem?_toArray, chunkOff, ← hfirst, Nat.add_assoc,
          List.getElem?_append_right (by omega)]
        simpa using hbody
    · intro hmf hoff1 pb hpb
      cases i with
      | zero =>
        cases hcsL : cs with
        | nil => simp [hcsL] at hC
        | cons hd tl =>
          rw [hcsL] at hC hno0
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
          subst hd
          exact (List.all_eq_true.mp hno0) pb hpb
      | succ i' =>
        have hge2 : 2 ≤ chunkOff first cs (i' + 1) := hfirstGe hmf (Nat.zero_lt_succ i') hi
        omega
  refine ⟨⟨fun hb he => misordered_none hm hb he, hchunk, ?_, ?_, ?_⟩, by simpa using hlen, hst⟩
  · intro i j oi oj hi hj hij
    rw [chunkStarts_get] at hi hj
    split at hi
    · split at hj
      · cases hi; cases hj; exact chunkOff_mono first cs hij
      · cases hj
    · cases hi
  · intro i b oi hb hoi
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, _, rfl | ⟨rfl, rfl, rfl, hlg⟩⟩, hH, -, hrun, hext, hno, _⟩ :=
      hchunk hb
    · rw [hoi] at hoff
      cases hoff
      exact .inl (chunk_head hH (mono_blockCodeRaw hrun (labels_openSt _ _) (open_openSt _ _)) hext hno)
    · rw [hoi] at hoff
      cases hoff
      exact .inr ⟨rfl, rfl, hlg, chunk_head hH (mono_blockCodeRaw hrun (labels_openSt _ _) (open_openSt _ _)) hext hno⟩
  · intro b0 hb0
    have h0 : 0 < cs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hb0).1
    refine ⟨first, by simpa [chunkOff] using hst 0 h0, ?_⟩
    rcases hentry hb0 with ⟨h1, h2, h3⟩ | h
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr (.inl h)

/-- A lowered function has no `PtrEq` entry guard or loop-header guard. -/
def LoweredRaw.Unguarded (F : Lir.Func) (starts : NatMap Nat) : Prop :=
  (∀ pa pb, starts.get? 0 ≠ some 0 →
    F.blocks[0]? ≠ some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ }) ∧
  (∀ fd b0, fd.blocks[0]? = some b0 → ¬ LoopGuardAtRaw fd F b0 starts)

/-- `LoopGuardAtRaw` transfers between any two `starts` maps witnessing `LoweredRaw` for the same
function. -/
theorem loopGuardAtRaw_of_lowered {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun}
    {b0 : Cfg.Block} {F : Lir.Func} {starts starts0 : NatMap Nat}
    (hb0 : fd.blocks[0]? = some b0) (layout0 : LoweredRaw R f fd F starts0)
    (hlg : LoopGuardAtRaw fd F b0 starts) :
    LoopGuardAtRaw fd F b0 starts0 := by
  have hstart0 : starts0.get? 0 = some 1 := by
    obtain ⟨o0, ho0, h1 | h2 | ⟨_, _, hbr, _⟩ | h5⟩ := layout0.entry hb0
    · rw [hlg.1] at h1; cases h1.1
    · have hj := h2.2.1
      rw [hlg.2.2.1, Option.some.injEq] at hj
      have ht := congrArg Lir.Block.term hj
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      rw [ht.1]; exact ho0
    · rw [hlg.2.2.1] at hbr; cases hbr
    · exact h5.2.1
  exact ⟨hlg.1, hstart0, hlg.2.2⟩

/-- **`LowerRaw.functionRaw'` lays its function out as `LoweredRaw` says, without a `ptrEq` guard.** -/
theorem functionRaw'_lowered_unguarded {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (h : LowerRaw.functionRaw' R f fd = .ok (params, raw)) (name : String) (conv : Lir.Conv) :
    ∃ starts, LoweredRaw R f fd { name, params, results := 1, blocks := raw.toArray, conv } starts ∧
      LoweredRaw.Unguarded { name, params, results := 1, blocks := raw.toArray, conv } starts := by
  unfold LowerRaw.functionRaw' at h
  cases hb : fd.blocks.head? with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    have hb0 : fd.blocks[0]? = some b0 := by
      cases hbl : fd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
    simp only [hb, bind, Except.bind] at h
    cases hm : misordered fd with
    | some b => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [hm] at h
      generalize hmg : (!fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = mg at h
      have hmerged : mergedOf fd = mg := hmg
      generalize hsup : max fd.vars (maxVar fd + 1) = sup at h
      have hsupOf : supOf fd = sup := hsup
      cases mg with
      | true =>
        simp only [↓reduceIte] at h
        cases hc : LowerRaw.chunksRaw f R (useCounts fd) true fd.blocks.zipIdx sup with
        | error e => simp [hc] at h
        | ok v =>
          obtain ⟨cs, fr'⟩ := v
          simp only [hc] at h
          cases hno0 : (cs.headD []).all (fun b => b.term.noLoc0) with
          | false =>
            rw [hno0] at h
            simp [throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            rw [hno0] at h
            simp only [↓reduceIte, pure, Except.pure] at h
            cases hr : resolveChunks f (chunkStarts 0 cs).1 cs.zipIdx with
            | error e => simp [hr] at h
            | ok body =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hres := loweredRaw_of
                (F := { name, params := b0.params.map (·.1), results := 1, blocks := body.toArray, conv })
                (entry := []) (first := 0) hm (by rw [hmerged]; exact hc) hno0 hr
                (Nat.le_of_eq hsupOf) rfl rfl (fun {b0'} hb0' => by
                  rw [hb0] at hb0'; cases hb0'; exact .inl ⟨hmerged, rfl, rfl⟩)
              refine ⟨_, hres.1, ⟨fun pa pb hne _ => ?_, fun fd' b0' _ hlg => ?_⟩⟩
              · have h0 : 0 < cs.length := by rw [hres.2.1]; exact (List.getElem?_eq_some_iff.1 hb0).1
                exact hne (by simpa [chunkOff] using hres.2.2 0 h0)
              · have h0 : 0 < cs.length := by rw [hres.2.1]; exact (List.getElem?_eq_some_iff.1 hb0).1
                have hs0 : (chunkStarts 0 cs).1.get? 0 = some 0 := by simpa [chunkOff] using hres.2.2 0 h0
                have h1 := hlg.2.1
                rw [hs0] at h1; cases h1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hc : LowerRaw.chunksRaw f R (useCounts fd) false fd.blocks.zipIdx (sup + b0.params.length) with
        | error e => simp [hc] at h
        | ok v =>
          obtain ⟨cs, fr'⟩ := v
          simp only [hc] at h
          cases hno0 : (cs.headD []).all (fun b => b.term.noLoc0) with
          | false =>
            rw [hno0] at h
            simp [throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            rw [hno0] at h
            simp only [↓reduceIte, pure, Except.pure] at h
            cases hr : resolveChunks f (chunkStarts 1 cs).1 cs.zipIdx with
            | error e => simp [hr] at h
            | ok body =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hlen, hcs⟩ := chunksRaw_spec (k := 0) hc
              have h0 : 0 < cs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hb0).1
              have hs01 : (chunkStarts 1 cs).1.get? 0 = some 1 := by
                simp [chunkStarts_get, h0, chunkOff]
              have hs0 : (chunkStarts 1 cs).1.getD 0 1 = 1 := by
                simp [NatMap.getD, hs01]
              let params' := (List.range b0.params.length).map (sup + ·)
              let entryBlk : Lir.Block := { term := .jump { target := (chunkStarts 1 cs).1.getD 0 1, args := params'.map .v } }
              have hres := loweredRaw_of
                (F := { name, params := params', results := 1, blocks := (entryBlk :: body).toArray, conv })
                (entry := [entryBlk]) (first := 1) hm (by rw [hmerged]; exact hc) hno0 hr
                (by rw [hsupOf]; omega) rfl rfl (fun {b0'} hb0' => by
                  rw [hb0] at hb0'; cases hb0'
                  refine .inr ⟨hmerged, by simp [entryBlk, hs0], by omega, ?_, ?_, by simp [params']⟩
                  · exact List.Pairwise.map _ (fun a b h e => h (by simp at e; omega)) List.nodup_range
                  · intro p hp
                    simp only [params', List.mem_map, List.mem_range] at hp
                    obtain ⟨a, -, rfl⟩ := hp
                    rw [hsupOf]
                    omega)
              refine ⟨_, hres.1, ⟨fun pa pb _ hbr => by simp at hbr, fun fd' b0' _ hlg => ?_⟩⟩
              obtain ⟨_, _, _, _, _, _, pfx, gp, ga, gb, _, _, hgtP, _, _, hga, _, hbr1⟩ := hlg
              obtain ⟨C0, fr0, stF0, hC0, _, hrun0, hcb0⟩ := hcs hb0
              obtain ⟨hext0, hnoOpen0, -⟩ := chunkBlocks_ok hcb0
              have h0H : Holds f { name, params := params', results := 1, blocks := (entryBlk :: body).toArray, conv }
                  1 (chunkStarts 1 cs).1 C0 := by
                intro j b' hj
                obtain ⟨lb, hresR, hbodyR⟩ := resolveChunks_spec (k := 0) hr hC0 hj
                refine ⟨lb, ?_, ?_⟩
                · rw [Nat.zero_add] at hresR
                  simpa [NatMap.getD, hs01] using hresR
                · simpa [List.getElem?_toArray, List.getElem?_cons_succ, Nat.add_comm] using hbodyR
              obtain ⟨tb, htb1, htbP⟩ := chunk_head h0H
                (mono_blockCodeRaw hrun0 (labels_openSt _ _) (open_openSt _ _)) hext0 hnoOpen0
              have htbEq := Option.some.inj (htb1.symm.trans hbr1)
              have hgpEq : gp = b0.params.map Prod.fst := by
                have := congrArg Lir.Block.params htbEq
                simpa [htbP, headParams, hmerged] using this.symm
              have hgaMem : ga ∈ gp := List.mem_of_getElem? hga
              have hgaLt : ga < sup := hsupOf ▸ param_lt_supOf_raw hb0 (hgpEq ▸ hgaMem)
              have hp0Pos : 0 < b0.params.length := by
                have := (List.getElem?_eq_some_iff.mp hga).1
                have := congrArg List.length hgpEq
                simp at this; omega
              have hsupMem : sup ∈ params' := by
                simp only [params', List.mem_map, List.mem_range]
                exact ⟨0, hp0Pos, by omega⟩
              exact Nat.lt_asymm hgaLt (hgtP ga hgaMem sup hsupMem)

/-- **`LowerRaw.functionRaw'` lays its function out as `LoweredRaw` says.** -/
theorem functionRaw'_lowered {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (h : LowerRaw.functionRaw' R f fd = .ok (params, raw)) (name : String) (conv : Lir.Conv) :
    ∃ starts, LoweredRaw R f fd { name, params, results := 1, blocks := raw.toArray, conv } starts :=
  let ⟨starts, hL, _⟩ := functionRaw'_lowered_unguarded h name conv
  ⟨starts, hL⟩

/-- Unpack `LowerRaw.function`. -/
theorem functionRaw_spec {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun} {conv : Lir.Conv}
    {F : Lir.Func} (h : LowerRaw.function R f fd conv = .ok F) :
    ∃ params raw, LowerRaw.functionRaw' R f fd = .ok (params, raw) ∧
      reachClosed raw (reachable raw) = true ∧
      F = Lir.Func.splitCriticalEdges
        { name := s!"f{f}", params, results := 1,
          blocks := (pruneWith (reachable raw) raw).toArray, conv } := by
  unfold LowerRaw.function at h
  cases hr : LowerRaw.functionRaw' R f fd with
  | error e => simp [hr, bind, Except.bind] at h
  | ok p =>
    obtain ⟨params, raw⟩ := p
    simp only [hr, bind, Except.bind] at h
    by_cases hc : reachClosed raw (reachable raw) = true
    · simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨params, raw, rfl, hc, h.symm⟩
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- Unpack `LowerRaw.functions`. -/
theorem functionsRaw_spec {R : LowerRaw.RawTables} {P : Cfg.Program} {roots : List (Nat × String)} :
    ∀ {fs : List Nat} {funcs : List Lir.Func},
      LowerRaw.functions R P roots fs = .ok funcs →
      funcs.length = fs.length ∧ ∀ {i f : Nat}, fs[i]? = some f →
        ∃ fd F, P.fun? f = some fd ∧ LowerRaw.function R f fd (convOf roots f) = .ok F ∧
          funcs[i]? = some F
  | [], funcs, h => by
    simp only [LowerRaw.functions, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun h => by simp at h⟩
  | f :: fs, funcs, h => by
    simp only [LowerRaw.functions, bind, Except.bind] at h
    cases hfd : P.fun? f with
    | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hfd] at h
      split at h
      · cases h
      · rename_i F hF
        split at h
        · cases h
        · rename_i rest hr
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hlen, hrest⟩ := functionsRaw_spec hr
          refine ⟨by simp [hlen], fun {i g} hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact ⟨fd, F, hfd, hF, rfl⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi ⊢
            exact hrest hi

/-- `LowerRaw.function` preserves the function's arity (`F.params.length = fd.params.length`)
and calling convention (`F.conv = conv`). -/
theorem functionRaw_params {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun} {conv : Lir.Conv}
    {F : Lir.Func} (h : LowerRaw.function R f fd conv = .ok F) :
    F.params.length = fd.params.length ∧ F.conv = conv := by
  obtain ⟨params, raw, hraw, _, rfl⟩ := functionRaw_spec h
  obtain ⟨starts, hL⟩ := functionRaw'_lowered hraw s!"f{f}" conv
  have hb0 : ∃ b0, fd.blocks.head? = some b0 ∧ fd.blocks[0]? = some b0 := by
    unfold LowerRaw.functionRaw' at hraw
    cases hb : fd.blocks.head? with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hraw
    | some b0 =>
      refine ⟨b0, rfl, ?_⟩
      cases hbl : fd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
  obtain ⟨b0, hhead, h0⟩ := hb0
  let F0 : Lir.Func :=
    { name := s!"f{f}", params, results := 1,
      blocks := (pruneWith (reachable raw) raw).toArray, conv }
  have hspP : F0.splitCriticalEdges.params = F0.params := by
    unfold Lir.Func.splitCriticalEdges; dsimp only; split <;> rfl
  have hspC : F0.splitCriticalEdges.conv = F0.conv := by
    unfold Lir.Func.splitCriticalEdges; dsimp only; split <;> rfl
  refine ⟨?_, hspC⟩
  rw [hspP]
  obtain ⟨_, _, ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩⟩ | hlg⟩ := hL.entry h0
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some]
    exact congrArg List.length hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
    exact hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some]
    exact congrArg List.length hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
    exact hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
    exact hlg.2.2.2.2.2.1

/-- A function lowered by `LowerRaw.functionRaw'` has at least one block. -/
theorem functionRaw'_ne_nil {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (hraw : LowerRaw.functionRaw' R f fd = .ok (params, raw)) : raw ≠ [] := by
  obtain ⟨starts, hL⟩ := functionRaw'_lowered hraw "" .internal
  have hb0 : ∃ b0, fd.blocks[0]? = some b0 := by
    unfold LowerRaw.functionRaw' at hraw
    cases hb : fd.blocks.head? with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hraw
    | some b0 =>
      refine ⟨b0, ?_⟩
      cases hbl : fd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
  obtain ⟨b0, hb0⟩ := hb0
  obtain ⟨o0, ho0, _⟩ := hL.entry hb0
  rcases hL.head hb0 ho0 with ⟨tb, htb, _⟩ | ⟨_, _, _, tb, htb, _⟩
  · intro hnil; subst hnil; simp at htb
  · intro hnil; subst hnil; simp at htb

/-- **Single-function pruning simulation for `LowerRaw`**: from unpruned `raw` to pruned
`pruneWith (reachable raw) raw`. -/
theorem functionRaw_pruned {R : LowerRaw.RawTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block} {name : String} {conv : Lir.Conv}
    (hraw : LowerRaw.functionRaw' R f fd = .ok (params, raw))
    (hclosed : reachClosed raw (reachable raw) = true) :
    Lir.FuncSim
      { name, params, results := 1, blocks := raw.toArray, conv }
      { name, params, results := 1, blocks := (pruneWith (reachable raw) raw).toArray, conv }
      (Kept raw (reachable raw)) :=
  prune_sim rfl hclosed (reachable_zero raw) (functionRaw'_ne_nil hraw)

/-- **Program-wide critical-edge splitting simulation for `LowerRaw`** over any program whose
first `n` functions are pruned functions `pruned f` and whose trailing runtime procedures `tail`
are identical on both sides. -/
theorem pruned_split_raw {n : Nat} {pruned : Nat → Lir.Func} {tail : List Lir.Func}
    {funcs : List Lir.Func} {main : Nat}
    (hlen : funcs.length = n)
    (hsplit : ∀ {f : Nat}, f < n → funcs[f]? = some (pruned f).splitCriticalEdges) :
    Lir.ProgSim
      { funcs := ((List.range n).map pruned ++ tail).toArray, main }
      { funcs := (funcs ++ tail).toArray, main }
      (fun f => if f < n then Lir.splitRel (pruned f) else Eq) where
  main := rfl
  funcs := by
    intro f F hF
    rw [List.getElem?_toArray] at hF
    by_cases hf : f < n
    · rw [List.getElem?_append_left (by simp [hf])] at hF
      simp only [List.getElem?_map, List.getElem?_range hf, Option.map_some, Option.some.injEq] at hF
      subst hF
      refine ⟨(pruned f).splitCriticalEdges, ?_, ?_⟩
      · rw [List.getElem?_toArray, List.getElem?_append_left (by omega)]
        exact hsplit hf
      · simp only [hf, ↓reduceIte]
        exact Lir.split_sim (pruned f)
    · rw [List.getElem?_append_right (by simp; omega)] at hF
      simp only [List.length_map, List.length_range] at hF
      refine ⟨F, ?_, ?_⟩
      · rw [List.getElem?_toArray, List.getElem?_append_right (by omega), hlen]
        exact hF
      · simp only [hf, ↓reduceIte]
        exact Lir.funcSim_refl F

/-! ## Section 3: `CursorRaw` & Instruction Simulation Steps -/

/-- A `LowerRaw` lowering position matching a source `Cfg.Frame` to a target `Lir.Frame`. -/
def CursorRaw (R : LowerRaw.RawTables) (P : Cfg.Program) (lp : Lir.Program)
    (source : Cfg.Frame) (target : Lir.Frame) : Prop :=
  ∃ (fd : Cfg.Fun) (block : Cfg.Block) (function : Lir.Func)
    (starts : NatMap Nat) (off : Nat) (chunk : List PBlock) (state final : St),
    P.fun? source.fn = some fd ∧ fd.blocks[source.blk]? = some block ∧
    lp.funcs[source.fn]? = some function ∧ LoweredRaw R source.fn fd function starts ∧
    (∃ eoff, starts.get? source.blk = some eoff ∧ eoff ≤ off) ∧
    Holds source.fn function off starts chunk ∧
    (restActRaw source.fn R (useCounts fd) source.blk block source.rest).run state = .ok ((), final) ∧
    Ext chunk final ∧ Labels state ∧ Open state ∧ supOf fd ≤ state.fresh ∧
    (∃ pre, pre ++ source.rest = block.body) ∧
    target.fn = source.fn ∧ target.label = off + state.cur ∧ target.pos = state.acc.length

theorem CursorRaw.withEnvs {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} (cursor : CursorRaw R P lp source target)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    CursorRaw R P lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } := cursor

theorem CursorRaw.head {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {f i offset : Nat} {fd : Cfg.Fun} {block : Cfg.Block}
    {function : Lir.Func} {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredRaw R f fd function starts)
    (blockLookup : fd.blocks[i]? = some block) (start : starts.get? i = some offset)
    (hnoLoop : i = 0 → ¬ LoopGuardAtRaw fd function block starts)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) :
    CursorRaw R P lp { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨off, chunk, fresh, final, ⟨eoff, hoff, _, rfl | ⟨rfl, _, _, hlg⟩⟩, held, supply, lowering, extension, _⟩ :=
    layout.chunk blockLookup
  · rw [start] at hoff
    cases hoff
    refine ⟨fd, block, function, starts, offset, chunk, openSt fresh (headParams fd i block), final,
      sourceLookup, blockLookup, targetLookup, layout, ⟨offset, start, Nat.le_refl _⟩, held, ?_, extension,
      labels_openSt _ _, open_openSt _ _, supply, ⟨[], rfl⟩, rfl, ?_, ?_⟩
    · rw [restRaw_body]
      exact lowering
    · simp [openSt]
    · simp [openSt]
  · exact absurd hlg (hnoLoop rfl)

theorem CursorRaw.head_loop {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {f : Nat} {fd : Cfg.Fun} {block : Cfg.Block}
    {function : Lir.Func} {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredRaw R f fd function starts)
    (blockLookup : fd.blocks[0]? = some block)
    (hlg : LoopGuardAtRaw fd function block starts)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) :
    CursorRaw R P lp { fn := f, blk := 0, rest := block.body, env := sourceEnv }
      { fn := f, label := 3, pos := 0, env := targetEnv } := by
  obtain ⟨off, chunk, fresh, final, ⟨eoff, hoff, _, rfl | ⟨_, heoff, rfl, _⟩⟩, held, supply, lowering, extension, hnoOpen, _⟩ :=
    layout.chunk blockLookup
  · exfalso
    rw [hlg.2.1] at hoff; cases hoff
    obtain ⟨tb, htb, htp⟩ :=
      chunk_head held (mono_blockCodeRaw lowering (labels_openSt _ _) (open_openSt _ _)) extension hnoOpen
    exact not_loopGuardAtRaw_of_head1 blockLookup htb htp hlg
  · refine ⟨fd, block, function, starts, 3, chunk, openSt fresh (headParams fd 0 block), final,
      sourceLookup, blockLookup, targetLookup, layout, ⟨1, hlg.2.1, by decide⟩, held, ?_, extension,
      labels_openSt _ _, open_openSt _ _, supply, ⟨[], rfl⟩, rfl, ?_, ?_⟩
    · rw [restRaw_body]
      exact lowering
    · simp [openSt]
    · simp [openSt]

/-- **Helper: `natWord` is injective on `Nat`.** -/
private theorem natWord_inj {p q : Nat} {w : Word}
    (hp : Rt.natWord p = some w) (hq : Rt.natWord q = some w) : p = q := by
  simp only [Rt.natWord] at hp hq
  split at hp
  · split at hq
    · rename_i hltp hltq
      unfold Rt.natLimit at hltp hltq
      simp only [Option.some.injEq] at hp hq
      have htn := congrArg UInt64.toNat (hp.trans hq.symm)
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      omega
    · cases hq
  · cases hp

/-- **Helper: synthetic operand list and environment to reuse `Scalar.primitive_sim` for any
coerced tagged arguments `las` from `LowerRaw.withCoercedArgs`.** -/
private theorem build_synth_prim {f : Fir.FunId} {T : Tables} {addresses : AddressMap}
    {ρl : Lir.Env} {sup' : Nat} :
    ∀ {las : List Lir.Arg} {vs : List Own.RVal} {ns : List Nat} {ws : List Word},
      Own.natArgs vs = some ns →
      Lir.evalArgs ρl las = some ws →
      ListRel (fun v w => valueWord addresses v = some w) vs ws →
      (∀ la ∈ las, ArgReads sup' la) →
      ∃ (as' : List Fir.Arg) (ρsyn : Own.Env),
        Lower.operands f as' = .ok (some las) ∧
        Own.evalArgs ρsyn as' = some vs ∧
        Scalar.EnvRel T (fun y => ρl[y]?) (fun _ => False) sup' ρsyn ρl ∧
        (∀ y < sup', ∀ w, ρl[y]? = some w →
          ∃ u, ρsyn.get? y = some u ∧ Scalar.ValRel T (fun y => ρl[y]?) u w) := by
  -- Build `ρbase` mapping every `y < sup'` bound in `ρl` to `.loc y`, then override with `.lit (.nat n)` for each `(.v y, n)`.
  let ρbase : Own.Env :=
    (List.range sup').foldl (fun acc y => match ρl[y]? with | some _ => acc.insert y (.loc y) | none => acc) .leaf
  have hbase_get : ∀ (k : Nat) (y : Nat),
      ((List.range k).foldl (fun (acc : Own.Env) z =>
        match ρl[z]? with | some _ => acc.insert z (.loc z) | none => acc) .leaf).get? y =
      if y < k then (ρl[y]?).map (fun _ => Own.RVal.loc y) else none := by
    intro k
    induction k with
    | zero => intro y; simp [NatMap.get?]
    | succ k ih =>
      intro y
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hlk : ρl[k]? with
      | none =>
        rw [ih y]
        by_cases hy : y = k
        · subst hy; simp [hlk]
        · by_cases hlt : y < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hge : ¬ y < k + 1 := by omega
            simp [hlt, hge]
      | some w =>
        simp only [NatMap.get?_insert]
        by_cases hy : y = k
        · subst hy; simp [hlk]
        · rw [ite_eq_right hy, ih y]
          by_cases hlt : y < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hge : ¬ y < k + 1 := by omega
            simp [hlt, hge]
  have hbase_rel : Scalar.EnvRel T (fun y => ρl[y]?) (fun _ => False) sup' ρbase ρl := by
    refine ⟨?_, ?_⟩
    · intro y v hy
      rw [hbase_get] at hy
      split at hy
      · assumption
      · cases hy
    · intro y v hy _
      rw [hbase_get] at hy
      split at hy
      · cases hlk : ρl[y]? with
        | none => simp [hlk] at hy
        | some w =>
          simp only [hlk, Option.map_some, Option.some.injEq] at hy
          subst hy
          exact ⟨w, rfl, by simpa [Scalar.ValRel] using hlk⟩
      · cases hy
  have hbase_cov : ∀ y < sup', ∀ w, ρl[y]? = some w →
      ∃ u, ρbase.get? y = some u ∧ Scalar.ValRel T (fun y => ρl[y]?) u w := by
    intro y hy w hw
    refine ⟨.loc y, ?_, hw⟩
    rw [hbase_get, ite_eq_left hy, hw]
    rfl
  -- Now fold over `(las, vs, ns, ws)` to produce `as'` and overrides
  intro las vs ns ws hnat hws hrel hreads
  have haux : ∀ {las' : List Lir.Arg} {vs' : List Own.RVal} {ns' : List Nat} {ws' : List Word}
      {ρ0 : Own.Env},
      Own.natArgs vs' = some ns' →
      Lir.evalArgs ρl las' = some ws' →
      ListRel (fun v w => valueWord addresses v = some w) vs' ws' →
      (∀ la ∈ las', ArgReads sup' la) →
      Scalar.EnvRel T (fun y => ρl[y]?) (fun _ => False) sup' ρ0 ρl →
      (∀ y < sup', ∀ w, ρl[y]? = some w →
        ∃ u, ρ0.get? y = some u ∧ Scalar.ValRel T (fun y => ρl[y]?) u w) →
      (∀ y n, ρ0.get? y = some (.lit (.nat n)) → ∃ w, ρl[y]? = some w ∧ Rt.natWord n = some w) →
      ∃ (as' : List Fir.Arg) (ρ1 : Own.Env),
        Lower.operands f as' = .ok (some las') ∧
        Own.evalArgs ρ1 as' = some vs' ∧
        Scalar.EnvRel T (fun y => ρl[y]?) (fun _ => False) sup' ρ1 ρl ∧
        (∀ y < sup', ∀ w, ρl[y]? = some w →
          ∃ u, ρ1.get? y = some u ∧ Scalar.ValRel T (fun y => ρl[y]?) u w) ∧
        (∀ y n, ρ0.get? y = some (.lit (.nat n)) → ρ1.get? y = some (.lit (.nat n))) := by
    intro las'
    induction las' with
    | nil =>
      intro vs' ns' ws' ρ0 hnat' hws' hrel' _ hE0 hC0 _
      simp only [Lir.evalArgs_nil, Option.some.injEq] at hws'
      subst hws'
      cases hrel'
      exact ⟨[], ρ0, rfl, rfl, hE0, hC0, fun _ _ h => h⟩
    | cons la rest ih =>
      intro vs' ns' ws' ρ0 hnat' hws' hrel' hrd' hE0 hC0 hN0
      simp only [Lir.evalArgs_cons, Option.bind_eq_bind] at hws'
      cases hla : la.eval ρl with
      | none => simp [hla] at hws'
      | some w0 =>
        cases hrest : Lir.evalArgs ρl rest with
        | none => simp [hla, hrest] at hws'
        | some wsTail =>
          simp only [hla, hrest, Option.bind_some, Lir.option_pure, Option.some.injEq] at hws'
          subst hws'
          cases hrel' with
          | cons hvw0 hrelTail =>
            rename_i v0 vsTail
            have hv0nat : ∃ n0 nsTail, v0 = .lit (.nat n0) ∧ ns' = n0 :: nsTail ∧
                Own.natArgs vsTail = some nsTail := by
              cases v0 with
              | lit l =>
                cases l with
                | nat n0 =>
                  simp only [Own.natArgs] at hnat'
                  cases hnt : Own.natArgs vsTail with
                  | none => simp [hnt] at hnat'
                  | some nt =>
                    simp only [hnt, Option.map_some, Option.some.injEq] at hnat'
                    exact ⟨n0, nt, rfl, hnat'.symm, rfl⟩
                | str _ => simp [Own.natArgs] at hnat'
              | ctor0 _ | loc _ | erased => simp [Own.natArgs] at hnat'
            obtain ⟨n0, nsTail, rfl, rfl, hnatTail⟩ := hv0nat
            have hnw0 : Rt.natWord n0 = some w0 := hvw0
            cases la with
            | imm wi =>
              simp only [Lir.Arg.eval_imm, Option.some.injEq] at hla
              subst hla
              obtain ⟨asTail, ρ1, hopTail, hevTail, hE1, hC1, hpres⟩ :=
                ih hnatTail hrest hrelTail (fun a ha => hrd' a (by simp [ha])) hE0 hC0 hN0
              refine ⟨.lit (.nat n0) :: asTail, ρ1, ?_, ?_, hE1, hC1, hpres⟩
              · rw [Lower.operands.eq_2]
                simp only [Lower.operand, hnw0, Option.map_some, bind, Except.bind, pure,
                  Except.pure, hopTail]
              · simp [Own.evalArgs, Own.evalArg, hevTail]
            | v y =>
              have hyLt : y < sup' := hrd' (.v y) (by simp) y rfl
              have hρlY : ρl[y]? = some w0 := hla
              let ρ0' : Own.Env := ρ0.insert y (.lit (.nat n0))
              have hE0' : Scalar.EnvRel T (fun z => ρl[z]?) (fun _ => False) sup' ρ0' ρl := by
                refine ⟨?_, ?_⟩
                · intro z u hz
                  rw [NatMap.get?_insert] at hz
                  split at hz
                  · subst_vars; exact hyLt
                  · exact hE0.dom hz
                · intro z u hz _
                  rw [NatMap.get?_insert] at hz
                  split at hz
                  · subst_vars; cases hz; exact ⟨w0, hρlY, hnw0⟩
                  · exact hE0.val hz (by simp)
              have hC0' : ∀ z < sup', ∀ w, ρl[z]? = some w →
                  ∃ u, ρ0'.get? z = some u ∧ Scalar.ValRel T (fun z => ρl[z]?) u w := by
                intro z hz w hw
                by_cases hzy : z = y
                · subst hzy
                  rw [hρlY] at hw; cases hw
                  exact ⟨.lit (.nat n0), by simp [ρ0', NatMap.get?_insert_self], hnw0⟩
                · obtain ⟨u, hu, huv⟩ := hC0 z hz w hw
                  exact ⟨u, by simp [ρ0', NatMap.get?_insert, hzy, hu], huv⟩
              have hN0' : ∀ z n, ρ0'.get? z = some (.lit (.nat n)) →
                  ∃ w, ρl[z]? = some w ∧ Rt.natWord n = some w := by
                intro z n hz
                rw [NatMap.get?_insert] at hz
                split at hz
                · subst_vars; cases hz; exact ⟨w0, hρlY, hnw0⟩
                · exact hN0 z n hz
              obtain ⟨asTail, ρ1, hopTail, hevTail, hE1, hC1, hpres⟩ :=
                ih hnatTail hrest hrelTail (fun a ha => hrd' a (by simp [ha])) hE0' hC0' hN0'
              have hρ1Y : ρ1.get? y = some (.lit (.nat n0)) :=
                hpres y n0 (by simp [ρ0', NatMap.get?_insert_self])
              refine ⟨.var y :: asTail, ρ1, ?_, ?_, hE1, hC1, ?_⟩
              · rw [Lower.operands.eq_2]
                simp only [Lower.operand, bind, Except.bind, pure, Except.pure, hopTail]
              · simp [Own.evalArgs, Own.evalArg, hρ1Y, hevTail]
              · intro z n hz
                by_cases hzy : z = y
                · subst hzy
                  obtain ⟨wz, hwz, hnwz⟩ := hN0 z n hz
                  rw [hρlY] at hwz; cases hwz
                  have hne : n = n0 := natWord_inj hnwz hnw0
                  subst hne; exact hρ1Y
                · exact hpres z n (by simp [ρ0', NatMap.get?_insert, hzy, hz])
  obtain ⟨as', ρ1, hop, hev, hE1, hC1, _⟩ :=
    haux hnat hws hrel hreads hbase_rel hbase_cov (by
      intro y n hy
      rw [hbase_get] at hy
      split at hy
      · cases hlk : ρl[y]? <;> simp [hlk] at hy
      · cases hy)
  exact ⟨as', ρ1, hop, hev, hE1, hC1⟩

/-- Run `Lower.primitive f R.base dst op las` on already-coerced tagged operands `las`, returning
either `Sem.Fails` or an updated LIR env `after` with `after[dst]? = some wRes` (`valueWord addresses v = some wRes`)
and every other register `y < sup'` (`y ≠ dst`) preserved! -/
private theorem primitive_sim_coerced {R : LowerRaw.RawTables} (hT : BoolsOk R.base)
    {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup' fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hpow : lp.funcs[R.base.natPow]? = some Procs.natPow)
    (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    {st st' : St} {dst : Nat} {op : Lam.Prim} {las : List Lir.Arg}
    (hnotWord : ∀ w o, op ≠ .word w o) (hnotArr : ∀ o, op ≠ .arr o)
    (hrun : (primitive f R.base dst op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hsup : sup' ≤ st.fresh) (hdst : dst < sup')
    {addresses : AddressMap} {H : Own.Heap} {ρl : Lir.Env} {mem : X86.Memory}
    {rest : List Lir.Frame} {vs : List Own.RVal} {ws : List Word} {v : Own.RVal}
    (hws : Lir.evalArgs ρl las = some ws)
    (hrel : ListRel (fun u w => valueWord addresses u = some w) vs ws)
    (hreads : ∀ la ∈ las, ArgReads sup' la)
    (hres : Own.primResult (ownTables R.base) op vs = .ok v) :
    (∃ charge after wRes,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
        charge (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length after rest) ∧
      after[dst]? = some wRes ∧ valueWord addresses v = some wRes ∧ ValueCtorOk R.base v ∧
      ∀ y < sup', y ≠ dst → ∀ w, ρl[y]? = some w → after[y]? = some w) ∨
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  -- Every non-word, non-arr primitive requires `Own.natArgs vs = some ns`.
  have hnat : ∃ ns, Own.natArgs vs = some ns := by
    cases op with
    | word w o => exact absurd rfl (hnotWord w o)
    | arr o => exact absurd rfl (hnotArr o)
    | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natPred
    | natBeq | natBle | natBlt | natLand | natLor | natXor | natShl | natShr =>
      simp only [Own.primResult] at hres
      cases hn : Own.natArgs vs with
      | none => simp [hn] at hres
      | some ns => exact ⟨ns, rfl⟩
  obtain ⟨ns, hnat⟩ := hnat
  obtain ⟨as', ρsyn, hops, hev, hE, hCov⟩ :=
    build_synth_prim (f := f) (T := R.base) (addresses := addresses) hnat hws hrel hreads
  have hsim := Scalar.primitive_sim (ctx := ctx) (D := fun _ => False) hT hF hH hpow hgcd hrun hC
    hl ho hsup hdst hops (fun _ _ _ _ h => h)
  have heff : Own.evalRhs .rc (ownTables R.base) ρsyn H (.fir (.prim op as')) = .ok (v, H) := by
    simp [Own.evalRhs, hev, hres, Sem.Result.map, Sem.Result.bind]
  rcases hsim (fun y => ρl[y]?) H ρsyn ρl mem rest v H hE heff with ⟨charge, after, hstar, hE'⟩ | hfail
  · obtain ⟨wRes, hdstW, hvalRes⟩ := hE'.val (NatMap.get?_insert_self ..) (by simp)
    -- `v` is a primitive result (`.lit (.nat _)` or `.ctor0 _`, never `.loc _`), so `ValRel` transfers to `addresses`!
    have hnotLoc : ∀ l, v ≠ .loc l := by
      intro l heq; subst heq
      have hprim : Own.primResult (ownTables R.base) op vs = .ok (.loc l) := hres
      unfold Own.primResult at hprim
      simp only [hnat] at hprim
      cases hs : op.sem ns with
      | none => simp [hs] at hprim
      | some r =>
        cases r with
        | nat n => simp [hs] at hprim
        | bool b =>
          simp only [hs] at hprim
          cases hc : (if b then (ownTables R.base).known.boolTrue else (ownTables R.base).known.boolFalse) with
          | none => simp [hc] at hprim
          | some c =>
            simp only [hc, Sem.Result.ofOption] at hprim
            unfold Own.ctor0Of at hprim
            cases hk : Fir.CtorInfo.ofKey (ownTables R.base).ctors c with
            | none => simp [hk] at hprim
            | some info =>
              simp only [hk] at hprim
              by_cases hfl : info.fieldless <;> simp [hfl] at hprim
    have hvwRes : valueWord addresses v = some wRes ∧ ValueCtorOk R.base v := by
      cases v with
      | loc l => exact absurd rfl (hnotLoc l)
      | lit l =>
        cases l with
        | nat n => exact ⟨hvalRes, trivial⟩
        | str _ => exact hvalRes.elim
      | erased => cases hvalRes; exact ⟨rfl, trivial⟩
      | ctor0 c =>
        obtain ⟨rfl, hck, hfl⟩ := hvalRes
        have ha : c.arity = 0 := by simpa [Fir.CtorInfo.fieldless] using hfl
        exact ⟨by simp [valueWord, ha, hck.tag], hck, hfl⟩
    refine .inl ⟨charge, after, wRes, hstar, hdstW, hvwRes.1, hvwRes.2, fun y hy hne w hw => ?_⟩
    obtain ⟨u, hu, huv⟩ := hCov y hy w hw
    have hu' : (ρsyn.insert dst v).get? y = some u := by
      rw [NatMap.get?_insert_ne _ _ hne]; exact hu
    obtain ⟨w', hw', huv'⟩ := hE'.val hu' (by simp)
    have hweq : w' = w := by
      cases u with
      | loc l =>
        have h1 : ρl[l]? = some w := huv
        have h2 : ρl[l]? = some w' := huv'
        exact Option.some.inj (h2.symm.trans h1)
      | lit l =>
        cases l with
        | nat n =>
          have h1 : Rt.natWord n = some w := huv
          have h2 : Rt.natWord n = some w' := huv'
          exact Option.some.inj (h2.symm.trans h1)
        | str _ => exact huv.elim
      | erased => cases huv; cases huv'; rfl
      | ctor0 c =>
        obtain ⟨rfl, _, _⟩ := huv
        obtain ⟨rfl, _, _⟩ := huv'
        rfl
    subst hweq
    exact hw'
  · exact .inr hfail

/-- Helper: `FusedWords` and `RawWordsW` update when assigning `wRes` into `x` and preserving all
`y < bound` (`y ≠ x`). -/
theorem update_envs_tagged {addresses : AddressMap} {W : Nat → Option Src.Width}
    {Fp : Nat → Prop} {bound : Nat} {ρ : Own.Env} {ρl ρl' : Lir.Env} {x : Nat} {v : Own.RVal}
    {wRes : Word}
    (words : FusedWords addresses (OmitW W Fp) bound ρ ρl)
    (raws : RawWordsW W ρ ρl)
    (hx : x < bound) (hxNone : W x = none)
    (hvw : valueWord addresses v = some wRes)
    (hρx : ρl'[x]? = some wRes)
    (hkeep : ∀ y < bound, y ≠ x → ∀ w, ρl[y]? = some w → ρl'[y]? = some w) :
    FusedWords addresses (OmitW W Fp) bound (ρ.insert x v) ρl' ∧
    RawWordsW W (ρ.insert x v) ρl' := by
  constructor
  · refine ⟨fun {y u} hy => ?_, fun {y u} hy hno => ?_⟩
    · rw [NatMap.get?_insert] at hy
      split at hy
      · subst_vars; exact hx
      · exact words.dom hy
    · rw [NatMap.get?_insert] at hy
      split at hy
      · subst_vars; cases hy; exact ⟨wRes, hvw, hρx⟩
      · rename_i hne
        obtain ⟨w, hvu, hw⟩ := words.word hy hno
        exact ⟨w, hvu, hkeep y (words.dom hy) hne w hw⟩
  · refine ⟨fun {y u sw} hy hW => ?_⟩
    rw [NatMap.get?_insert] at hy
    split at hy
    · subst_vars; rw [hxNone] at hW; cases hW
    · rename_i hne
      obtain ⟨w, hw, hvu⟩ := raws.word hy hW
      exact ⟨w, hkeep y (words.dom hy) hne w hw, hvu⟩

/-- Helper: `FusedWords` and `RawWordsW` update when assigning raw `wRes` into `x` (`W x = some sw`)
and preserving all `y < bound` (`y ≠ x`). -/
theorem update_envs_raw {addresses : AddressMap} {W : Nat → Option Src.Width}
    {Fp : Nat → Prop} {bound : Nat} {ρ : Own.Env} {ρl ρl' : Lir.Env} {x : Nat} {sw : Src.Width}
    {v : Own.RVal} {wRes : Word}
    (words : FusedWords addresses (OmitW W Fp) bound ρ ρl)
    (raws : RawWordsW W ρ ρl)
    (hx : x < bound) (hxSome : W x = some sw)
    (hraw : RawValW sw v wRes)
    (hρx : ρl'[x]? = some wRes)
    (hkeep : ∀ y < bound, y ≠ x → ∀ w, ρl[y]? = some w → ρl'[y]? = some w) :
    FusedWords addresses (OmitW W Fp) bound (ρ.insert x v) ρl' ∧
    RawWordsW W (ρ.insert x v) ρl' := by
  constructor
  · refine ⟨fun {y u} hy => ?_, fun {y u} hy hno => ?_⟩
    · rw [NatMap.get?_insert] at hy
      split at hy
      · subst_vars; exact hx
      · exact words.dom hy
    · rw [NatMap.get?_insert] at hy
      split at hy
      · subst_vars; exact absurd (omitW_of_raw hxSome) hno
      · rename_i hne
        obtain ⟨w, hvu, hw⟩ := words.word hy hno
        exact ⟨w, hvu, hkeep y (words.dom hy) hne w hw⟩
  · refine ⟨fun {y u sw'} hy hW => ?_⟩
    rw [NatMap.get?_insert] at hy
    split at hy
    · subst_vars; cases hy; rw [hxSome] at hW; cases hW
      exact ⟨wRes, hρx, hraw⟩
    · rename_i hne
      obtain ⟨w, hw, hvu⟩ := raws.word hy hW
      exact ⟨w, hkeep y (words.dom hy) hne w hw, hvu⟩

/-- Helper: executing `assign x (.bin .shr .w64 (.v t) (.imm 1))` when `t` holds tagged `natWord n`
produces raw `UInt64.ofNat n` in `x`! -/
private theorem untag_tagged_toNat {n : Nat} {w : Word}
    (h : Rt.natWord n = some w) : (w >>> 1).toNat = n := by
  simp only [Rt.natWord] at h
  split at h
  · rename_i hlt
    unfold Rt.natLimit at hlt
    simp only [Option.some.injEq] at h
    subst h
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), show (UInt64.toNat 1) % 64 = 1 by decide,
      Nat.shiftRight_eq_div_pow]
    omega
  · cases h

theorem wordSem_lt_resultWidth {w : Src.Width} {op : Src.WordOp} {ns : List Nat} {n : Nat}
    (h : Lam.wordSem w op ns = some (.nat n)) : n < (op.resultWidth w).size := by
  have heval_w : ∀ a b, (op = .ofNat ∨ a < w.size) → b < w.size → op.isDecision = false →
      ∀ m, (op.eval w a b).val = m → m < (op.resultWidth w).size := by
    intro a b ha hb hdec m hm
    cases hr : op.eval w a b with
    | word w' k =>
      rw [hr] at hm; simp only [Src.WordResult.val] at hm; subst hm
      have hlt := Src.WordOp.eval_word_lt w op a b ha hb w' k hr
      have hw' : w' = op.resultWidth w := by
        cases op <;> simp [Src.WordOp.eval, Src.WordOp.resultWidth] at hr ⊢
        all_goals (try split at hr) <;> simp_all
      rw [← hw']; exact hlt
    | nat k =>
      rw [hr] at hm; simp only [Src.WordResult.val] at hm; subst hm
      cases op <;> simp [Src.WordOp.eval, Src.WordOp.resultWidth] at hr ⊢
      · subst hr; exact ha.resolve_left (by simp)
      · split at hr <;> cases hr
    | dec d =>
      cases op <;> simp [Src.WordOp.eval] at hr <;> try simp [Src.WordOp.isDecision] at hdec
      split at hr <;> cases hr
  match ns with
  | [] => simp [Lam.wordSem] at h
  | [a] =>
    obtain ⟨_, hdec, ha, rfl⟩ := Lam.wordSem_one h
    exact heval_w a 0 ha w.size_pos hdec _ rfl
  | [a, b] =>
    obtain ⟨_, hdec, ha, hb, rfl⟩ := Lam.wordSem_two h
    exact heval_w a b (.inr ha) hb hdec _ rfl
  | [a, b, c] =>
    obtain ⟨_, _, ha, hb, hc, r, hr, rfl⟩ := Lam.wordSem_three h
    cases r with
    | word w' k =>
      have hlt := Src.WordOp.eval3_word_lt w op a b c ha hb hc w' k hr
      have hw' : w' = op.resultWidth w := by
        cases op <;> simp [Src.WordOp.eval3, Src.WordOp.resultWidth] at hr ⊢
        all_goals (try split at hr) <;> simp_all
      rw [← hw']; exact hlt
    | nat _ => cases op <;> simp [Src.WordOp.eval3] at hr <;> (split at hr <;> cases hr)
    | dec _ => cases op <;> simp [Src.WordOp.eval3] at hr <;> (split at hr <;> cases hr)
  | _ :: _ :: _ :: _ :: _ => simp [Lam.wordSem] at h

/-- **`CursorRaw.step_arg`**: simulates `.bind x (.fir (.arg a))` under `LowerRaw` (handling all
coercions between raw and tagged). -/
theorem CursorRaw.step_arg {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x : Nat} {a : Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.arg a)) :: tail)
    (real : x < bound)
    {H H' : Own.Heap} {v : Own.RVal}
    (effect : Own.evalRhs .rc (ownTables R.base) source.env H (.fir (.arg a)) = .ok (v, H'))
    (hfit : WantFit (R.varWidth source.fn x) v)
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    H' = H ∧
    ((∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      CursorRaw R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
        (source.env.insert x v) after.env ∧
      RawWordsW (R.varWidth source.fn) (source.env.insert x v) after.env) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers)) := by
  obtain ⟨sameH, ha⟩ := evalRhs_arg (T := ownTables R.base) effect
  refine ⟨sameH, ?_⟩
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ arg ∈ [a], LiveArg (Fused R.base fd) arg :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  have hvs : Own.evalArgs source.env [a] = some [v] := by simp [Own.evalArgs, ha]
  have hfits : WantsFit [R.varWidth source.fn x] [v] := .cons hfit (.nil [])
  obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
  · obtain ⟨grows, labeled', opened'⟩ := mono_instrRaw lowered labeled opened
    have nextExt : Ext chunk next := (restRaw_grows rest labeled' opened').ext extension
    rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
    · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R [R.varWidth source.fn x] [a] hco labeled opened
      have hC1 : Ext chunk st₁ := by
        have hkm : Mono (match las with | [la] => assign x (.arg la) | _ => pure ()) := by
          rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩
          · exact Mono.pure' _
          · unfold assign; exact Mono.emit' _
          · exact Mono.pure' _
        exact (hkm hk hl1 ho1).1.ext nextExt
      rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
          targetLookup held hco hC1 labeled opened hsup words raws hlive hvs hfits with
        ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, _⟩ | hfailCo
      · cases hslots with
        | cons hslot1 hnil =>
          cases hnil
          rename_i w0
          rcases las with _ | ⟨la, _ | ⟨la2, rest2⟩⟩
          · simp [Lir.evalArgs] at hlas
          · simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas
            cases hla : la.eval ρl₁ with
            | none => simp [hla] at hlas
            | some w0' =>
              simp only [hla, Option.bind_some, Lir.option_pure, Option.some.injEq,
                List.cons.injEq, and_true] at hlas
              subst hlas
              simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
              subst hk
              have hxSt : Lir.execList ρl₁ mem context [.assign x (.arg la)] =
                  some (ρl₁.insert x w0', mem) := by
                simp [lir_eval, hla]
              have hstarA := straight_star (rest := callers) targetLookup held nextExt ho1
                (by simp [Lir.Stmt.isCall]) hxSt
              have hstar : Sem.Star (Lir.semStep lp)
                  (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
                  (Lir.atState mem context source.fn (off + st₁.cur)
                    ([Lir.Stmt.assign x (.arg la)].reverse ++ st₁.acc).length
                    (ρl₁.insert x w0') callers) := by
                rw [fn, label, pos]
                exact hstarCo.trans hstarA
              have hkeepAll : ∀ y < bound, y ≠ x → ∀ w, target.env[y]? = some w →
                  (ρl₁.insert x w0')[y]? = some w := by
                intro y hy hne w hw
                rw [Lir.env_insert_ne _ _ (Ne.symm hne), hkeepCo y (Nat.lt_of_lt_of_le hy hsup)]
                exact hw
              have hcurNext : CursorRaw R P lp
                  { source with rest := tail, env := source.env.insert x v }
                  { fn := source.fn, label := off + st₁.cur,
                    pos := ([Lir.Stmt.assign x (.arg la)].reverse ++ st₁.acc).length,
                    env := ρl₁.insert x w0' } :=
                ⟨fd, block, function, starts, off, chunk,
                  { st₁ with acc := [Lir.Stmt.assign x (.arg la)].reverse ++ st₁.acc }, final,
                  lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                  labeled', opened', Nat.le_trans fresh grows.fresh,
                  ⟨pre ++ [.bind x (.fir (.arg a))], by simpa using body⟩, rfl, rfl, rfl⟩
              cases hwx : R.varWidth source.fn x with
              | none =>
                rw [hwx] at hslot1
                obtain ⟨hW', hR'⟩ := update_envs_tagged words raws real hwx hslot1
                  (by simp) hkeepAll
                exact .inl ⟨_, rfl, hstar, hcurNext, hW', hR'⟩
              | some sw =>
                rw [hwx] at hslot1
                obtain ⟨hW', hR'⟩ := update_envs_raw words raws real hwx hslot1
                  (by simp) hkeepAll
                exact .inl ⟨_, rfl, hstar, hcurNext, hW', hR'⟩
          · simp only [Lir.evalArgs_cons, Option.bind_eq_bind] at hlas
            cases h1' : la.eval ρl₁ with
            | none => simp [h1'] at hlas
            | some w1' =>
              cases h2' : la2.eval ρl₁ with
              | none => simp [h1', h2'] at hlas
              | some w2' =>
                cases h3' : Lir.evalArgs ρl₁ rest2 with
                | none => simp [h1', h2', h3'] at hlas
                | some ws3 => simp [h1', h2', h3'] at hlas
      · exact .inr (by rw [fn, label, pos]; exact hfailCo)
    · cases hf
  · exact .inr (by
      rw [fn, label, pos]
      exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
        words raws hlive hvs hfits)

private theorem nat_shiftRight_eval2 (p q : Nat) (hp : p < 2 ^ 64) :
    (if p.log2 < q then 0 else p / 2 ^ q) =
    if q < 64 then p / 2 ^ q else 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hq : q < 64
    · simp only [hq, ↓reduceIte]
      split
      · rename_i hlt
        exact (Nat.div_eq_of_lt ((Nat.log2_lt hp0).mp hlt)).symm
      · rfl
    · simp only [hq, ↓reduceIte]
      have hlog : p.log2 < 64 := (Nat.log2_lt hp0).mpr hp
      have hlt : p.log2 < q := by omega
      simp [hlt]

private theorem single_assign_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {r : Lir.Rhs}
    (hrun : (assign x r).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {w : Word}
    (heval : r.eval ρl mem ctx = some w) :
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some w ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := by
  simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  have hexec : Lir.execList ρl mem ctx [.assign x r] = some (ρl.insert x w, mem) := by
    simp [Lir.execList, Lir.Stmt.exec, heval]
  refine ⟨ρl.insert x w,
    straight_star (rest := rest) hF hH hC ho (by simp [Lir.Stmt.isCall]) hexec,
    Lir.env_insert_self ..,
    fun y _ hne => Lir.env_insert_ne _ _ (Ne.symm hne)⟩

/-- `check natOverflow (brOvf o x a b)` on operands evaluating to `wa` and `wb`: with the flag
`(o.eval wa wb).2` clear it binds `x` to `(o.eval wa wb).1` and continues in 0 clock steps; with
it set the target reaches a `fail natOverflow` step. -/
private theorem ovf_check_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {o : Lir.Ovf} {x : Nat} {a b : Lir.Arg}
    (hrun : (Lower.check Sem.Resource.natOverflow fun ok bad => PTerm.brOvf o x a b ok bad).run st =
      .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {wa wb : Word}
    (ha : a.eval ρl = some wa) (hb : b.eval ρl = some wb) :
    ((o.eval wa wb).2 = false ∧ ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (o.eval wa wb).1 ∧ ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    ((o.eval wa wb).2 = true ∧ ∃ c s',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c s' ∧
      Lir.step lp s' = .fail .natOverflow) := by
  have hst : st' = CheckSt st .natOverflow [] []
      (.brOvf o x a b (loc (st.next + 1)) (loc st.next)) st.fresh := by
    rw [check_run] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    rw [← hrun]; rfl
  subst hst
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, hbad, ⟨cbk, post, hcb, hcp, -⟩⟩ := check_code hH hC hl ho
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hcur : st.cur < st.next := hl.cur
  cases hz : (o.eval wa wb).2 with
  | false =>
    have h2 := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl)
      (ρ' := ρl.insert x (o.eval wa wb).1) (e := ⟨off + (st.next + 1), []⟩) (vals := [])
      (va := wa) (vb := wb) hF hlb hpos hterm.symm ha hb (by simp [hz]) rfl hcb
      (by simp [Lir.bindParams, hcp])
    have hfwd : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h2
    exact .inl ⟨rfl, ρl.insert x (o.eval wa wb).1, Lir.star_of_step h2, Lir.env_insert_self ..,
      fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)⟩
  | true =>
    have h2 := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl)
      (ρ' := ρl.insert x (o.eval wa wb).1) (e := ⟨off + st.next, []⟩) (vals := [])
      (va := wa) (vb := wb) hF hlb hpos hterm.symm ha hb (by simp [hz]) rfl hbad
      (by simp [Lir.bindParams])
    have h3 := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl.insert x (o.eval wa wb).1) hF hbad rfl rfl
    exact .inr ⟨rfl, _, _, Lir.star_of_step h2, h3⟩

private theorem temp_assign_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {r1 : Lir.Rhs} {r2 : Lir.Arg → Lir.Rhs}
    (hrun : (do let d ← Lower.temp r1; assign x (r2 d)).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {w1 w2 : Word}
    (heval1 : r1.eval ρl mem ctx = some w1)
    (heval2 : (r2 (.v st.fresh)).eval (ρl.insert st.fresh w1) mem ctx = some w2) :
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some w2 ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]? := by
  obtain ⟨d, st1, ht1, hass⟩ := run_bind hrun
  unfold Lower.temp at ht1
  obtain ⟨t, st0, hfr, hrest0⟩ := run_bind ht1
  have hfr' : freshReg.run st = .ok (st.fresh, { st with fresh := st.fresh + 1 }) := rfl
  rw [hfr'] at hfr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
  obtain ⟨rfl, rfl⟩ := hfr
  obtain ⟨_, st1', hass0, hp0⟩ := run_bind hrest0
  simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hass0
  subst hass0
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp0
  obtain ⟨rfl, rfl⟩ := hp0
  simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hass
  subst hass
  let s1 : Lir.Stmt := .assign st.fresh r1
  let s2 : Lir.Stmt := .assign x (r2 (.v st.fresh))
  have hexec : Lir.execList ρl mem ctx [s1, s2] =
      some ((ρl.insert st.fresh w1).insert x w2, mem) := by
    simp [s1, s2, Lir.execList, Lir.Stmt.exec, heval1, heval2]
  have hstar := straight_star (rest := rest) hF hH (by simpa [s1, s2] using hC) ho
    (by simp [s1, s2, Lir.Stmt.isCall]) hexec
  refine ⟨(ρl.insert st.fresh w1).insert x w2, ?_, Lir.env_insert_self .., fun y hy hne => ?_⟩
  · simpa [s1, s2] using hstar
  · rw [Lir.env_insert_ne _ _ (Ne.symm hne), Lir.env_insert_ne _ _ (by omega)]

private theorem coerceRaw_none_fails {f : Fir.FunId} {R : LowerRaw.RawTables}
    {lp : Lir.Program} {ctx : Word} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {mem : X86.Memory}
    {rest : List Lir.Frame} :
    ∀ {as : List Fir.Arg} {st st₁ : St} {ρl : Lir.Env} {vs : List Own.RVal} {ns : List Nat},
      (LowerRaw.coerceArgs f R (List.replicate as.length (some .w64)) as).run st = .ok (none, st₁) →
      Ext C (closeSt st₁ (.fail .natOverflow)) → Labels st → Open st → sup ≤ st.fresh →
      FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl →
      RawWordsW (R.varWidth f) ρ ρl →
      (∀ a ∈ as, LiveArg Fp a) →
      Own.evalArgs ρ as = some vs →
      Own.natArgs vs = some ns →
      Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
  | [], _, _, _, _, _, hco, _, _, _, _, _, _, _, _, _ => by
    simp [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure] at hco
  | a :: restAs, st, st₁, ρl, vs, ns, hco, hC, hl, ho, hsup, words, raws, hlive, hvs, hnat => by
    simp only [List.length_cons, List.replicate_succ, LowerRaw.coerceArgs, List.headD_cons,
      List.tail_cons, LowerRaw.coerceAt] at hco
    obtain ⟨oa, stA, h1, hco1⟩ := run_bind hco
    obtain ⟨hgA, hlA, hoA⟩ := mono_toRaw f R a h1 hl ho
    cases oa with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hco1
      obtain ⟨-, rfl⟩ := hco1
      have hstA : stA = st := toRaw_none h1
      subst hstA
      exact fails_closed hF (closedAt_of hH (Grows.refl _) hC rfl) _ _ _ _
    | some la =>
      obtain ⟨oas, stB, h2, hpure⟩ := run_bind hco1
      cases oas with
      | some _ => simp [StateT.run, pure, StateT.pure, Except.pure] at hpure
      | none =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hpure
        obtain ⟨-, rfl⟩ := hpure
        simp only [Own.evalArgs] at hvs
        cases hva : Own.evalArg ρ a with
        | none => simp [hva] at hvs
        | some va =>
          cases hvrest : Own.evalArgs ρ restAs with
          | none => simp [hva, hvrest] at hvs
          | some vsTail =>
            simp only [hva, hvrest, Option.some.injEq] at hvs
            subst hvs
            have hnatSplit : ∃ p nsTail, va = .lit (.nat p) ∧ Own.natArgs vsTail = some nsTail := by
              cases va with
              | lit l =>
                cases l with
                | nat p =>
                  simp only [Own.natArgs] at hnat
                  cases hnt : Own.natArgs vsTail with
                  | none => simp [hnt] at hnat
                  | some nt => exact ⟨p, nt, rfl, rfl⟩
                | str _ => simp [Own.natArgs] at hnat
              | ctor0 _ | loc _ | erased => simp [Own.natArgs] at hnat
            obtain ⟨p, nsTail, rfl, hnt⟩ := hnatSplit
            obtain ⟨hgB, _, hoB⟩ := mono_coerceArgs f R (List.replicate restAs.length (some .w64))
              restAs h2 hlA hoA
            have hCA : Ext C stA := (hgB.trans (grows_close hoB _)).ext hC
            obtain ⟨ρlA, _, hstarA, hkeepA, _, _, _, _⟩ :=
              toRaw_star (mem := mem) (ctx := ctx) (rest := rest)
                hF hH h1 hCA ho hsup words raws (hlive a (by simp)) hva
            have wordsA : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρlA :=
              words.agree fun lookup _ =>
                hkeepA _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
            have rawsA : RawWordsW (R.varWidth f) ρ ρlA :=
              raws.agree fun lookup _ =>
                hkeepA _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
            have hfailRest := coerceRaw_none_fails (mem := mem) (ctx := ctx) (rest := rest)
              hF hH h2 hC hlA hoA (Nat.le_trans hsup hgA.fresh) wordsA rawsA
              (fun a' ha' => hlive a' (List.mem_cons_of_mem _ ha')) hvrest hnt
            obtain ⟨c, fS, r, hrunF, hstF⟩ := hfailRest
            exact ⟨0 + c, fS, r, hstarA.trans hrunF, hstF⟩

private theorem withCoercedRaw_fails {f : Fir.FunId} {R : LowerRaw.RawTables}
    {lp : Lir.Program} {ctx : Word} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {as : List Fir.Arg} {k : List Lir.Arg → M Unit} {st st' : St}
    (hrun : (LowerRaw.withCoercedArgs f R (List.replicate as.length (some .w64)) as k).run st =
      .ok (false, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {vs : List Own.RVal} {ns : List Nat}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : ∀ a ∈ as, LiveArg Fp a)
    (hvs : Own.evalArgs ρ as = some vs)
    (hnat : Own.natArgs vs = some ns) :
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rcases withCoercedArgs_run hrun with ⟨_, _, _, hf, _⟩ | ⟨st₁, hco, _, rfl⟩
  · cases hf
  · exact coerceRaw_none_fails hF hH hco hC hl ho hsup words raws hlive hvs hnat

private theorem mulImm?_spec {a b y : Lir.Arg} {k : Word}
    (h : LowerRaw.mulImm? a b = some (y, k)) :
    2 ≤ k.toNat ∧ ((y = a ∧ b = .imm k) ∨ (a = .imm k ∧ y = b)) := by
  cases b with
  | imm kb =>
    simp only [LowerRaw.mulImm?] at h
    by_cases hk : 2 ≤ kb.toNat
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hk, .inl ⟨rfl, rfl⟩⟩
    · simp [hk] at h
  | v r =>
    cases a with
    | imm ka =>
      simp only [LowerRaw.mulImm?] at h
      by_cases hk : 2 ≤ ka.toNat
      · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hk, .inr ⟨rfl, rfl⟩⟩
      · simp [hk] at h
    | v q => simp [LowerRaw.mulImm?] at h

private theorem scaleOf?_spec {k : Word} {s : X86.Scale} (h : LowerRaw.scaleOf? k = some s) :
    (s = .one ∧ k = 2) ∨ (s = .two ∧ k = 3) ∨ (s = .four ∧ k = 5) ∨ (s = .eight ∧ k = 9) := by
  by_cases h2 : k = 2
  · subst h2
    rw [show LowerRaw.scaleOf? 2 = some .one by decide] at h
    cases h
    exact .inl ⟨rfl, rfl⟩
  · by_cases h3 : k = 3
    · subst h3
      rw [show LowerRaw.scaleOf? 3 = some .two by decide] at h
      cases h
      exact .inr (.inl ⟨rfl, rfl⟩)
    · by_cases h5 : k = 5
      · subst h5
        rw [show LowerRaw.scaleOf? 5 = some .four by decide] at h
        cases h
        exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · by_cases h9 : k = 9
        · subst h9
          rw [show LowerRaw.scaleOf? 9 = some .eight by decide] at h
          cases h
          exact .inr (.inr (.inr ⟨rfl, rfl⟩))
        · simp [LowerRaw.scaleOf?, h2, h3, h5, h9] at h

private theorem lea_mul_eval {ρl : Lir.Env} {mem : X86.Memory} {ctx : Word} {r : Nat}
    {s : X86.Scale} {k wy : Word} (hr : ρl[r]? = some wy) (hs : LowerRaw.scaleOf? k = some s) :
    (Lir.Rhs.addr { base := some (.v r), index := some (r, s) }).eval ρl mem ctx =
      some (wy * k) := by
  have hd : Lir.dispWord 0 = 0 := rfl
  have hw := word_lt wy
  simp only [Lir.Rhs.eval, Lir.Addr.eval, hr, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, Option.map_some, hd, UInt64.add_zero]
  rcases scaleOf?_spec hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [X86.Scale.word, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_mul, show (1 : Word).toNat = 1 from rfl,
      show (2 : Word).toNat = 2 from rfl, show (3 : Word).toNat = 3 from rfl,
      show (4 : Word).toNat = 4 from rfl, show (5 : Word).toNat = 5 from rfl,
      show (8 : Word).toNat = 8 from rfl, show (9 : Word).toNat = 9 from rfl]
    omega

private theorem mulImmRhs_eval {ρl : Lir.Env} {mem : X86.Memory} {ctx : Word} {y : Lir.Arg}
    {k wy : Word} (hy : y.eval ρl = some wy) :
    (LowerRaw.mulImmRhs y k).eval ρl mem ctx = some (wy * k) := by
  cases y with
  | imm w =>
    simp only [Lir.Arg.eval_imm, Option.some.injEq] at hy
    subst hy
    show (Lir.Rhs.bin .mul .w64 (.imm w) (.imm k)).eval ρl mem ctx = _
    simp [lir_eval]
  | v r =>
    simp only [Lir.Arg.eval_v] at hy
    cases hs : LowerRaw.scaleOf? k with
    | none =>
      show (match Lir.Arg.v r, LowerRaw.scaleOf? k with
        | .v r, some s => Lir.Rhs.addr { base := some (.v r), index := some (r, s) }
        | _, _ => .bin .mul .w64 (.v r) (.imm k)).eval ρl mem ctx = _
      rw [hs]
      simp [lir_eval, hy]
    | some s =>
      show (match Lir.Arg.v r, LowerRaw.scaleOf? k with
        | .v r, some s => Lir.Rhs.addr { base := some (.v r), index := some (r, s) }
        | _, _ => .bin .mul .w64 (.v r) (.imm k)).eval ρl mem ctx = _
      rw [hs]
      exact lea_mul_eval hy hs

/-- `natMul` by an immediate factor `k ≥ 2` (`LowerRaw.natRaw64`'s checked form): with
`y.toNat ≤ (2^64 − 1) / k` it binds `x` to `y * k` in 0 clock steps, the product being below
`2^64`; otherwise the target reaches a `fail natOverflow` step and the product is at least
`2^64`. -/
private theorem mulImm_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {y : Lir.Arg} {k : Word}
    (hrun : (do
        Lower.check .natOverflow fun ok bad =>
          PTerm.br .ugt y (.imm (LowerRaw.mulImmBound k)) bad ok
        assign x (LowerRaw.mulImmRhs y k)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {wy : Word}
    (hy : y.eval ρl = some wy) (hk : 2 ≤ k.toNat) :
    (wy.toNat * k.toNat < 2 ^ 64 ∧ ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (wy * k) ∧ ∀ z, z ≠ x → ρl'[z]? = ρl[z]?) ∨
    (2 ^ 64 ≤ wy.toNat * k.toNat ∧ ∃ c s',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c s' ∧
      Lir.step lp s' = .fail .natOverflow) := by
  have hst : st' = CheckSt st .natOverflow [] [.assign x (LowerRaw.mulImmRhs y k)]
      (.br .ugt y (.imm (LowerRaw.mulImmBound k)) (loc st.next) (loc (st.next + 1))) st.fresh := by
    have h0 : (do
        Lower.check .natOverflow fun ok bad =>
          PTerm.br .ugt y (.imm (LowerRaw.mulImmBound k)) bad ok
        assign x (LowerRaw.mulImmRhs y k)).run st =
        .ok ((), CheckSt st .natOverflow [] [.assign x (LowerRaw.mulImmRhs y k)]
          (.br .ugt y (.imm (LowerRaw.mulImmBound k)) (loc st.next) (loc (st.next + 1)))
          st.fresh) := rfl
    rw [h0] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    exact hrun.symm
  subst hst
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, hbad, ⟨cbk, post, hcb, hcp, hcbody⟩⟩ :=
    check_code hH hC hl ho
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hcur : st.cur < st.next := hl.cur
  have hk0 : 0 < k.toNat := by omega
  have hbound : (LowerRaw.mulImmBound k).toNat = (2 ^ 64 - 1) / k.toNat := by
    simp only [LowerRaw.mulImmBound, UInt64.toNat_div]
    rfl
  cases hz : Lir.Cond.holds .ugt .w64 wy (LowerRaw.mulImmBound k) with
  | false =>
    have hle : wy.toNat ≤ (2 ^ 64 - 1) / k.toNat := by
      have : ¬ wy > LowerRaw.mulImmBound k := by
        intro hgt; simp [Lir.Cond.holds, hgt] at hz
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hbound] at this
      omega
    have hfit : wy.toNat * k.toNat < 2 ^ 64 := by
      have := (Nat.le_div_iff_mul_le hk0).mp hle
      omega
    have hx2 : Lir.execList ρl mem ctx [Lir.Stmt.assign x (LowerRaw.mulImmRhs y k)] =
        some (ρl.insert x (wy * k), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, mulImmRhs_eval (k := k) (mem := mem) (ctx := ctx) hy]
    have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wy) (vb := LowerRaw.mulImmBound k)
      hF hlb hpos hterm.symm hy rfl (by simp [hz]) rfl hcb (by simp [hcp, Lir.bindParams])
    have hfwd : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h2
    have hstar2 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρl rest) :=
      Lir.star_of_step h2
    have h3 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := post)
      hF hcb (by simpa using hcbody) (by simp [Lir.Stmt.isCall]) hx2
    have hstar3 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 1))
          [Lir.Stmt.assign x (LowerRaw.mulImmRhs y k)].reverse.length (ρl.insert x (wy * k))
          rest) := by
      simpa using h3
    exact .inl ⟨hfit, ρl.insert x (wy * k), hstar2.trans hstar3, Lir.env_insert_self ..,
      fun z hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
  | true =>
    have hgt : wy > LowerRaw.mulImmBound k := by
      simpa [Lir.Cond.holds] using hz
    have hge : 2 ^ 64 ≤ wy.toNat * k.toNat := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hbound] at hgt
      have := (Nat.div_lt_iff_lt_mul hk0).mp hgt
      omega
    have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wy) (vb := LowerRaw.mulImmBound k)
      hF hlb hpos hterm.symm hy rfl (by simp [hz]) rfl hbad rfl
    have h3 := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl) hF hbad rfl rfl
    exact .inr ⟨hge, _, _, Lir.star_of_step h2, h3⟩

/-- Core simulation of `LowerRaw.natRaw64` for all 10 `Nat` primitives on already-coerced raw
64-bit operands, in 0 clock steps with the exact result word (`r.toNat = nRes`).
Unchecked (`checked = false`) the caller supplies `nRes < 2^64`. Checked, `natAdd` and `natMul`
need no bound: the result fits in 64 bits, or (exactly when `2^64 ≤ nRes`) the target reaches a
`fail natOverflow` step; every other primitive's result is below `2^64` by its operands. -/
theorem natRaw64_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {checked : Bool} {op : Lam.Prim} {las : List Lir.Arg}
    (hrun : (LowerRaw.natRaw64 f x checked op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {nRes : Nat}
    (hws : Lir.evalArgs ρl las = some ws)
    (hreads : ∀ la ∈ las, ArgReads st.fresh la)
    (hnat : ListRel (fun n w => n < 2 ^ 64 ∧ w = UInt64.ofNat n) ns ws)
    (hsem : op.sem ns = some (.nat nRes))
    (hltRes : checked = false → nRes < 2 ^ 64) :
    (∃ ρl' r,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      r.toNat = nRes ∧
      ρl'[x]? = some r ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    (2 ^ 64 ≤ nRes ∧ ∃ c s',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c s' ∧
      Lir.step lp s' = .fail .natOverflow) := by
  have unpack1 : ∀ {la : Lir.Arg}, las = [la] →
      ∃ p wa, ns = [p] ∧ ws = [wa] ∧ la.eval ρl = some wa ∧ p < 2 ^ 64 ∧ wa = UInt64.ofNat p := by
    intro la hEq; subst hEq
    simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
    cases hla : la.eval ρl with
    | none => simp [hla] at hws
    | some wa =>
      simp only [hla, Option.bind_some, Lir.option_pure, Option.some.injEq] at hws
      subst hws
      cases hnat with
      | cons h1 hnil =>
        cases hnil
        exact ⟨_, wa, rfl, rfl, rfl, h1.1, h1.2⟩
  have unpack2 : ∀ {la lb : Lir.Arg}, las = [la, lb] →
      ∃ p q wa wb, ns = [p, q] ∧ ws = [wa, wb] ∧
        la.eval ρl = some wa ∧ lb.eval ρl = some wb ∧
        p < 2 ^ 64 ∧ wa = UInt64.ofNat p ∧ q < 2 ^ 64 ∧ wb = UInt64.ofNat q := by
    intro la lb hEq; subst hEq
    simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
    cases hla : la.eval ρl with
    | none => simp [hla] at hws
    | some wa =>
      cases hlb : lb.eval ρl with
      | none => simp [hla, hlb] at hws
      | some wb =>
        simp only [hla, hlb, Option.bind_some, Lir.option_pure, Option.some.injEq] at hws
        subst hws
        cases hnat with
        | cons h1 hrest =>
          cases hrest with
          | cons h2 hnil =>
            cases hnil
            exact ⟨_, _, wa, wb, rfl, rfl, rfl, rfl, h1.1, h1.2, h2.1, h2.2⟩
  have toNat_ofNat : ∀ {n : Nat}, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun hn => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  cases op with
  | natAdd =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun; done)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    have hsum : (UInt64.ofNat p + UInt64.ofNat q).toNat = (p + q) % 2 ^ 64 := by
      rw [UInt64.toNat_add, toNat_ofNat hp, toNat_ofNat hq]
    dsimp only [LowerRaw.natRaw64] at hrun
    cases checked with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
        (show (Lir.Rhs.bin .add .w64 la lb).eval ρl mem ctx =
            some (UInt64.ofNat p + UInt64.ofNat q) by
          simp [lir_eval, hla, hlb])
      exact .inl ⟨ρl', _, hstar, by rw [hsum, Nat.mod_eq_of_lt (hltRes rfl)], hρx, hkeep⟩
    | true =>
      simp only [↓reduceIte] at hrun
      rcases ovf_check_star (sup := sup) hF hH hrun hC hl ho hla hlb with
        ⟨hnc, ρl', hstar, hρx, hkeep⟩ | ⟨hc, c, s', hstar, hstep⟩
      · simp only [Lir.Ovf.eval, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, hsum,
          toNat_ofNat hp] at hnc
        have hfit : p + q < 2 ^ 64 := by
          refine Nat.lt_of_not_le fun hge => hnc ?_
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          omega
        refine .inl ⟨ρl', _, hstar, ?_, hρx, hkeep⟩
        simp only [Lir.Ovf.eval]
        rw [hsum, Nat.mod_eq_of_lt hfit]
      · simp only [Lir.Ovf.eval, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hsum,
          toNat_ofNat hp] at hc
        refine .inr ⟨Nat.le_of_not_lt fun hlt => ?_, c, s', hstar, hstep⟩
        rw [Nat.mod_eq_of_lt hlt] at hc
        omega
  | natMul =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun; done)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    have hprod : (UInt64.ofNat p * UInt64.ofNat q).toNat = (p * q) % 2 ^ 64 := by
      rw [UInt64.toNat_mul, toNat_ofNat hp, toNat_ofNat hq]
    dsimp only [LowerRaw.natRaw64] at hrun
    cases checked with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
        (show (Lir.Rhs.bin .mul .w64 la lb).eval ρl mem ctx =
            some (UInt64.ofNat p * UInt64.ofNat q) by
          simp [lir_eval, hla, hlb])
      exact .inl ⟨ρl', _, hstar, by rw [hprod, Nat.mod_eq_of_lt (hltRes rfl)], hρx, hkeep⟩
    | true =>
      simp only [↓reduceIte] at hrun
      cases hm : LowerRaw.mulImm? la lb with
      | none =>
        rw [hm] at hrun
        simp only at hrun
        rcases ovf_check_star (sup := sup) hF hH hrun hC hl ho hla hlb with
          ⟨hnc, ρl', hstar, hρx, hkeep⟩ | ⟨hc, c, s', hstar, hstep⟩
        · simp only [Lir.Ovf.eval, decide_eq_false_iff_not, toNat_ofNat hp, toNat_ofNat hq] at hnc
          refine .inl ⟨ρl', _, hstar, ?_, hρx, hkeep⟩
          simp only [Lir.Ovf.eval]
          rw [hprod, Nat.mod_eq_of_lt (Nat.lt_of_not_le hnc)]
        · simp only [Lir.Ovf.eval, decide_eq_true_eq, toNat_ofNat hp, toNat_ofNat hq] at hc
          exact .inr ⟨hc, c, s', hstar, hstep⟩
      | some yk =>
        obtain ⟨y, k⟩ := yk
        rw [hm] at hrun
        simp only at hrun
        obtain ⟨hk2, hcase⟩ := mulImm?_spec hm
        have hyk : ∃ wy, y.eval ρl = some wy ∧ wy.toNat * k.toNat = p * q := by
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Lir.Arg.eval_imm, Option.some.injEq] at hlb
            refine ⟨UInt64.ofNat p, hla, ?_⟩
            rw [toNat_ofNat hp, hlb, toNat_ofNat hq]
          · simp only [Lir.Arg.eval_imm, Option.some.injEq] at hla
            refine ⟨UInt64.ofNat q, hlb, ?_⟩
            rw [toNat_ofNat hq, hla, toNat_ofNat hp, Nat.mul_comm]
        obtain ⟨wy, hy, hyprod⟩ := hyk
        rcases mulImm_star (rest := rest) hF hH hrun hC hl ho hy hk2 with
          ⟨hfit, ρl', hstar, hρx, hkeep⟩ | ⟨hge, c, s', hstar, hstep⟩
        · refine .inl ⟨ρl', _, hstar, ?_, hρx, fun z _ hz => hkeep z hz⟩
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hfit, hyprod]
        · exact .inr ⟨by rw [← hyprod]; exact hge, c, s', hstar, hstep⟩
  | natSub =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    let wa := UInt64.ofNat p
    let wb := UInt64.ofNat q
    have ha' : la.eval (ρl.insert st.fresh (wa - wb)) = some wa := by
      rw [arg_eval_temp (hreads la (by simp)) (Nat.le_refl _)]; exact hla
    have hb' : lb.eval (ρl.insert st.fresh (wa - wb)) = some wb := by
      rw [arg_eval_temp (hreads lb (by simp)) (Nat.le_refl _)]; exact hlb
    let wRes : Word := if Lir.Cond.holds .ult .w64 wa wb then 0 else wa - wb
    obtain ⟨ρl', hstar, hρx, hkeep⟩ := temp_assign_star (sup := sup) hF hH hrun hC ho hsup
      (show (Lir.Rhs.bin .sub .w64 la lb).eval ρl mem ctx = some (wa - wb) by
        simp [lir_eval, hla, hlb, wa, wb])
      (show (Lir.Rhs.select .ult .w64 la lb (.imm 0) (.v st.fresh)).eval
          (ρl.insert st.fresh (wa - wb)) mem ctx = some wRes by
        simp [Lir.Rhs.eval, ha', hb', wRes])
    refine .inl ⟨ρl', wRes, hstar, ?_, hρx, hkeep⟩
    simp only [wRes, Lir.holds_ult]
    by_cases hlt : p < q
    · have hult : wa < wb := by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat hp, toNat_ofNat hq]; exact hlt
      simp only [decide_eq_true hult, ↓reduceIte, UInt64.toNat_zero]
      omega
    · have hnult : ¬ wa < wb := by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat hp, toNat_ofNat hq]; exact hlt
      simp only [decide_eq_false hnult, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.toNat_sub, toNat_ofNat hp, toNat_ofNat hq]
      omega
  | natDiv =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    cases lb with
    | imm k =>
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hlb
      have hqk : q = k.toNat := by rw [hlb, toNat_ofNat hq]
      dsimp only [LowerRaw.natRaw64] at hrun
      split at hrun
      · rename_i hk0
        have hq0 : q = 0 := by rw [hqk, hk0]; rfl
        obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
          (show (Lir.Rhs.arg (.imm 0)).eval ρl mem ctx = some 0 by simp [Lir.Rhs.eval])
        refine .inl ⟨ρl', 0, hstar, ?_, hρx, hkeep⟩
        simp [hq0]
      · rename_i hkNe
        have hqNe : q ≠ 0 := by
          intro h0; apply hkNe; apply UInt64.toNat_inj.mp; rw [UInt64.toNat_zero]; omega
        obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
          (show (Lir.Rhs.bin .udiv .w64 la (.imm k)).eval ρl mem ctx =
              some (UInt64.ofNat p / k) by
            simp [lir_eval, hla, hkNe])
        refine .inl ⟨ρl', UInt64.ofNat p / k, hstar, ?_, hρx, hkeep⟩
        simp only [beq_iff_eq, hqNe, ↓reduceIte]
        rw [UInt64.toNat_div, toNat_ofNat hp, ← hqk]
    | v y =>
      dsimp only [LowerRaw.natRaw64] at hrun
      obtain ⟨ρl', r, hstar, htoNat, hρx, hkeep⟩ :=
        divModRawW_core (sup := st.fresh) hF hH hrun hC hl ho (Nat.le_refl _) (.inl ⟨rfl, rfl⟩)
          hla hlb (toNat_ofNat hp) (toNat_ofNat hq)
          (by simp only [Src.Width.size, Src.Width.bits]; exact hp)
          (by simp only [Src.Width.size, Src.Width.bits]; exact hq)
          (hreads la (by simp))
      refine .inl ⟨ρl', r, hstar, ?_, hρx, fun z hz hne => hkeep z (Nat.lt_of_lt_of_le hz hsup) hne⟩
      simp only [Src.WordOp.eval, Src.WordResult.val] at htoNat
      by_cases hq0 : q = 0
      · subst hq0; simpa using htoNat
      · simp only [beq_iff_eq, hq0, ↓reduceIte]; exact htoNat
  | natMod =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    cases lb with
    | imm k =>
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hlb
      have hqk : q = k.toNat := by rw [hlb, toNat_ofNat hq]
      dsimp only [LowerRaw.natRaw64] at hrun
      split at hrun
      · rename_i hk0
        have hq0 : q = 0 := by rw [hqk, hk0]; rfl
        obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
          (show (Lir.Rhs.arg la).eval ρl mem ctx = some (UInt64.ofNat p) by
            simp [Lir.Rhs.eval, hla])
        refine .inl ⟨ρl', UInt64.ofNat p, hstar, ?_, hρx, hkeep⟩
        simp [hq0, toNat_ofNat hp]
      · rename_i hkNe
        have hqNe : q ≠ 0 := by
          intro h0; apply hkNe; apply UInt64.toNat_inj.mp; rw [UInt64.toNat_zero]; omega
        obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
          (show (Lir.Rhs.bin .urem .w64 la (.imm k)).eval ρl mem ctx =
              some (UInt64.ofNat p % k) by
            simp [lir_eval, hla, hkNe])
        refine .inl ⟨ρl', UInt64.ofNat p % k, hstar, ?_, hρx, hkeep⟩
        simp only [beq_iff_eq, hqNe, ↓reduceIte]
        rw [UInt64.toNat_mod, toNat_ofNat hp, ← hqk]
    | v y =>
      dsimp only [LowerRaw.natRaw64] at hrun
      obtain ⟨ρl', r, hstar, htoNat, hρx, hkeep⟩ :=
        divModRawW_core (sup := st.fresh) hF hH hrun hC hl ho (Nat.le_refl _) (.inr ⟨rfl, rfl⟩)
          hla hlb (toNat_ofNat hp) (toNat_ofNat hq)
          (by simp only [Src.Width.size, Src.Width.bits]; exact hp)
          (by simp only [Src.Width.size, Src.Width.bits]; exact hq)
          (hreads la (by simp))
      refine .inl ⟨ρl', r, hstar, ?_, hρx, fun z hz hne => hkeep z (Nat.lt_of_lt_of_le hz hsup) hne⟩
      simp only [Src.WordOp.eval, Src.WordResult.val] at htoNat
      by_cases hq0 : q = 0
      · subst hq0; simpa using htoNat
      · simp only [beq_iff_eq, hq0, ↓reduceIte]; exact htoNat
  | natPred =>
    rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, wa, rfl, rfl, hla, hp, rfl⟩ := unpack1 rfl
    simp only [Lam.Prim.sem, Src.PrimOp.eval2, Option.some.injEq, Src.PrimResult.nat.injEq] at hsem
    subst hsem
    let wa := UInt64.ofNat p
    have ha' : la.eval (ρl.insert st.fresh (wa - 1)) = some wa := by
      rw [arg_eval_temp (hreads la (by simp)) (Nat.le_refl _)]; exact hla
    let wRes : Word := if Lir.Cond.holds .eq .w64 wa 0 then 0 else wa - 1
    obtain ⟨ρl', hstar, hρx, hkeep⟩ := temp_assign_star (sup := sup) hF hH hrun hC ho hsup
      (show (Lir.Rhs.bin .sub .w64 la (.imm 1)).eval ρl mem ctx = some (wa - 1) by
        simp [lir_eval, hla, wa])
      (show (Lir.Rhs.select .eq .w64 la (.imm 0) (.imm 0) (.v st.fresh)).eval
          (ρl.insert st.fresh (wa - 1)) mem ctx = some wRes by
        simp [Lir.Rhs.eval, ha', wRes])
    refine .inl ⟨ρl', wRes, hstar, ?_, hρx, hkeep⟩
    simp only [wRes, Lir.holds_eq]
    by_cases hp0 : p = 0
    · subst hp0
      have heq : wa = 0 := rfl
      simp only [decide_eq_true heq, ↓reduceIte]
      rfl
    · have hne : wa ≠ 0 := by
        intro h
        have := congrArg UInt64.toNat h
        rw [toNat_ofNat hp] at this; exact hp0 this
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.toNat_sub, toNat_ofNat hp, show (1 : UInt64).toNat = 1 by decide]
      omega
  | natLand =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
      (show (Lir.Rhs.bin .and .w64 la lb).eval ρl mem ctx = some (UInt64.ofNat p &&& UInt64.ofNat q) by
        simp [lir_eval, hla, hlb])
    refine .inl ⟨ρl', UInt64.ofNat p &&& UInt64.ofNat q, hstar, ?_, hρx, hkeep⟩
    rw [UInt64.toNat_and, toNat_ofNat hp, toNat_ofNat hq]
  | natLor =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
      (show (Lir.Rhs.bin .or .w64 la lb).eval ρl mem ctx = some (UInt64.ofNat p ||| UInt64.ofNat q) by
        simp [lir_eval, hla, hlb])
    refine .inl ⟨ρl', UInt64.ofNat p ||| UInt64.ofNat q, hstar, ?_, hρx, hkeep⟩
    rw [UInt64.toNat_or, toNat_ofNat hp, toNat_ofNat hq]
  | natXor =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
      (show (Lir.Rhs.bin .xor .w64 la lb).eval ρl mem ctx = some (UInt64.ofNat p ^^^ UInt64.ofNat q) by
        simp [lir_eval, hla, hlb])
    refine .inl ⟨ρl', UInt64.ofNat p ^^^ UInt64.ofNat q, hstar, ?_, hρx, hkeep⟩
    rw [UInt64.toNat_xor, toNat_ofNat hp, toNat_ofNat hq]
  | natShr =>
    rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun)
    obtain ⟨p, q, wa, wb, rfl, rfl, hla, hlb, hp, rfl, hq, rfl⟩ := unpack2 rfl
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
      Src.PrimResult.nat.injEq] at hsem
    subst hsem
    rw [nat_shiftRight_eval2 p q hp]
    cases lb with
    | imm k =>
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hlb
      have hqk : q = k.toNat := by rw [hlb, toNat_ofNat hq]
      dsimp only [LowerRaw.natRaw64] at hrun
      by_cases hlt64 : k.toNat < 64
      · simp only [hlt64, ↓reduceIte] at hrun
        obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
          (show (Lir.Rhs.bin .shr .w64 la (.imm k)).eval ρl mem ctx =
              some (UInt64.ofNat p >>> (k &&& 63)) by
            simp [lir_eval, hla])
        refine .inl ⟨ρl', UInt64.ofNat p >>> (k &&& 63), hstar, ?_, hρx, hkeep⟩
        simp only [hqk, hlt64, ↓reduceIte]
        have hmask : (k &&& 63).toNat = k.toNat := by
          rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt64]
        rw [UInt64.toNat_shiftRight, toNat_ofNat hp, hmask, Nat.mod_eq_of_lt hlt64,
          Nat.shiftRight_eq_div_pow]
      · simp only [hlt64, ↓reduceIte] at hrun
        obtain ⟨ρl', hstar, hρx, hkeep⟩ := single_assign_star (sup := sup) hF hH hrun hC ho
          (show (Lir.Rhs.arg (.imm 0)).eval ρl mem ctx = some 0 by simp [Lir.Rhs.eval])
        refine .inl ⟨ρl', 0, hstar, ?_, hρx, hkeep⟩
        simp only [hqk, hlt64, ↓reduceIte]; rfl
    | v y =>
      dsimp only [LowerRaw.natRaw64] at hrun
      let wa := UInt64.ofNat p
      let wb := UInt64.ofNat q
      let ws' := wa >>> (wb &&& 63)
      have hb' : (Lir.Arg.v y).eval (ρl.insert st.fresh ws') = some wb := by
        rw [arg_eval_temp (hreads (.v y) (by simp)) (Nat.le_refl _)]; exact hlb
      let wRes : Word := if Lir.Cond.holds .uge .w64 wb 64 then 0 else ws'
      obtain ⟨ρl', hstar, hρx, hkeep⟩ := temp_assign_star (sup := sup) hF hH hrun hC ho hsup
        (show (Lir.Rhs.bin .shr .w64 la (.v y)).eval ρl mem ctx = some ws' by
          simp [lir_eval, hla, hlb, wa, wb, ws'])
        (show (Lir.Rhs.select .uge .w64 (.v y) (.imm 64) (.imm 0) (.v st.fresh)).eval
            (ρl.insert st.fresh ws') mem ctx = some wRes by
          simp [Lir.Rhs.eval, hb', wRes])
      refine .inl ⟨ρl', wRes, hstar, ?_, hρx, hkeep⟩
      simp only [wRes, Lir.holds_uge]
      by_cases hlt64 : q < 64
      · have hng : ¬ (64 : Word) ≤ wb := by
          rw [UInt64.le_iff_toNat_le, toNat_ofNat hq,
            show (64 : UInt64).toNat = 64 by decide]; omega
        simp only [decide_eq_false hng, Bool.false_eq_true, ↓reduceIte, hlt64]
        have hmask : (wb &&& 63).toNat = q := by
          rw [UInt64.toNat_and, toNat_ofNat hq, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt64]
        rw [UInt64.toNat_shiftRight, toNat_ofNat hp, hmask, Nat.mod_eq_of_lt hlt64,
          Nat.shiftRight_eq_div_pow]
      · have hge : (64 : Word) ≤ wb := by
          rw [UInt64.le_iff_toNat_le, toNat_ofNat hq,
            show (64 : UInt64).toNat = 64 by decide]; omega
        simp only [decide_eq_true hge, ↓reduceIte, hlt64]
        rfl
  | _ =>
    simp [LowerRaw.natRaw64, throw, throwThe, MonadExceptOf.throw, StateT.lift,
      StateT.run, Except.bind, bind] at hrun

/-- `natMul` by an immediate factor `k ≥ 2` compared with an operand bound `B` no larger than
`(2^64 − 1) / k` (`LowerRaw.natRaw64At`'s capped form): with `y.toNat ≤ B` it binds `x` to
`y * k` in 0 clock steps, the product being below `2^64`; otherwise the target reaches a
`fail natOverflow` step. -/
private theorem mulCap_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {y : Lir.Arg} {k B : Word}
    (hrun : (do
        Lower.check .natOverflow fun ok bad =>
          PTerm.br .ugt y (.imm B) bad ok
        assign x (LowerRaw.mulImmRhs y k)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame} {wy : Word}
    (hy : y.eval ρl = some wy) (hk : 2 ≤ k.toNat) (hB : B.toNat ≤ (2 ^ 64 - 1) / k.toNat) :
    (wy.toNat * k.toNat < 2 ^ 64 ∧ ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (wy * k) ∧ ∀ z, z ≠ x → ρl'[z]? = ρl[z]?) ∨
    (∃ c s',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c s' ∧
      Lir.step lp s' = .fail .natOverflow) := by
  have hst : st' = CheckSt st .natOverflow [] [.assign x (LowerRaw.mulImmRhs y k)]
      (.br .ugt y (.imm B) (loc st.next) (loc (st.next + 1))) st.fresh := by
    have h0 : (do
        Lower.check .natOverflow fun ok bad =>
          PTerm.br .ugt y (.imm B) bad ok
        assign x (LowerRaw.mulImmRhs y k)).run st =
        .ok ((), CheckSt st .natOverflow [] [.assign x (LowerRaw.mulImmRhs y k)]
          (.br .ugt y (.imm B) (loc st.next) (loc (st.next + 1)))
          st.fresh) := rfl
    rw [h0] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    exact hrun.symm
  subst hst
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, hbad, ⟨cbk, post, hcb, hcp, hcbody⟩⟩ :=
    check_code hH hC hl ho
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hcur : st.cur < st.next := hl.cur
  have hk0 : 0 < k.toNat := by omega
  cases hz : Lir.Cond.holds .ugt .w64 wy B with
  | false =>
    have hle : wy.toNat ≤ (2 ^ 64 - 1) / k.toNat := by
      have : ¬ wy > B := by
        intro hgt; simp [Lir.Cond.holds, hgt] at hz
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at this
      omega
    have hfit : wy.toNat * k.toNat < 2 ^ 64 := by
      have := (Nat.le_div_iff_mul_le hk0).mp hle
      omega
    have hx2 : Lir.execList ρl mem ctx [Lir.Stmt.assign x (LowerRaw.mulImmRhs y k)] =
        some (ρl.insert x (wy * k), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, mulImmRhs_eval (k := k) (mem := mem) (ctx := ctx) hy]
    have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wy) (vb := B)
      hF hlb hpos hterm.symm hy rfl (by simp [hz]) rfl hcb (by simp [hcp, Lir.bindParams])
    have hfwd : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h2
    have hstar2 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρl rest) :=
      Lir.star_of_step h2
    have h3 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := post)
      hF hcb (by simpa using hcbody) (by simp [Lir.Stmt.isCall]) hx2
    have hstar3 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 1))
          [Lir.Stmt.assign x (LowerRaw.mulImmRhs y k)].reverse.length (ρl.insert x (wy * k))
          rest) := by
      simpa using h3
    exact .inl ⟨hfit, ρl.insert x (wy * k), hstar2.trans hstar3, Lir.env_insert_self ..,
      fun z hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
  | true =>
    have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wy) (vb := B)
      hF hlb hpos hterm.symm hy rfl (by simp [hz]) rfl hbad rfl
    have h3 := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρl) hF hbad rfl rfl
    exact .inr ⟨_, _, Lir.star_of_step h2, h3⟩

private theorem capBound_le (c k : Word) :
    (LowerRaw.capBound c k).toNat ≤ (2 ^ 64 - 1) / k.toNat := by
  have hm : (LowerRaw.mulImmBound k).toNat = (2 ^ 64 - 1) / k.toNat := by
    simp only [LowerRaw.mulImmBound, UInt64.toNat_div]
    rfl
  unfold LowerRaw.capBound
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    omega
  · omega

/-- Core simulation of `LowerRaw.natRaw64At`: as `natRaw64_core`, the result bound into `x` or a
`fail natOverflow` step; a capped product stops whenever its operand exceeds the cap. -/
private theorem natRaw64At_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {checked : Bool} {cap : Option Word} {op : Lam.Prim}
    {las : List Lir.Arg}
    (hrun : (LowerRaw.natRaw64At f x checked cap op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {nRes : Nat}
    (hws : Lir.evalArgs ρl las = some ws)
    (hreads : ∀ la ∈ las, ArgReads st.fresh la)
    (hnat : ListRel (fun n w => n < 2 ^ 64 ∧ w = UInt64.ofNat n) ns ws)
    (hsem : op.sem ns = some (.nat nRes))
    (hltRes : checked = false → nRes < 2 ^ 64) :
    (∃ ρl' r,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      r.toNat = nRes ∧
      ρl'[x]? = some r ∧
      ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    (∃ c s',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c s' ∧
      Lir.step lp s' = .fail .natOverflow) := by
  have plain : (LowerRaw.natRaw64 f x checked op las).run st = .ok ((), st') →
      (∃ ρl' r,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
          (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        r.toNat = nRes ∧
        ρl'[x]? = some r ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
      (∃ c s',
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c s' ∧
        Lir.step lp s' = .fail .natOverflow) := fun h =>
    (natRaw64_core (sup := sup) hF hH h hC hl ho hsup hws hreads hnat hsem hltRes).imp id
      fun ⟨_, hf⟩ => hf
  unfold LowerRaw.natRaw64At at hrun
  split at hrun
  · rename_i c la lb
    split at hrun
    · rename_i y k hm
      obtain ⟨hk2, hcase⟩ := mulImm?_spec hm
      have toNat_ofNat : ∀ {n : Nat}, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun hn => by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
      simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
      cases hla : la.eval ρl with
      | none => simp [hla] at hws
      | some wa =>
        cases hlb : lb.eval ρl with
        | none => simp [hla, hlb] at hws
        | some wb =>
          simp only [hla, hlb, Option.bind_some, Lir.option_pure, Option.some.injEq] at hws
          subst hws
          cases hnat with
          | cons h1 hrest =>
            cases hrest with
            | cons h2 hnil =>
              cases hnil
              rename_i p q
              obtain ⟨hp, rfl⟩ := h1
              obtain ⟨hq, rfl⟩ := h2
              simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq,
                Src.PrimResult.nat.injEq] at hsem
              subst hsem
              have hyk : ∃ wy, y.eval ρl = some wy ∧ wy.toNat * k.toNat = p * q := by
                rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [Lir.Arg.eval_imm, Option.some.injEq] at hlb
                  refine ⟨UInt64.ofNat p, hla, ?_⟩
                  rw [toNat_ofNat hp, hlb, toNat_ofNat hq]
                · simp only [Lir.Arg.eval_imm, Option.some.injEq] at hla
                  refine ⟨UInt64.ofNat q, hlb, ?_⟩
                  rw [toNat_ofNat hq, hla, toNat_ofNat hp, Nat.mul_comm]
              obtain ⟨wy, hy, hyprod⟩ := hyk
              rcases mulCap_star (rest := rest) hF hH hrun hC hl ho hy hk2
                  (capBound_le c k) with
                ⟨hfit, ρl', hstar, hρx, hkeep⟩ | hfail
              · refine .inl ⟨ρl', _, hstar, ?_, hρx, fun z _ hz => hkeep z hz⟩
                rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hfit, hyprod]
              · exact .inr hfail
    · exact plain hrun
  · exact plain hrun

/-- `sumCap k c` is the largest operand whose product by `k` plus `c` stays below `2^64`: past
it, the sum reaches `2^64`. -/
theorem sumCap_stop {k c n : Nat} (hk : 0 < k) (hc : c < 2 ^ 64)
    (hn : (LowerRaw.sumCap k c).toNat < n) : 2 ^ 64 ≤ n * k + c := by
  have hq : (2 ^ 64 - 1 - c) / k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have htn : (LowerRaw.sumCap k c).toNat = (2 ^ 64 - 1 - c) / k := by
    simp only [LowerRaw.sumCap, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hq
  rw [htn] at hn
  have hlt := Nat.lt_mul_div_succ (2 ^ 64 - 1 - c) hk
  have hle : k * ((2 ^ 64 - 1 - c) / k + 1) ≤ n * k := by
    rw [Nat.mul_comm n k]
    exact Nat.mul_le_mul_left k hn
  omega

/-- A cap `mulCaps` gives the product `x` comes from two adjacent instructions of one block of
`f`: `x := k * v` with a literal `k ≥ 2` and, right after it, `z := x + c` with a literal `c`; an
operand above the cap whose product fits makes that sum reach `2^64`. -/
theorem mulCaps_spec {P : Cfg.Program} {f x : Nat} {B : Word}
    (h : LowerRaw.mulCaps P f x = some B) :
    ∃ fd b pre post as z bs k c,
      P.fun? f = some fd ∧ b ∈ fd.blocks ∧
      b.body = pre ++ .bind x (.fir (.prim .natMul as)) ::
        .bind z (.fir (.prim .natAdd bs)) :: post ∧
      LowerRaw.mulLitFactor? as = some k ∧ LowerRaw.addLitTo? x bs = some c ∧
      ∀ n, B.toNat < n → 2 ^ 64 ≤ n * k + c := by
  unfold LowerRaw.mulCaps at h
  cases hfd : P.fun? f with
  | none => simp [hfd] at h
  | some fd =>
    simp only [hfd] at h
    obtain ⟨b, hb, hbody⟩ := List.exists_of_findSome?_eq_some h
    have body : ∀ (is : List Cfg.Instr), LowerRaw.bodyMulCap x is = some B →
        ∃ pre post as z bs k c,
          is = pre ++ .bind x (.fir (.prim .natMul as)) ::
            .bind z (.fir (.prim .natAdd bs)) :: post ∧
          LowerRaw.mulLitFactor? as = some k ∧ LowerRaw.addLitTo? x bs = some c ∧
          B = LowerRaw.sumCap k c ∧ 2 ≤ k ∧ c < 2 ^ 64 := by
      intro is
      induction is with
      | nil => intro h; simp [LowerRaw.bodyMulCap] at h
      | cons i tl ih =>
        intro h
        cases tl with
        | nil => simp [LowerRaw.bodyMulCap] at h
        | cons j rest =>
          simp only [LowerRaw.bodyMulCap] at h
          cases hp : LowerRaw.pairMulCap x i j with
          | none =>
            simp only [hp, Option.orElse_none] at h
            obtain ⟨pre, post, as, z, bs, k, c, heq, hk, hc, hB, hk2, hc64⟩ := ih h
            exact ⟨i :: pre, post, as, z, bs, k, c, by simp [heq], hk, hc, hB, hk2, hc64⟩
          | some B' =>
            simp only [hp, Option.orElse_some, Option.some.injEq] at h
            subst h
            unfold LowerRaw.pairMulCap at hp
            split at hp
            · rename_i y as z bs
              by_cases hyx : y = x
              · subst hyx
                simp only [beq_self_eq_true, ↓reduceIte] at hp
                cases hk : LowerRaw.mulLitFactor? as with
                | none => simp [hk] at hp
                | some k =>
                  cases hc : LowerRaw.addLitTo? y bs with
                  | none => simp [hk, hc] at hp
                  | some c =>
                    simp only [hk, hc, Option.some.injEq] at hp
                    have hk2 : 2 ≤ k := by
                      unfold LowerRaw.mulLitFactor? at hk
                      split at hk <;> (try split at hk) <;> simp_all
                    have hc64 : c < 2 ^ 64 := by
                      unfold LowerRaw.addLitTo? at hc
                      split at hc <;> (try split at hc) <;> simp_all
                    exact ⟨[], rest, as, z, bs, k, c, rfl, hk, hc, hp.symm, hk2, hc64⟩
              · simp [hyx] at hp
            · simp at hp
    obtain ⟨pre, post, as, z, bs, k, c, heq, hk, hc, rfl, hk2, hc64⟩ := body _ hbody
    exact ⟨fd, b, pre, post, as, z, bs, k, c, rfl, hb, heq, hk, hc,
      fun n hn => sumCap_stop (by omega) hc64 hn⟩

/-- Full simulation of `LowerRaw.withCoercedArgs f R (List.replicate as.length (some .w64)) as
(natRaw64At f x checked (R.mulCap f x) op)` when `R.varWidth f x = some sw` and `LowerRaw.isNatRaw64 op as = true`,
with `checked = R.checkedVar f x` (an unchecked result is bounded by `hunchecked`): the result is
bound into `x`, or the target fails. -/
private theorem natRaw64_sim {R : LowerRaw.RawTables} {f : Fir.FunId}
    {lp : Lir.Program} {ctx : Word} {sup fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {sw : Src.Width} {op : Lam.Prim} {as : List Fir.Arg}
    (hwx : R.varWidth f x = some sw)
    (hrun : (LowerRaw.withCoercedArgs f R (List.replicate as.length (some .w64)) as
      (LowerRaw.natRaw64At f x (R.checkedVar f x) (R.mulCap f x) op)).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    {addresses : AddressMap} {Fp : Nat → Prop} {ρ : Own.Env} {ρl : Lir.Env}
    {mem : X86.Memory} {rest : List Lir.Frame} {vs : List Own.RVal} {v : Own.RVal}
    (words : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl)
    (hlive : ∀ a ∈ as, LiveArg Fp a)
    (hvs : Own.evalArgs ρ as = some vs)
    (hres : Own.primResult (ownTables R.base) op vs = .ok v)
    (hfitRes : WantFit (some sw) v)
    (hunchecked : R.checkedVar f x = false → ∀ n, v = .lit (.nat n) → n < sw.size) :
    (∃ after,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length after rest) ∧
      FusedWords addresses (OmitW (R.varWidth f) Fp) sup (ρ.insert x v) after ∧
      RawWordsW (R.varWidth f) (ρ.insert x v) after) ∨
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨nRes, rfl, hltSw⟩ := hfitRes
  have hltUnchecked : R.checkedVar f x = false → nRes < 2 ^ 64 := fun hc =>
    Nat.lt_of_lt_of_le (hunchecked hc nRes rfl) (width_size_le_u64 sw)
  rcases withCoercedArgs_run hrun with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
  · obtain ⟨hgCo, hl₁, ho₁⟩ := mono_coerceArgs f R (List.replicate as.length (some .w64)) as hco hl ho
    have hC₁ : Ext C st₁ := (mono_natRaw64At f x _ _ op las hk hl₁ ho₁).1.ext hC
    have hnatPrim : ∃ ns, Own.natArgs vs = some ns ∧ op.sem ns = some (.nat nRes) := by
      have hprim := hres
      unfold Own.primResult at hprim
      cases hn : Own.natArgs vs with
      | none => simp [hn] at hprim
      | some ns =>
        simp only [hn] at hprim
        cases hs : op.sem ns with
        | none => simp [hs] at hprim
        | some r =>
          cases r with
          | nat m =>
            simp only [hs, Sem.Result.ok.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hprim
            subst hprim; exact ⟨ns, rfl, hs⟩
          | bool b =>
            simp only [hs] at hprim
            cases hc : (if b then (ownTables R.base).known.boolTrue else (ownTables R.base).known.boolFalse) with
            | none => simp [hc] at hprim
            | some c =>
              simp only [hc, Sem.Result.ofOption] at hprim
              unfold Own.ctor0Of at hprim
              cases hinfo : Fir.CtorInfo.ofKey (ownTables R.base).ctors c with
              | none => simp [hinfo] at hprim
              | some info =>
                simp only [hinfo] at hprim
                by_cases hfl : info.fieldless <;> simp [hfl] at hprim
    obtain ⟨ns, hnat, hsem⟩ := hnatPrim
    -- Coerce all arguments via `toRaw_star` by induction on `as`
    have hcoAll : ∀ {as' : List Fir.Arg} {las' : List Lir.Arg} {vs' : List Own.RVal}
        {ns' : List Nat} {st0 st0' : St} {ρl0 : Lir.Env},
        (LowerRaw.coerceArgs f R (List.replicate as'.length (some .w64)) as').run st0 =
          .ok (some las', st0') →
        Ext C st0' → Labels st0 → Open st0 → sup ≤ st0.fresh →
        FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρl0 →
        RawWordsW (R.varWidth f) ρ ρl0 →
        (∀ a ∈ as', LiveArg Fp a) →
        Own.evalArgs ρ as' = some vs' →
        Own.natArgs vs' = some ns' →
        ∃ ρl1 ws',
          Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st0.cur) st0.acc.length ρl0 rest) 0
            (Lir.atState mem ctx fn (off + st0'.cur) st0'.acc.length ρl1 rest) ∧
          (∀ y, y < st0.fresh → ρl1[y]? = ρl0[y]?) ∧
          Lir.evalArgs ρl1 las' = some ws' ∧
          (∀ la ∈ las', ArgReads st0'.fresh la) ∧
          ListRel (fun n w => n < 2 ^ 64 ∧ w = UInt64.ofNat n) ns' ws' := by
      intro as'
      induction as' with
      | nil =>
        intro las' vs' ns' st0 st0' ρl0 hco' _ _ _ _ _ _ _ hvs' hnat'
        simp only [LowerRaw.coerceArgs, StateT.run, pure,
          StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hco'
        obtain ⟨rfl, rfl⟩ := hco'
        simp only [Own.evalArgs, Option.some.injEq] at hvs'; subst hvs'
        simp only [Own.natArgs, Option.some.injEq] at hnat'; subst hnat'
        exact ⟨ρl0, [], .refl _, fun _ _ => rfl, rfl, (fun _ h => by cases h), .nil⟩
      | cons a tail ih =>
        intro las' vs' ns' st0 st0' ρl0 hco' hC0 hl0 ho0 hsup0 words0 raws0 hlive0 hvs' hnat'
        simp only [List.length_cons, List.replicate_succ, LowerRaw.coerceArgs, List.headD_cons,
          List.tail_cons, LowerRaw.coerceAt] at hco'
        obtain ⟨oa, stA, h1, hco1⟩ := run_bind hco'
        cases oa with
        | none => simp [StateT.run, pure, StateT.pure, Except.pure] at hco1
        | some la =>
          obtain ⟨oas, stB, h2, hp⟩ := run_bind hco1
          cases oas with
          | none => simp [StateT.run, pure, StateT.pure, Except.pure] at hp
          | some restLas =>
            simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
              Option.some.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            simp only [Own.evalArgs] at hvs'
            cases hva : Own.evalArg ρ a with
            | none => simp [hva] at hvs'
            | some va =>
              cases hvtail : Own.evalArgs ρ tail with
              | none => simp [hva, hvtail] at hvs'
              | some vsTail =>
                simp only [hva, hvtail, Option.some.injEq] at hvs'
                subst hvs'
                have hns : ∃ p nsTail, va = .lit (.nat p) ∧ ns' = p :: nsTail ∧
                    Own.natArgs vsTail = some nsTail := by
                  cases va with
                  | lit l =>
                    cases l with
                    | nat p =>
                      simp only [Own.natArgs] at hnat'
                      cases hnt : Own.natArgs vsTail with
                      | none => simp [hnt] at hnat'
                      | some nt =>
                        simp only [hnt, Option.map_some, Option.some.injEq] at hnat'
                        exact ⟨p, nt, rfl, hnat'.symm, rfl⟩
                    | str _ => simp [Own.natArgs] at hnat'
                  | ctor0 _ | loc _ | erased => simp [Own.natArgs] at hnat'
                obtain ⟨p, nsTail, rfl, rfl, hnt⟩ := hns
                obtain ⟨hgA, hlA, hoA⟩ := mono_toRaw f R a h1 hl0 ho0
                obtain ⟨hgB, _, _⟩ := mono_coerceArgs f R (List.replicate tail.length (some .w64))
                  tail h2 hlA hoA
                have hCA : Ext C stA := hgB.ext hC0
                obtain ⟨ρlA, wa, hstarA, hkeepA, hla, hltp, rfl, hrdA⟩ :=
                  toRaw_star (mem := mem) (ctx := ctx) (rest := rest)
                    hF hH h1 hCA ho0 hsup0 words0 raws0 (hlive0 a (by simp)) hva
                have wordsA : FusedWords addresses (OmitW (R.varWidth f) Fp) sup ρ ρlA :=
                  words0.agree fun lookup _ =>
                    hkeepA _ (Nat.lt_of_lt_of_le (words0.dom lookup) hsup0)
                have rawsA : RawWordsW (R.varWidth f) ρ ρlA :=
                  raws0.agree fun lookup _ =>
                    hkeepA _ (Nat.lt_of_lt_of_le (words0.dom lookup) hsup0)
                obtain ⟨ρlB, wsTail, hstarB, hkeepB, hrestEval, hrestRd, hrelTail⟩ :=
                  ih h2 hC0 hlA hoA (Nat.le_trans hsup0 hgA.fresh) wordsA rawsA
                    (fun a' ha' => hlive0 a' (List.mem_cons_of_mem _ ha')) hvtail hnt
                have hlaB : la.eval ρlB = some (UInt64.ofNat p) := by
                  cases la with
                  | imm wi => simpa using hla
                  | v y =>
                    have hyA : y < stA.fresh := hrdA y rfl
                    simp only [Lir.Arg.eval] at hla ⊢
                    rw [hkeepB y hyA]; exact hla
                refine ⟨ρlB, UInt64.ofNat p :: wsTail, hstarA.trans hstarB,
                  fun y hy => (hkeepB y (Nat.lt_of_lt_of_le hy hgA.fresh)).trans (hkeepA y hy),
                  by simp [Lir.evalArgs_cons, hlaB, hrestEval],
                  fun la' hla' => ?_,
                  .cons ⟨hltp, rfl⟩ hrelTail⟩
                rcases List.mem_cons.mp hla' with rfl | hmem
                · intro y hy; exact Nat.lt_of_lt_of_le (hrdA y hy) hgB.fresh
                · exact hrestRd la' hmem
    obtain ⟨ρl₁, ws, hstarCo, hkeepCo, hwsEval, hreads, hrel⟩ :=
      hcoAll hco hC₁ hl ho hsup words raws hlive hvs hnat
    rcases natRaw64At_core (sup := sup) hF hH hk hC hl₁ ho₁ (Nat.le_trans hsup hgCo.fresh)
        hwsEval hreads hrel hsem hltUnchecked with
      ⟨ρl₂, r, hstarOp, htoNat, hρx, hkeepOp⟩ | ⟨c, s', hstarF, hstepF⟩
    · have hrawRes : RawValW sw (.lit (.nat nRes)) r :=
        RawValW.of_toNat htoNat (WantFit.lt_size_of_toNat hltSw htoNat)
      have hkeepAll : ∀ y < sup, y ≠ x → ∀ w0, ρl[y]? = some w0 → ρl₂[y]? = some w0 := by
        intro y hy hne w0 hw0
        rw [hkeepOp y hy hne, hkeepCo y (Nat.lt_of_lt_of_le hy hsup), hw0]
      obtain ⟨hW', hR'⟩ := update_envs_raw words raws hx hwx hrawRes hρx hkeepAll
      exact .inl ⟨ρl₂, hstarCo.trans hstarOp, hW', hR'⟩
    · exact .inr (Lir.fails_of_star (hstarCo.trans hstarF) hstepF)
  · cases hf

/-- **`CursorRaw.step_prim_nonWord`**: simulates `.bind x (.fir (.prim op as))` for every non-word,
non-array primitive `op` (covering fused-last comparisons, raw comparisons via `raw_compare_sim`,
direct raw 64-bit `Nat` primitives via `natRaw64_sim`, and all remaining `Nat` primitives with
optional `shr 1` untagging into a raw destination). -/
theorem CursorRaw.step_prim_nonWord {R : LowerRaw.RawTables} (hT : BoolsOk R.base)
    {P : Cfg.Program} {lp : Lir.Program}
    (pow : lp.funcs[R.base.natPow]? = some Procs.natPow)
    (gcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x : Nat} {op : Lam.Prim} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim op as)) :: tail)
    (hnotWord : ∀ w o, op ≠ .word w o) (hnotArr : ∀ o, op ≠ .arr o)
    (hcmpTagged : ∀ c, compareOf op = some c → R.varWidth source.fn x = none)
    (real : x < bound)
    {H H' : Own.Heap} {v : Own.RVal}
    (effect : Own.evalRhs .rc (ownTables R.base) source.env H (.fir (.prim op as)) = .ok (v, H'))
    (hfitRes : WantFit (R.varWidth source.fn x) v)
    (hunchecked : R.checkedVar source.fn x = false →
      ∀ sw n, R.varWidth source.fn x = some sw → v = .lit (.nat n) → n < sw.size)
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    H' = H ∧
    ((∃ charge after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) charge
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      CursorRaw R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
        (source.env.insert x v) after.env ∧
      RawWordsW (R.varWidth source.fn) (source.env.insert x v) after.env ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        FusedDone R.base fd block { source with rest := tail, env := source.env.insert x v }) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers)) := by
  obtain ⟨sameH, vs, hvs, hres⟩ := evalRhs_prim effect
  refine ⟨sameH, ?_⟩
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  by_cases last : (fusable R.base (useCounts fd) block).isSome = true ∧ tail = []
  · obtain ⟨someFused, rfl⟩ := last
    obtain ⟨⟨init, cond, a, b⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨y, op', alts, default, equal, rfl, comparison, term⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
    obtain ⟨rfl, rfl, rfl⟩ := equal
    have omitted : Fused R.base fd x :=
      ⟨source.blk, block, pre, cond, a, b, alts, default, blockLookup, fused, term⟩
    obtain ⟨va, vb, rfl⟩ := evalArgs_two hvs
    have different : ∀ z ∈ Cfg.Check.argVars [a, b], z ≠ x := by
      intro z member eq; subst z
      exact instr_live (T := R.base) blockLookup body x (by simpa [Cfg.Check.rhsVars] using member) omitted
    have hxTagged := hcmpTagged cond comparison
    let after : Lir.Frame := { target with dsts := [] }
    refine .inl ⟨0, after, rfl, .refl _, ?_,
      words.bind_omitted real (omitW_of_fused omitted) v,
      raws.insert_dead hxTagged v, ?_⟩
    · refine ⟨fd, block, function, starts, off, chunk, state, final,
        lookup, blockLookup, targetLookup, layout, start, held, ?_, extension, labeled, opened,
        fresh, ⟨pre ++ [.bind x (.fir (.prim op [a, b]))], by simpa using body⟩, fn, label, pos⟩
      unfold restActRaw at lowering ⊢
      simp only [fused] at lowering ⊢
      simpa using lowering
    · intro block' blockLookup'
      rw [blockLookup] at blockLookup'; cases blockLookup'
      intro init' cond' a' b' fused' _
      rw [fused] at fused'
      simp only [Option.some.injEq, Prod.mk.injEq] at fused'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := fused'
      exact ⟨x, op, va, vb, v, body.symm,
        by rw [evalArgs_insert_irrel different]; exact hvs, hres, NatMap.get?_insert_self ..⟩
  · have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] :=
      fun someFused empty => last ⟨someFused, empty⟩
    have hdone : ∀ block', fd.blocks[source.blk]? = some block' →
        FusedDone R.base fd block' { source with rest := tail, env := source.env.insert x v } := by
      intro block' blockLookup'
      rw [blockLookup] at blockLookup'; cases blockLookup'
      intro _ _ _ _ fused empty
      exact False.elim ((unfused (by simp [fused])) empty)
    obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
    · obtain ⟨grows, labeled', opened'⟩ := mono_instrRaw lowered labeled opened
      have nextExt : Ext chunk next := (restRaw_grows rest labeled' opened').ext extension
      -- Check if we took the raw-comparison branch
      have hnonWordOp : match op with | .word _ _ => False | _ => True := by
        cases op with
        | word w o => exact absurd rfl (hnotWord w o)
        | _ => trivial
      by_cases hrawCmp : ∃ c a b, compareOf op = some c ∧ as = [a, b] ∧
          LowerRaw.hasRawVar R source.fn [a, b] = true
      · obtain ⟨c, a, b, hc, rfl, hraw⟩ := hrawCmp
        have hxTagged := hcmpTagged c hc
        obtain ⟨_, afterEnv, hstar, hW', hR'⟩ :=
          raw_compare_sim hT targetLookup held hc hraw hxTagged lowered nextExt labeled opened
            hsup real words raws hlive effect
        let afterFrame : Lir.Frame :=
          { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := afterEnv }
        refine .inl ⟨0, afterFrame, rfl, ?_, ?_, hW', hR', hdone⟩
        · simpa only [fn, label, pos] using hstar
        · exact ⟨fd, block, function, starts, off, chunk, next, final,
            lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
            labeled', opened', Nat.le_trans fresh grows.fresh,
            ⟨pre ++ [.bind x (.fir (.prim op [a, b]))], by simpa using body⟩, rfl, rfl, rfl⟩
      · by_cases hnatRaw : ((R.varWidth source.fn x).isSome && LowerRaw.isNatRaw64 op as) = true
        · simp only [Bool.and_eq_true] at hnatRaw
          obtain ⟨hxSome, his⟩ := hnatRaw
          obtain ⟨sw, hwx⟩ := Option.isSome_iff_exists.mp hxSome
          have hstepRaw : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op as))) =
              LowerRaw.withCoercedArgs source.fn R (List.replicate as.length (some .w64)) as
                (LowerRaw.natRaw64At source.fn x (R.checkedVar source.fn x) (R.mulCap source.fn x) op) := by
            cases op <;> rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
              simp [LowerRaw.isNatRaw64] at his
            all_goals simp [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64, hwx]
          rw [hstepRaw] at lowered
          rw [hwx] at hfitRes
          rcases natRaw64_sim targetLookup held hwx lowered nextExt labeled opened hsup real
              words raws hlive hvs hres hfitRes
              (fun hc n hv => hunchecked hc sw n hwx hv) with ⟨afterEnv, hstar, hW', hR'⟩ | hfailN
          · let afterFrame : Lir.Frame :=
              { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := afterEnv }
            refine .inl ⟨0, afterFrame, rfl, ?_, ?_, hW', hR', hdone⟩
            · simpa only [fn, label, pos] using hstar
            · exact ⟨fd, block, function, starts, off, chunk, next, final,
                lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                labeled', opened', Nat.le_trans fresh grows.fresh,
                ⟨pre ++ [.bind x (.fir (.prim op as))], by simpa using body⟩, rfl, rfl, rfl⟩
          · exact .inr (by rw [fn, label, pos]; exact hfailN)
        · -- Otherwise `instrRaw` coerces all args to tagged (`List.replicate as.length none`) and calls `primitive`
          have hnrNat : ((R.varWidth source.fn x).isSome && LowerRaw.isNatRaw64 op as) = false :=
            Bool.eq_false_iff.mpr hnatRaw
          have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op as))) =
              LowerRaw.withCoercedArgs source.fn R (List.replicate as.length none) as fun las =>
                if (R.varWidth source.fn x).isSome then do
                  let t ← freshReg
                  primitive source.fn R.base t op las
                  assign x (.bin .shr .w64 (.v t) (.imm 1))
                else primitive source.fn R.base x op las := by
            cases op with
            | word w o => exact absurd rfl (hnotWord w o)
            | natBeq | natBle | natBlt =>
              rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
              · simp [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64]
              · simp [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64]
              · have hnr : LowerRaw.hasRawVar R source.fn [a, b] = false := by
                  cases h : LowerRaw.hasRawVar R source.fn [a, b] with
                  | false => rfl
                  | true => exact absurd ⟨_, a, b, rfl, rfl, h⟩ hrawCmp
                have hxt : R.varWidth source.fn x = none := hcmpTagged _ rfl
                simp [LowerRaw.instrRaw, compareOf, hnr, hxt]
              · simp [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64]
            | _ => simp [LowerRaw.instrRaw, compareOf, hnrNat]
          rw [hstep] at lowered
          have hfits : WantsFit (List.replicate as.length none) vs :=
            WantsFit.of_tagged fun w hw => (List.mem_replicate.mp hw).2
          rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
          · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R (List.replicate as.length none) as hco labeled opened
            have hkm : Mono (if (R.varWidth source.fn x).isSome then do
                  let t ← freshReg; primitive source.fn R.base t op las
                  assign x (.bin .shr .w64 (.v t) (.imm 1))
                else primitive source.fn R.base x op las) := by
              split
              · exact Mono.bind' Mono.freshReg' fun t =>
                  Mono.bind' (primitive_mono source.fn R.base t op las) fun _ => by
                    unfold assign; exact Mono.emit' _
              · exact primitive_mono source.fn R.base x op las
            have hC1 : Ext chunk st₁ := (hkm hk hl1 ho1).1.ext nextExt
            rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
                targetLookup held hco hC1 labeled opened hsup words raws hlive hvs hfits with
              ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, hreads⟩ | hfailCo
            · have hrelTagged : ListRel (fun u w => valueWord addresses u = some w) vs ws' :=
                SlotsRelW.to_tagged (by intro w hw; simp [List.mem_replicate] at hw; exact hw.2) hslots
              have hsup1 : bound ≤ st₁.fresh := Nat.le_trans hsup hg1.fresh
              cases hwx : R.varWidth source.fn x with
              | none =>
                simp only [hwx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hk
                rcases primitive_sim_coerced (H := H) hT targetLookup held pow gcd hnotWord hnotArr hk nextExt
                    hl1 ho1 (Nat.le_refl _) (Nat.lt_of_lt_of_le real hsup1) hlas hrelTagged hreads hres with
                  ⟨charge, afterEnv, wRes, hstarP, hρx, hvwRes, _, hkeepP⟩ | hfailP
                · have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, target.env[y]? = some w0 →
                      afterEnv[y]? = some w0 := by
                    intro y hy hne w0 hw0
                    rw [hkeepP y (Nat.lt_of_lt_of_le hy hsup1) hne w0
                      (by rw [hkeepCo y (Nat.lt_of_lt_of_le hy hsup)]; exact hw0)]
                  obtain ⟨hW', hR'⟩ := update_envs_tagged words raws real hwx hvwRes hρx hkeepAll
                  refine .inl ⟨0 + charge,
                    { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := afterEnv },
                    rfl, ?_, ?_, hW', hR', hdone⟩
                  · rw [fn, label, pos]; exact hstarCo.trans hstarP
                  · exact ⟨fd, block, function, starts, off, chunk, next, final,
                      lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                      labeled', opened', Nat.le_trans fresh grows.fresh,
                      ⟨pre ++ [.bind x (.fir (.prim op as))], by simpa using body⟩, rfl, rfl, rfl⟩
                · exact .inr (by
                    rw [fn, label, pos]
                    obtain ⟨c, fS, r, hrF, hsF⟩ := hfailP
                    exact ⟨0 + c, fS, r, hstarCo.trans hrF, hsF⟩)
              | some sw =>
                simp only [hwx, Option.isSome_some, ↓reduceIte] at hk
                rw [hwx] at hfitRes
                obtain ⟨nRes, rfl, hltSw⟩ := hfitRes
                obtain ⟨t, stA, htA, hrestA⟩ := run_bind hk
                have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
                rw [hfrA] at htA
                simp only [Except.ok.injEq, Prod.mk.injEq] at htA
                obtain ⟨rfl, rfl⟩ := htA
                obtain ⟨_, stB, hprimB, hassB⟩ := run_bind hrestA
                simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hassB
                subst hassB
                have hlA : Labels { st₁ with fresh := st₁.fresh + 1 } := labels_acc [] _ hl1
                have hoA : Open { st₁ with fresh := st₁.fresh + 1 } := open_acc [] _ ho1
                obtain ⟨hgB, hlB, hoB⟩ := primitive_mono source.fn R.base st₁.fresh op las hprimB hlA hoA
                have hCB : Ext chunk stB := (grows_acc [_] stB.fresh (Nat.le_refl _)).ext nextExt
                rcases primitive_sim_coerced (H := H) hT targetLookup held pow gcd hnotWord hnotArr hprimB hCB
                    hlA hoA (Nat.le_refl _) (Nat.lt_succ_self _) hlas hrelTagged
                    (fun la hla y hy => Nat.lt_succ_of_lt (hreads la hla y hy)) hres with
                  ⟨charge, afterB, wRes, hstarP, hρt, hvwRes, _, hkeepP⟩ | hfailP
                · have hxSt : Lir.execList afterB mem context
                      [.assign x (.bin .shr .w64 (.v st₁.fresh) (.imm 1))] =
                      some (afterB.insert x (wRes >>> 1), mem) := by
                    simp [lir_eval, hρt]
                  have hstarS := straight_star (rest := callers) targetLookup held nextExt hoB
                    (by simp [Lir.Stmt.isCall]) hxSt
                  have hrawRes : RawValW sw (.lit (.nat nRes)) (wRes >>> 1) :=
                    RawValW.of_toNat (untag_tagged_toNat hvwRes)
                      (WantFit.lt_size_of_toNat hltSw (untag_tagged_toNat hvwRes))
                  have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, target.env[y]? = some w0 →
                      (afterB.insert x (wRes >>> 1))[y]? = some w0 := by
                    intro y hy hne w0 hw0
                    have hy1 : y < st₁.fresh := Nat.lt_of_lt_of_le hy hsup1
                    rw [Lir.env_insert_ne _ _ (Ne.symm hne),
                      hkeepP y (Nat.lt_succ_of_lt hy1) (by omega) w0
                        (by rw [hkeepCo y (Nat.lt_of_lt_of_le hy hsup)]; exact hw0)]
                  obtain ⟨hW', hR'⟩ := update_envs_raw words raws real hwx hrawRes (by simp) hkeepAll
                  refine .inl ⟨0 + charge + 0,
                    { fn := source.fn, label := off + stB.cur,
                      pos := ([Lir.Stmt.assign x (.bin .shr .w64 (.v st₁.fresh) (.imm 1))].reverse ++ stB.acc).length,
                      env := afterB.insert x (wRes >>> 1) },
                    rfl, ?_, ?_, hW', hR', hdone⟩
                  · rw [fn, label, pos]
                    exact (hstarCo.trans hstarP).trans hstarS
                  · exact ⟨fd, block, function, starts, off, chunk,
                      { stB with acc := [Lir.Stmt.assign x (.bin .shr .w64 (.v st₁.fresh) (.imm 1))].reverse ++ stB.acc },
                      final, lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                      labeled', opened', Nat.le_trans fresh grows.fresh,
                      ⟨pre ++ [.bind x (.fir (.prim op as))], by simpa using body⟩, rfl, rfl, rfl⟩
                · exact .inr (by
                    rw [fn, label, pos]
                    obtain ⟨c, fS, r, hrF, hsF⟩ := hfailP
                    exact ⟨0 + c, fS, r, hstarCo.trans hrF, hsF⟩)
            · exact .inr (by rw [fn, label, pos]; exact hfailCo)
          · cases hf
    · -- `continues = false`: coercion failed statically with `.fail .natOverflow`
      right
      rw [fn, label, pos]
      cases op with
      | word w o => exact absurd rfl (hnotWord w o)
      | natBeq | natBle | natBlt =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · simp only [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at lowered
          exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
            words raws hlive hvs (by cases hvs; exact .nil _)
        · simp only [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at lowered
          exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
            words raws hlive hvs (WantsFit.of_tagged fun w hw => (List.mem_replicate.mp hw).2)
        · by_cases hraw : LowerRaw.hasRawVar R source.fn [a, b] = true
          · simp only [LowerRaw.instrRaw, compareOf, hraw, ↓reduceIte] at lowered
            rcases withCoercedArgs_run lowered with ⟨_, _, _, ht, _⟩ | ⟨st₁, hco, _, hclose⟩
            · cases ht
            · obtain ⟨va, vb, rfl⟩ := evalArgs_two hvs
              simp only [Own.primResult] at hres
              cases hn : Own.natArgs [va, vb] with
              | none => simp [hn] at hres
              | some ns =>
                obtain ⟨p, q, rfl, rfl, rfl⟩ := natArgs_two hn
                simp only [LowerRaw.coerceArgs, List.headD_cons, List.tail_cons,
                  LowerRaw.coerceAt] at hco
                obtain ⟨oa, stA, h1, hco1⟩ := run_bind hco
                obtain ⟨hgA, hlA, hoA⟩ := mono_toRaw source.fn R a h1 labeled opened
                cases oa with
                | none =>
                  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                    Prod.mk.injEq] at hco1
                  obtain ⟨-, rfl⟩ := hco1
                  have hstA : stA = state := toRaw_none h1
                  subst hstA; subst hclose
                  exact fails_closed targetLookup
                    (closedAt_of held (Grows.refl _) extension rfl) _ _ _ _
                | some la =>
                  obtain ⟨oas, stB, h2, hpure1⟩ := run_bind hco1
                  cases oas with
                  | some restLas =>
                    simp [StateT.run, pure, StateT.pure, Except.pure] at hpure1
                  | none =>
                    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                      Prod.mk.injEq] at hpure1
                    obtain ⟨-, rfl⟩ := hpure1
                    obtain ⟨ob, stB', h2', hco2⟩ := run_bind h2
                    obtain ⟨hgB, hlB, hoB⟩ := mono_toRaw source.fn R b h2' hlA hoA
                    cases ob with
                    | some lb =>
                      obtain ⟨onil, _, hnil, hpure2⟩ := run_bind hco2
                      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                        Prod.mk.injEq] at hnil
                      obtain ⟨rfl, _⟩ := hnil
                      simp [StateT.run, pure, StateT.pure, Except.pure] at hpure2
                    | none =>
                      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
                        Prod.mk.injEq] at hco2
                      obtain ⟨-, rfl⟩ := hco2
                      have hstB : stA = stB' := (toRaw_none h2').symm
                      subst hstB; subst hclose
                      have hCA : Ext chunk stA := (grows_close hoA _).ext extension
                      have hva : Own.evalArg source.env a = some (.lit (.nat p)) := by
                        simp only [Own.evalArgs] at hvs
                        cases h' : Own.evalArg source.env a with
                        | none => simp [h'] at hvs
                        | some u =>
                          cases h'' : Own.evalArg source.env b with
                          | none => simp [h', h''] at hvs
                          | some u' => simp [h', h''] at hvs; rw [hvs.1]
                      obtain ⟨ρlA, _, hstarA, _, _, _, _⟩ :=
                        toRaw_star (mem := mem) (ctx := context) (rest := callers)
                          targetLookup held h1 hCA opened hsup words raws
                          (hlive a (by simp)) hva
                      obtain ⟨c, fS, r, hrunF, hstF⟩ :=
                        fails_closed targetLookup
                          (closedAt_of held (Grows.refl _) extension rfl)
                          mem context ρlA callers
                      exact ⟨0 + c, fS, r, hstarA.trans hrunF, hstF⟩
          · simp only [Bool.not_eq_true] at hraw
            simp only [LowerRaw.instrRaw, compareOf, hraw, Bool.false_eq_true, ↓reduceIte] at lowered
            obtain ⟨va, vb, rfl⟩ := evalArgs_two hvs
            exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
              words raws hlive hvs (.cons trivial (.cons trivial (.nil [])))
        · simp only [LowerRaw.instrRaw, compareOf, LowerRaw.isNatRaw64, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at lowered
          exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
            words raws hlive hvs (WantsFit.of_tagged fun w hw => (List.mem_replicate.mp hw).2)
      | arr o => exact absurd rfl (hnotArr o)
      | _ =>
        simp only [LowerRaw.instrRaw, compareOf] at lowered
        split at lowered
        · have hnat : ∃ ns, Own.natArgs vs = some ns := by
            simp only [Own.primResult] at hres
            cases hn : Own.natArgs vs with
            | none => simp [hn] at hres
            | some ns => exact ⟨ns, rfl⟩
          obtain ⟨ns, hnat⟩ := hnat
          exact withCoercedRaw_fails targetLookup held lowered extension labeled opened hsup
            words raws hlive hvs hnat
        · exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
            words raws hlive hvs (WantsFit.of_tagged fun w hw => (List.mem_replicate.mp hw).2)

/-- **`CursorRaw.step_call`**: simulates `.bind x (.fir (.call g as))` under `LowerRaw`, coercing
arguments into `R.paramWidths g 0`, exposing the concrete `.call [dst] g las` statement, and
providing the post-call return-delivery continuation for ALL 4 `(R.varWidth f x, R.retWidth g)`
cases! -/
theorem CursorRaw.step_call {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x g : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g as)) :: tail)
    (real : x < bound)
    {vs : List Own.RVal}
    (hvs : Own.evalArgs source.env as = some vs)
    (hfitArgs : WantsFit (R.paramWidths g 0) vs)
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    (∃ (lbl pos dst : Nat) (las : List Lir.Arg) (ws' : List Word) (ρl₁ : Lir.Env)
        (function : Lir.Func) (blk : Lir.Block) (hpos : pos < blk.body.size),
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem context target.fn lbl pos ρl₁ callers) ∧
      lp.funcs[target.fn]? = some function ∧
      function.blocks[lbl]? = some blk ∧
      blk.body[pos] = .call [dst] g las ∧
      Lir.evalArgs ρl₁ las = some ws' ∧
      SlotsRelW addresses (R.paramWidths g 0) vs ws' ∧
      (∀ y < bound, ρl₁[y]? = target.env[y]?) ∧
      (∀ {addresses' : AddressMap} {mem' : X86.Memory} {callers' : List Lir.Frame}
          {res : Own.RVal} {retW : Word},
        SlotValW addresses' (R.retWidth g) res retW →
        WantFit (R.varWidth source.fn x) res →
        FusedWords addresses' (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound source.env ρl₁ →
        RawWordsW (R.varWidth source.fn) source.env ρl₁ →
        (∃ after, after.dsts = [] ∧
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retW) callers') 0
            (Lir.atState mem' context after.fn after.label after.pos after.env callers') ∧
          CursorRaw R P lp { source with rest := tail, env := source.env.insert x res } after ∧
          FusedWords addresses' (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
            (source.env.insert x res) after.env ∧
          RawWordsW (R.varWidth source.fn) (source.env.insert x res) after.env) ∨
        Sem.Fails (Lir.semStep lp)
          (Lir.atState mem' context target.fn lbl (pos + 1) (ρl₁.insert dst retW) callers'))) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
  · obtain ⟨grows, labeled', opened'⟩ := mono_instrRaw lowered labeled opened
    have nextExt : Ext chunk next := (restRaw_grows rest labeled' opened').ext extension
    rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
    · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R (R.paramWidths g 0) as hco labeled opened
      have hsup1 : bound ≤ st₁.fresh := Nat.le_trans hsup hg1.fresh
      have hkm : Mono (match R.varWidth source.fn x, R.retWidth g with
          | some _, some _ | none, none => emit (.call [x] g las)
          | some _, none => do
              let t ← freshReg; emit (.call [t] g las)
              assign x (.bin .shr .w64 (.v t) (.imm 1))
          | none, some w => do
              let t ← freshReg; emit (.call [t] g las)
              LowerRaw.deliverRaw x none w (.v t)) := by
        split
        · exact Mono.emit' _
        · exact Mono.emit' _
        · exact Mono.bind' Mono.freshReg' fun t =>
            Mono.bind' (Mono.emit' _) fun _ => by unfold assign; exact Mono.emit' _
        · exact Mono.bind' Mono.freshReg' fun t =>
            Mono.bind' (Mono.emit' _) fun _ => mono_deliverRaw x none _ (.v t)
      have hC1 : Ext chunk st₁ := (hkm hk hl1 ho1).1.ext nextExt
      rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
          targetLookup held hco hC1 labeled opened hsup words raws hlive hvs hfitArgs with
        ⟨ρl₁, ws', hstarCo, hkeepCo, hlas, hslots, _⟩ | hfailCo
      · -- Split on the 4 `(R.varWidth source.fn x, R.retWidth g)` cases!
        cases hwx : R.varWidth source.fn x with
        | none =>
          cases hrg : R.retWidth g with
          | none =>
            -- Case (none, none): direct `.call [x] g las`
            simp only [hwx, hrg, emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
            subst hk
            obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
              holds_open held [Lir.Stmt.call [x] g las] st₁.fresh nextExt ho1
            have hpos : st₁.acc.length < output.body.size := by
              rw [← Array.length_toList, hstmts]; simp
            have hstmt : output.body[st₁.acc.length] = .call [x] g las := by
              rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
            refine .inl ⟨off + st₁.cur, st₁.acc.length, x, las, ws', ρl₁, function, output, hpos,
              by rw [fn, label, pos]; exact hstarCo, by rw [fn]; exact targetLookup, hblk, hstmt,
              hlas, hslots, fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsup), ?_⟩
            intro addresses' mem' callers' res retW hslot _ hW1 hR1
            have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, ρl₁[y]? = some w0 →
                (ρl₁.insert x retW)[y]? = some w0 := by
              intro y _ hne w0 hw0; rw [Lir.env_insert_ne _ _ (Ne.symm hne)]; exact hw0
            obtain ⟨hW', hR'⟩ := update_envs_tagged hW1 hR1 real hwx hslot (by simp) hkeepAll
            let afterFrame : Lir.Frame :=
              { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
                env := ρl₁.insert x retW }
            refine .inl ⟨afterFrame, rfl, by rw [fn]; exact .refl _, ?_, hW', hR'⟩
            exact ⟨fd, block, function, starts, off, chunk,
              { st₁ with acc := Lir.Stmt.call [x] g las :: st₁.acc }, final,
              lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh,
              ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using body⟩, rfl, rfl,
              by simp [afterFrame]⟩
          | some wg =>
            -- Case (none, some wg): `t ← freshReg; emit (.call [t] g las); deliverRaw x none wg (.v t)`
            simp only [hwx, hrg] at hk
            obtain ⟨t, stA, htA, hrestA⟩ := run_bind hk
            have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
            rw [hfrA] at htA; simp only [Except.ok.injEq, Prod.mk.injEq] at htA
            obtain ⟨rfl, rfl⟩ := htA
            obtain ⟨_, stB, hemB, hdeliv⟩ := run_bind hrestA
            rw [emit_run] at hemB; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hemB
            subst hemB
            let stB : St := { st₁ with
              acc := Lir.Stmt.call [st₁.fresh] g las :: st₁.acc,
              fresh := st₁.fresh + 1 }
            have hlB : Labels stB := labels_acc [_] _ hl1
            have hoB : Open stB := open_acc [_] _ ho1
            obtain ⟨hgD, _, _⟩ := mono_deliverRaw x none wg (.v st₁.fresh) hdeliv hlB hoB
            have hCB : Ext chunk stB := hgD.ext nextExt
            obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
              holds_open held [Lir.Stmt.call [st₁.fresh] g las] (st₁.fresh + 1) hCB ho1
            have hpos : st₁.acc.length < output.body.size := by
              rw [← Array.length_toList, hstmts]; simp
            have hstmt : output.body[st₁.acc.length] = .call [st₁.fresh] g las := by
              rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
            refine .inl ⟨off + st₁.cur, st₁.acc.length, st₁.fresh, las, ws', ρl₁, function, output,
              hpos, by rw [fn, label, pos]; exact hstarCo, by rw [fn]; exact targetLookup, hblk,
              hstmt, hlas, hslots, fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsup), ?_⟩
            intro addresses' mem' callers' res retW hslot _ hW1 hR1
            obtain ⟨nRes, rfl, hltWg, hretEq⟩ := hslot.lit
            rcases deliverRaw_run (addresses := addresses') (ρl := ρl₁.insert st₁.fresh retW)
                (mem := mem') (ctx := context) (rest := callers') (u := retW)
                targetLookup held hdeliv nextExt hlB hoB
                (by simp [Lir.Arg.eval])
                (by rw [hretEq]; exact toNat_ofNat_lt (Nat.lt_of_lt_of_le hltWg (by cases wg <;> decide)))
                hltWg (fun _ h => by cases h) with
              ⟨ρl', wOut, hstarD, hρx, hslotOut, hkeepD⟩ | ⟨_, _, _, hfailD⟩
            · have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, ρl₁[y]? = some w0 → ρl'[y]? = some w0 := by
                intro y hy hne w0 hw0
                have hy1 : y < st₁.fresh := Nat.lt_of_lt_of_le hy hsup1
                rw [hkeepD y hne, Lir.env_insert_ne _ _ (by omega)]
                exact hw0
              obtain ⟨hW', hR'⟩ := update_envs_tagged hW1 hR1 real hwx hslotOut hρx hkeepAll
              let afterFrame : Lir.Frame :=
                { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }
              refine .inl ⟨afterFrame, rfl, by rw [fn]; simpa [stB] using hstarD, ?_, hW', hR'⟩
              exact ⟨fd, block, function, starts, off, chunk, next, final,
                lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
                labeled', opened', Nat.le_trans fresh grows.fresh,
                ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using body⟩, rfl, rfl, rfl⟩
            · exact .inr (by rw [fn]; simpa [stB] using hfailD)
        | some wx =>
          cases hrg : R.retWidth g with
          | some wg =>
            -- Case (some wx, some wg): direct `.call [x] g las`
            simp only [hwx, hrg, emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
            subst hk
            obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
              holds_open held [Lir.Stmt.call [x] g las] st₁.fresh nextExt ho1
            have hpos : st₁.acc.length < output.body.size := by
              rw [← Array.length_toList, hstmts]; simp
            have hstmt : output.body[st₁.acc.length] = .call [x] g las := by
              rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
            refine .inl ⟨off + st₁.cur, st₁.acc.length, x, las, ws', ρl₁, function, output, hpos,
              by rw [fn, label, pos]; exact hstarCo, by rw [fn]; exact targetLookup, hblk, hstmt,
              hlas, hslots, fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsup), ?_⟩
            intro addresses' mem' callers' res retW hslot hfitR hW1 hR1
            obtain ⟨nRes, rfl, hltWx⟩ := hfitR
            have hrawRes : RawValW wx (.lit (.nat nRes)) retW :=
              RawValW.of_toNat (RawValW.toNat hslot)
                (WantFit.lt_size_of_toNat hltWx (RawValW.toNat hslot))
            have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, ρl₁[y]? = some w0 →
                (ρl₁.insert x retW)[y]? = some w0 := by
              intro y _ hne w0 hw0; rw [Lir.env_insert_ne _ _ (Ne.symm hne)]; exact hw0
            obtain ⟨hW', hR'⟩ := update_envs_raw hW1 hR1 real hwx hrawRes (by simp) hkeepAll
            let afterFrame : Lir.Frame :=
              { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
                env := ρl₁.insert x retW }
            refine .inl ⟨afterFrame, rfl, by rw [fn]; exact .refl _, ?_, hW', hR'⟩
            exact ⟨fd, block, function, starts, off, chunk,
              { st₁ with acc := Lir.Stmt.call [x] g las :: st₁.acc }, final,
              lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh,
              ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using body⟩, rfl, rfl,
              by simp [afterFrame]⟩
          | none =>
            -- Case (some wx, none): `t ← freshReg; emit (.call [t] g las); assign x (shr t 1)`
            simp only [hwx, hrg] at hk
            obtain ⟨t, stA, htA, hrestA⟩ := run_bind hk
            have hfrA : freshReg.run st₁ = .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
            rw [hfrA] at htA; simp only [Except.ok.injEq, Prod.mk.injEq] at htA
            obtain ⟨rfl, rfl⟩ := htA
            obtain ⟨_, stB, hemB, hass⟩ := run_bind hrestA
            rw [emit_run] at hemB; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hemB
            subst hemB
            simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hass
            subst hass
            let stB : St :=
              { st₁ with
                acc := Lir.Stmt.call [st₁.fresh] g las :: st₁.acc,
                fresh := st₁.fresh + 1 }
            have hoB : Open stB := open_acc [_] _ ho1
            have hCB : Ext chunk stB := (grows_acc [_] stB.fresh (Nat.le_refl _)).ext nextExt
            obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
              holds_open held [Lir.Stmt.call [st₁.fresh] g las] (st₁.fresh + 1) hCB ho1
            have hpos : st₁.acc.length < output.body.size := by
              rw [← Array.length_toList, hstmts]; simp
            have hstmt : output.body[st₁.acc.length] = .call [st₁.fresh] g las := by
              rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
            refine .inl ⟨off + st₁.cur, st₁.acc.length, st₁.fresh, las, ws', ρl₁, function, output,
              hpos, by rw [fn, label, pos]; exact hstarCo, by rw [fn]; exact targetLookup, hblk,
              hstmt, hlas, hslots, fun y hy => hkeepCo y (Nat.lt_of_lt_of_le hy hsup), ?_⟩
            intro addresses' mem' callers' res retW hslot hfitR hW1 hR1
            obtain ⟨nRes, rfl, hltWx⟩ := hfitR
            have hxSt : Lir.execList (ρl₁.insert st₁.fresh retW) mem' context
                [.assign x (.bin .shr .w64 (.v st₁.fresh) (.imm 1))] =
                some ((ρl₁.insert st₁.fresh retW).insert x (retW >>> 1), mem') := by
              simp [lir_eval]
            have hstarS := straight_star (rest := callers') targetLookup held nextExt hoB
              (by simp [Lir.Stmt.isCall]) hxSt
            have hrawRes : RawValW wx (.lit (.nat nRes)) (retW >>> 1) :=
              RawValW.of_toNat (untag_tagged_toNat hslot)
                (WantFit.lt_size_of_toNat hltWx (untag_tagged_toNat hslot))
            have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, ρl₁[y]? = some w0 →
                ((ρl₁.insert st₁.fresh retW).insert x (retW >>> 1))[y]? = some w0 := by
              intro y hy hne w0 hw0
              have hy1 : y < st₁.fresh := Nat.lt_of_lt_of_le hy hsup1
              rw [Lir.env_insert_ne _ _ (Ne.symm hne), Lir.env_insert_ne _ _ (by omega)]
              exact hw0
            obtain ⟨hW', hR'⟩ := update_envs_raw hW1 hR1 real hwx hrawRes (by simp) hkeepAll
            let afterFrame : Lir.Frame :=
              { fn := source.fn, label := off + st₁.cur,
                pos := ([Lir.Stmt.assign x (.bin .shr .w64 (.v st₁.fresh) (.imm 1))].reverse ++
                  (Lir.Stmt.call [st₁.fresh] g las :: st₁.acc)).length,
                env := (ρl₁.insert st₁.fresh retW).insert x (retW >>> 1) }
            refine .inl ⟨afterFrame, rfl, by rw [fn]; simpa [stB, afterFrame] using hstarS, ?_, hW', hR'⟩
            exact ⟨fd, block, function, starts, off, chunk,
              { stB with acc := [Lir.Stmt.assign x (.bin .shr .w64 (.v st₁.fresh) (.imm 1))].reverse ++ stB.acc },
              final, lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh,
              ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using body⟩, rfl, rfl, rfl⟩
      · exact .inr (by rw [fn, label, pos]; exact hfailCo)
    · cases hf
  · exact .inr (by
      rw [fn, label, pos]
      exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
        words raws hlive hvs hfitArgs)

/-- **`CursorRaw.step_alloc`**: simulates fieldless constructor allocation
`.bind x (.alloc c as kind)` (`c.fieldless = true`) under `LowerRaw`. -/
theorem CursorRaw.step_alloc {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x : Nat} {c : Fir.CtorInfo} {as : List Fir.Arg} {kind : Own.Kind} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.alloc c as kind) :: tail)
    (hfl : c.fieldless = true) (hxTagged : R.varWidth source.fn x = none)
    (real : x < bound)
    {H H' : Own.Heap} {v : Own.RVal}
    (effect : Own.evalRhs .rc (ownTables R.base) source.env H (.alloc c as kind) = .ok (v, H'))
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    H' = H ∧ v = .ctor0 c ∧
    ((∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      CursorRaw R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
        (source.env.insert x v) after.env ∧
      RawWordsW (R.varWidth source.fn) (source.env.insert x v) after.env) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers)) := by
  have oldEff : Own.evalRhs .immortal (ownTables R.base) source.env H (.alloc c as kind) = .ok (v, H') := by
    simpa only [Own.evalRhs, hfl, ↓reduceIte] using effect
  obtain ⟨vs, hvs, _, hcases⟩ := evalRhs_alloc oldEff
  obtain ⟨_, rfl, rfl⟩ : c.fieldless = true ∧ v = .ctor0 c ∧ H' = H := by
    rcases hcases with h1 | ⟨hnotfl, _⟩
    · exact h1
    · simp [hfl] at hnotfl
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  have hfits : WantsFit (List.replicate as.length none) vs :=
    WantsFit.of_tagged fun w hw => (List.mem_replicate.mp hw).2
  obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
  · obtain ⟨grows, labeled', opened'⟩ := mono_instrRaw lowered labeled opened
    have nextExt : Ext chunk next := (restRaw_grows rest labeled' opened').ext extension
    rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
    · obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs source.fn R (List.replicate as.length none) as hco labeled opened
      have hC1 : Ext chunk st₁ := (alloc_mono source.fn R.base x c las hk hl1 ho1).1.ext nextExt
      rcases coerceArgs_run (mem := mem) (ctx := context) (rest := callers)
          targetLookup held hco hC1 labeled opened hsup words raws hlive hvs hfits with
        ⟨ρl₁, ws', hstarCo, hkeepCo, _, _, _⟩ | hfailCo
      · obtain ⟨_, _, _, _, htag, hflCases⟩ := alloc_run hk
        let nextSt : St :=
          { st₁ with
            acc := [.assign x (.arg (.imm (ctor0Word c.tag)))].reverse ++ st₁.acc,
            fresh := st₁.fresh }
        obtain ⟨_, rfl⟩ : c.fieldless = true ∧ next = nextSt := by
          rcases hflCases with h1 | ⟨hnotfl, _⟩
          · exact h1
          · simp [hfl] at hnotfl
        have harity : c.arity = 0 := by simpa [Fir.CtorInfo.fieldless] using hfl
        have hvw : valueWord addresses (.ctor0 c) = some (ctor0Word c.tag) := by
          simp [valueWord, harity, htag]
        have hxSt : Lir.execList ρl₁ mem context [.assign x (.arg (.imm (ctor0Word c.tag)))] =
            some (ρl₁.insert x (ctor0Word c.tag), mem) := by
          simp [lir_eval]
        have hstarA := straight_star (rest := callers) targetLookup held nextExt ho1
          (by simp [Lir.Stmt.isCall]) hxSt
        have hkeepAll : ∀ y < bound, y ≠ x → ∀ w0, target.env[y]? = some w0 →
            (ρl₁.insert x (ctor0Word c.tag))[y]? = some w0 := by
          intro y hy hne w0 hw0
          rw [Lir.env_insert_ne _ _ (Ne.symm hne), hkeepCo y (Nat.lt_of_lt_of_le hy hsup)]
          exact hw0
        obtain ⟨hW', hR'⟩ := update_envs_tagged words raws real hxTagged hvw (by simp) hkeepAll
        let afterFrame : Lir.Frame :=
          { fn := source.fn, label := off + st₁.cur,
            pos := ([Lir.Stmt.assign x (.arg (.imm (ctor0Word c.tag)))].reverse ++ st₁.acc).length,
            env := ρl₁.insert x (ctor0Word c.tag) }
        refine .inl ⟨afterFrame, rfl, ?_, ?_, hW', hR'⟩
        · rw [fn, label, pos]; exact hstarCo.trans hstarA
        · exact ⟨fd, block, function, starts, off, chunk,
            { st₁ with acc := [Lir.Stmt.assign x (.arg (.imm (ctor0Word c.tag)))].reverse ++ st₁.acc },
            final, lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
            labeled', opened', Nat.le_trans fresh grows.fresh,
            ⟨pre ++ [.bind x (.alloc c as kind)], by simpa using body⟩, rfl, rfl, rfl⟩
      · exact .inr (by rw [fn, label, pos]; exact hfailCo)
    · cases hf
  · exact .inr (by
      rw [fn, label, pos]
      exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
        words raws hlive hvs hfits)

/-- **`CursorRaw.step_proj`**: simulates `.bind x (.proj y c i)` under `LowerRaw` (both the
`Nat.succ` predecessor arithmetic on tagged or raw `y`, and cell-field memory load, with optional
`shr 1` untagging or `deliverRaw` retagging). -/
theorem CursorRaw.step_proj {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ supOf fd)
    {x y : Nat} {c : Key.CtorKey} {i : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y c i) :: tail)
    (real : x < bound)
    {v : Own.RVal} {mem : X86.Memory} {context : Word} {callers : List Lir.Frame}
    (hfitRes : WantFit (R.varWidth source.fn x) v)
    (hproj :
      (R.base.known.natSucc = some c ∧ i = 0 ∧
        ∃ n, source.env.get? y = some (.lit (.nat (n + 1))) ∧ v = .lit (.nat n)) ∨
      (R.base.known.natSucc ≠ some c ∧
        ∃ addr fieldW, target.env[y]? = some addr ∧
          Lir.loadWord mem .w64 .zero (addr + UInt64.ofNat (8 + 8 * i)) = some fieldW ∧
          valueWord addresses v = some fieldW)) :
    (∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      CursorRaw R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
        (source.env.insert x v) after.env ∧
      RawWordsW (R.varWidth source.fn) (source.env.insert x v) after.env) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hyNotFused : ¬ Fused R.base fd y :=
    instr_live (T := R.base) blockLookup body y (by simp [Cfg.Check.rhsVars])
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨continues, next, lowered, hcont⟩ := restRaw_cons lowering unfused
  obtain ⟨rfl, rest⟩ : continues = true ∧
      (restActRaw source.fn R (useCounts fd) source.blk block tail).run next = .ok ((), final) := by
    rcases hcont with h1 | ⟨rfl, rfl⟩
    · exact h1
    · exfalso
      obtain ⟨_, _, _, _, _⟩ := instrRaw_false lowered labeled opened
      exact absurd lowered (by
        intro hlow
        dsimp only [LowerRaw.instrRaw] at hlow
        split at hlow
        · split at hlow
          · cases hwx0 : R.varWidth source.fn x with
            | some _ =>
              simp only [hwx0] at hlow
              obtain ⟨_, _, _, h2⟩ := run_bind hlow
              simp [StateT.run, pure, StateT.pure, Except.pure] at h2
            | none =>
              simp only [hwx0] at hlow
              obtain ⟨_, _, _, h1⟩ := run_bind hlow
              obtain ⟨_, _, _, h2⟩ := run_bind h1
              obtain ⟨_, _, _, h3⟩ := run_bind h2
              simp [StateT.run, pure, StateT.pure, Except.pure] at h3
          · obtain ⟨_, _, hthrow, _⟩ := run_bind hlow
            exact absurd (by rw [hthrow]; rfl) (throw_not_ok _ _)
        · split at hlow
          · obtain ⟨_, _, _, h1⟩ := run_bind hlow
            obtain ⟨_, _, _, h2⟩ := run_bind h1
            obtain ⟨_, _, _, h3⟩ := run_bind h2
            simp [StateT.run, pure, StateT.pure, Except.pure] at h3
          · obtain ⟨_, _, _, h2⟩ := run_bind hlow
            simp [StateT.run, pure, StateT.pure, Except.pure] at h2)
  obtain ⟨grows, labeled', opened'⟩ := mono_instrRaw lowered labeled opened
  have nextExt : Ext chunk next := (restRaw_grows rest labeled' opened').ext extension
  -- Unpack `LowerRaw.instrRaw` on `.proj`
  dsimp only [LowerRaw.instrRaw] at lowered
  by_cases hrawSucc : (R.base.known.natSucc == some c && (R.varWidth source.fn y).isSome) = true
  · -- Raw `Nat.succ` projection: `y` is a raw word (`wy`), `i = 0`, `v = .lit (.nat n)`!
    rw [ite_eq_left hrawSucc] at lowered
    rw [Bool.and_eq_true, beq_iff_eq] at hrawSucc
    obtain ⟨hns, hwySome⟩ := hrawSucc
    obtain ⟨wy, hwy⟩ := Option.isSome_iff_exists.1 hwySome
    rcases hproj with ⟨_, rfl, n, hy, rfl⟩ | ⟨hnsNe, _⟩
    · simp only [beq_self_eq_true, ↓reduceIte] at lowered
      obtain ⟨uy, hρy, hrawY⟩ := raws.word hy hwy
      obtain ⟨ny, hnyEq, hltWy, huyEq⟩ := hrawY.lit
      cases hnyEq
      have hlt64 : n + 1 < 2 ^ 64 := Nat.lt_of_lt_of_le hltWy (by cases wy <;> decide)
      cases hwx : R.varWidth source.fn x with
      | some sw =>
        simp only [hwx] at lowered
        rw [hwx] at hfitRes
        obtain ⟨nRes, hEqRes, hltSw⟩ := hfitRes
        cases hEqRes
        obtain ⟨_, stFin, hass, hpure⟩ := run_bind lowered
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
        obtain ⟨-, rfl⟩ := hpure
        simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hass
        subst hass
        let s : Lir.Stmt := .assign x (.bin .sub .w64 (.v y) (.imm 1))
        have hexec : Lir.execList target.env mem context [s] =
            some (target.env.insert x (UInt64.ofNat n), mem) := by
          simp [s, lir_eval, hρy, huyEq]
        have hstar := straight_star (rest := callers) targetLookup held nextExt opened
          (by simp [s, Lir.Stmt.isCall]) hexec
        have hrawRes : RawValW sw (.lit (.nat n)) (UInt64.ofNat n) :=
          RawValW.of_toNat (toNat_ofNat_lt (Nat.lt_of_succ_lt hlt64))
            (WantFit.lt_size hltSw (Nat.lt_of_succ_lt hlt64))
        have hkeepAll : ∀ z < bound, z ≠ x → ∀ w0, target.env[z]? = some w0 →
            (target.env.insert x (UInt64.ofNat n))[z]? = some w0 := by
          intro z _ hne w0 hw0; rw [Lir.env_insert_ne _ _ (Ne.symm hne)]; exact hw0
        obtain ⟨hW', hR'⟩ := update_envs_raw words raws real hwx hrawRes (by simp) hkeepAll
        let afterFrame : Lir.Frame :=
          { fn := source.fn, label := off + state.cur,
            pos := ([s].reverse ++ state.acc).length, env := target.env.insert x (UInt64.ofNat n) }
        refine .inl ⟨afterFrame, rfl, by rw [fn, label, pos]; exact hstar, ?_, hW', hR'⟩
        exact ⟨fd, block, function, starts, off, chunk,
          { state with acc := [s].reverse ++ state.acc, fresh := state.fresh }, final,
          lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
          labeled', opened', Nat.le_trans fresh grows.fresh,
          ⟨pre ++ [.bind x (.proj y c 0)], by simpa using body⟩, rfl, rfl, rfl⟩
      | none =>
        simp only [hwx, hwy, Option.getD_some] at lowered
        obtain ⟨t, stA, htA, hrestA⟩ := run_bind lowered
        have hfrA : freshReg.run state = .ok (state.fresh, { state with fresh := state.fresh + 1 }) := rfl
        rw [hfrA] at htA; simp only [Except.ok.injEq, Prod.mk.injEq] at htA
        obtain ⟨rfl, rfl⟩ := htA
        obtain ⟨_, stB, hassB, hrestB⟩ := run_bind hrestA
        simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hassB
        subst hassB
        obtain ⟨_, stC, hdeliv, hpure⟩ := run_bind hrestB
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
        obtain ⟨-, rfl⟩ := hpure
        let s : Lir.Stmt := .assign state.fresh (.bin .sub .w64 (.v y) (.imm 1))
        let stB : St := { state with acc := [s].reverse ++ state.acc, fresh := state.fresh + 1 }
        have hlB : Labels stB := labels_acc [s] _ labeled
        have hoB : Open stB := open_acc [s] _ opened
        obtain ⟨hgD, _, _⟩ := mono_deliverRaw x none wy (.v state.fresh) hdeliv hlB hoB
        have hCB : Ext chunk stB := hgD.ext nextExt
        have hexec1 : Lir.execList target.env mem context [s] =
            some (target.env.insert state.fresh (UInt64.ofNat n), mem) := by
          simp [s, lir_eval, hρy, huyEq]
        have hstar1 := straight_star (rest := callers) targetLookup held hCB opened
          (by simp [s, Lir.Stmt.isCall]) hexec1
        have hltN : n < wy.size := Nat.lt_trans (Nat.lt_succ_self n) hltWy
        rcases deliverRaw_run (addresses := addresses)
            (ρl := target.env.insert state.fresh (UInt64.ofNat n))
            (mem := mem) (ctx := context) (rest := callers) (u := UInt64.ofNat n)
            targetLookup held hdeliv nextExt hlB hoB
            (by simp [Lir.Arg.eval])
            (toNat_ofNat_lt (Nat.lt_of_lt_of_le hltN (by cases wy <;> decide)))
            hltN (fun _ h => by cases h) with
          ⟨ρl', wOut, hstarD, hρx, hslotOut, hkeepD⟩ | ⟨_, _, _, hfailD⟩
        · have hkeepAll : ∀ z < bound, z ≠ x → ∀ w0, target.env[z]? = some w0 → ρl'[z]? = some w0 := by
            intro z hz hne w0 hw0
            rw [hkeepD z hne, Lir.env_insert_ne _ _ (by omega)]
            exact hw0
          obtain ⟨hW', hR'⟩ := update_envs_tagged words raws real hwx hslotOut hρx hkeepAll
          let afterFrame : Lir.Frame :=
            { fn := source.fn, label := off + stC.cur, pos := stC.acc.length, env := ρl' }
          refine .inl ⟨afterFrame, rfl, ?_, ?_, hW', hR'⟩
          · rw [fn, label, pos]
            exact hstar1.trans (by simpa [stB] using hstarD)
          · exact ⟨fd, block, function, starts, off, chunk, stC, final,
              lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
              labeled', opened', Nat.le_trans fresh grows.fresh,
              ⟨pre ++ [.bind x (.proj y c 0)], by simpa using body⟩, rfl, rfl, rfl⟩
        · obtain ⟨cF, fS, rF, hrunF, hstF⟩ := hfailD
          refine .inr ?_
          rw [fn, label, pos]
          exact ⟨0 + cF, fS, rF, hstar1.trans (by simpa [stB] using hrunF), hstF⟩
    · exact absurd hns hnsNe
  · -- Tagged `y` (or non-`natSucc` projection): existing path!
    rw [ite_eq_right hrawSucc] at lowered
    -- Helper: evaluate the `Lower.proj` statement to `fieldW` with `valueWord addresses v = some fieldW`!
    have evalProjStmt : ∀ {dst : Nat} {stA stB : St},
        (Lower.proj source.fn R.base dst y c i).run stA = .ok ((), stB) →
        ∃ s fieldW,
          stB = { stA with acc := [s].reverse ++ stA.acc, fresh := stA.fresh } ∧
          s.isCall = false ∧
          Lir.execList target.env mem context [s] = some (target.env.insert dst fieldW, mem) ∧
          valueWord addresses v = some fieldW := by
      intro dst stA stB hpRun
      rcases proj_run hpRun with ⟨hs, rfl, rfl⟩ | ⟨hs, _, _, _, _, rfl⟩
      · rcases hproj with ⟨_, _, n, hy, rfl⟩ | ⟨hns, _⟩
        · have hyTagged : R.varWidth source.fn y = none := by
            cases hwy : R.varWidth source.fn y with
            | none => rfl
            | some _ => exact absurd (by simp [hs, hwy]) hrawSucc
          have hnotOm : ¬ OmitW (R.varWidth source.fn) (Fused R.base fd) y := by
            rintro (hf | hr)
            · exact hyNotFused hf
            · simp [hyTagged] at hr
          obtain ⟨wy, hvy, hρy⟩ := words.word hy hnotOm
          simp only [valueWord, Rt.natWord] at hvy
          split at hvy
          · rename_i hlt
            unfold Rt.natLimit at hlt
            simp only [Option.some.injEq] at hvy
            subst hvy
            refine ⟨.assign dst (.bin .sub .w64 (.v y) (.imm 2)), UInt64.ofNat (2 * (n + 1) + 1) - 2,
              rfl, rfl, by simp [lir_eval, hρy], ?_⟩
            have hsub : UInt64.ofNat (2 * (n + 1) + 1) - 2 = UInt64.ofNat (2 * n + 1) := by
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
                show UInt64.toNat 2 = 2 by decide]
              omega
            rw [hsub]
            simp [valueWord, Rt.natWord, Rt.natLimit, show n < 2 ^ 63 by omega]
          · cases hvy
        · exact absurd hs hns
      · rcases hproj with ⟨hs', _⟩ | ⟨_, addr, fieldW, hρy, hload, hvw⟩
        · exact absurd hs' hs
        · have haddr : Lir.Addr.eval target.env context (Lower.mem y (Rt.fieldOffset i)) =
              some (addr + UInt64.ofNat (8 + 8 * i)) := by
            simp only [Lir.Addr.eval, Lower.mem, Rt.fieldOffset, Option.bind_eq_bind,
              Option.bind_some, hρy]
            rw [show (8 + 8 * (i : Int)) = ((8 + 8 * i : Nat) : Int) from by omega, Lir.dispWord_ofNat]
            simp
          refine ⟨.assign dst (.load .w64 .zero (Lower.mem y (Rt.fieldOffset i))), fieldW,
            rfl, rfl, ?_, hvw⟩
          simp only [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Option.bind_eq_bind, haddr,
            Option.bind_some, hload]
    cases hwx : R.varWidth source.fn x with
    | none =>
      simp only [hwx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at lowered
      obtain ⟨_, stFin, hbody, hpure⟩ := run_bind lowered
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨-, rfl⟩ := hpure
      obtain ⟨s, fieldW, rfl, hnc, hexec, hvw⟩ := evalProjStmt hbody
      have hstar := straight_star (rest := callers) targetLookup held nextExt opened
        (by simp [hnc]) hexec
      have hkeepAll : ∀ z < bound, z ≠ x → ∀ w0, target.env[z]? = some w0 →
          (target.env.insert x fieldW)[z]? = some w0 := by
        intro z _ hne w0 hw0; rw [Lir.env_insert_ne _ _ (Ne.symm hne)]; exact hw0
      obtain ⟨hW', hR'⟩ := update_envs_tagged words raws real hwx hvw (by simp) hkeepAll
      let afterFrame : Lir.Frame :=
        { fn := source.fn, label := off + state.cur,
          pos := ([s].reverse ++ state.acc).length, env := target.env.insert x fieldW }
      refine .inl ⟨afterFrame, rfl, by rw [fn, label, pos]; exact hstar, ?_, hW', hR'⟩
      exact ⟨fd, block, function, starts, off, chunk,
        { state with acc := [s].reverse ++ state.acc, fresh := state.fresh }, final,
        lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
        labeled', opened', Nat.le_trans fresh grows.fresh,
        ⟨pre ++ [.bind x (.proj y c i)], by simpa using body⟩, rfl, rfl, rfl⟩
    | some sw =>
      simp only [hwx, Option.isSome_some, ↓reduceIte] at lowered
      rw [hwx] at hfitRes
      obtain ⟨nRes, rfl, hltSw⟩ := hfitRes
      obtain ⟨t, stA, htA, hrestA⟩ := run_bind lowered
      have hfrA : freshReg.run state = .ok (state.fresh, { state with fresh := state.fresh + 1 }) := rfl
      rw [hfrA] at htA; simp only [Except.ok.injEq, Prod.mk.injEq] at htA
      obtain ⟨rfl, rfl⟩ := htA
      obtain ⟨_, stB, hpB, hrestB⟩ := run_bind hrestA
      obtain ⟨_, stC, hassB, hpure⟩ := run_bind hrestB
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨-, rfl⟩ := hpure
      obtain ⟨s, fieldW, rfl, hnc, hexec1, hvw⟩ := evalProjStmt hpB
      simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hassB
      subst hassB
      let s2 : Lir.Stmt := .assign x (.bin .shr .w64 (.v state.fresh) (.imm 1))
      have hexec : Lir.execList target.env mem context [s, s2] =
          some ((target.env.insert state.fresh fieldW).insert x (fieldW >>> 1), mem) := by
        simp only [Lir.execList] at hexec1 ⊢
        cases hs1 : Lir.Stmt.exec target.env mem context s with
        | none => simp [hs1] at hexec1
        | some p =>
          cases p with
          | mk env1 mem1 =>
            simp only [hs1, Option.some.injEq, Prod.mk.injEq] at hexec1
            obtain ⟨rfl, rfl⟩ := hexec1
            simp [s2, lir_eval]
      let stComb : St :=
        { acc := [s2].reverse ++ ([s].reverse ++ state.acc),
          done := state.done, cur := state.cur, params := state.params, next := state.next,
          fresh := state.fresh + 1 }
      have hstEq : stComb =
          { state with acc := [s, s2].reverse ++ state.acc, fresh := state.fresh + 1 } := by
        simp [stComb, List.reverse_cons]
      have hstar := straight_star (rest := callers) targetLookup held (by rw [← hstEq]; exact nextExt)
        opened (by
          intro st' hst'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hst'
          rcases hst' with rfl | rfl
          · exact hnc
          · rfl)
        hexec
      have hrawRes : RawValW sw (.lit (.nat nRes)) (fieldW >>> 1) :=
        RawValW.of_toNat (untag_tagged_toNat hvw)
          (WantFit.lt_size_of_toNat hltSw (untag_tagged_toNat hvw))
      have hkeepAll : ∀ z < bound, z ≠ x → ∀ w0, target.env[z]? = some w0 →
          ((target.env.insert state.fresh fieldW).insert x (fieldW >>> 1))[z]? = some w0 := by
        intro z hz hne w0 hw0
        rw [Lir.env_insert_ne _ _ (Ne.symm hne),
          Lir.env_insert_ne _ _ (by omega)]
        exact hw0
      obtain ⟨hW', hR'⟩ := update_envs_raw words raws real hwx hrawRes (by simp) hkeepAll
      let afterFrame : Lir.Frame :=
        { fn := source.fn, label := off + state.cur,
          pos := ([s2].reverse ++ ([s].reverse ++ state.acc)).length,
          env := (target.env.insert state.fresh fieldW).insert x (fieldW >>> 1) }
      refine .inl ⟨afterFrame, rfl, ?_, ?_, hW', hR'⟩
      · rw [fn, label, pos]; simpa [afterFrame, List.reverse_cons] using hstar
      · exact ⟨fd, block, function, starts, off, chunk,
          { acc := [s2].reverse ++ ([s].reverse ++ state.acc),
            done := state.done, cur := state.cur, params := state.params, next := state.next,
            fresh := state.fresh + 1 }, final,
          lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
          labeled', opened', Nat.le_trans fresh grows.fresh,
          ⟨pre ++ [.bind x (.proj y c i)], by simpa using body⟩, rfl, rfl, rfl⟩

/-! ## Section 4: `arrRepModel`, `ValRepOk` Heap Preservation, and `arrLayoutOk_parts` -/

/-- Inverse of `Cfg.Rc.Raw.shapeElemKindToRt`: map physical `Rt.Rc.Array.ElemKind` back to
`Shape.ElemKind`. -/
def rtElemKindToShape : Rt.Rc.Array.ElemKind → Shape.ElemKind
  | .boxed => .boxed
  | .packed .w8 => .packed .w8
  | .packed .w16 => .packed .w16
  | .packed .w32 => .packed .w32
  | .packed .w64 => .packed .w64

theorem rtElemKindToShape_inv (k : Shape.ElemKind) :
    rtElemKindToShape (Cfg.Rc.Raw.shapeElemKindToRt k) = k := by
  cases k with
  | boxed => rfl
  | packed w => cases w <;> rfl

theorem shapeElemKindToRt_inv (k : Rt.Rc.Array.ElemKind) :
    Cfg.Rc.Raw.shapeElemKindToRt (rtElemKindToShape k) = k := by
  cases k with
  | boxed => rfl
  | packed w => cases w <;> rfl

/-- Read the `Shape.ElemKind` of heap location `l` from its physical 16-bit header tag at
`addr + 2` (defaulting to `.boxed` for non-packed tags). -/
def cellShapeElemKind (addresses : AddressMap) (mem : X86.Memory) (l : Nat) : Shape.ElemKind :=
  match addresses l with
  | some addr =>
    match Lir.loadWord mem .w16 .zero (addr + 2) with
    | some w =>
      if w == UInt64.ofNat (Rt.Rc.Array.ElemKind.packed .w8).tag then .packed .w8
      else if w == UInt64.ofNat (Rt.Rc.Array.ElemKind.packed .w16).tag then .packed .w16
      else if w == UInt64.ofNat (Rt.Rc.Array.ElemKind.packed .w32).tag then .packed .w32
      else if w == UInt64.ofNat (Rt.Rc.Array.ElemKind.packed .w64).tag then .packed .w64
      else .boxed
    | none => .boxed
  | none => .boxed

theorem cellShapeElemKind_of_liveArrKind {addresses : AddressMap} {mem : X86.Memory} {l : Nat}
    {k : Rt.Rc.Array.ElemKind} (hk : LiveArrKind addresses mem l k) :
    cellShapeElemKind addresses mem l = rtElemKindToShape k := by
  obtain ⟨addr, ha, hload⟩ := hk
  cases k with
  | boxed =>
    simp [cellShapeElemKind, ha, hload, rtElemKindToShape, ElemKind.tag,
      X86.ELFRodata.tagBoxedArray, X86.ELFRodata.tagByteArray, tagU16Array, tagU32Array,
      X86.ELFRodata.tagLimbArray]
  | packed w =>
    cases w <;>
      simp [cellShapeElemKind, ha, hload, rtElemKindToShape, ElemKind.tag,
        X86.ELFRodata.tagByteArray, tagU16Array, tagU32Array, X86.ELFRodata.tagLimbArray]

/-- Concrete `RepModel` over `Own.RVal` reading array kinds directly from `(H, addresses, mem)`:
* Empty array `.ctor0 (Fir.arrInfo 0)` has `none` kind (polymorphic across all `ElemKind`s);
* Non-empty live array cell `.loc l` has `some (cellShapeElemKind addresses mem l)` and its fields;
* Non-array constructors report `(c.key, fields)` in `asCtor`. -/
def arrRepModel (H : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory) :
    RawW.RepModel Own.RVal where
  asArr
    | .ctor0 c => if c == Fir.arrInfo 0 then some (none, []) else none
    | .loc l =>
      match H.cell? l with
      | some (.live _ _ b) =>
        if b.ctor == Fir.arrInfo b.fields.length then
          some (some (cellShapeElemKind addresses mem l), b.fields)
        else none
      | _ => none
    | _ => none
  asCtor
    | .ctor0 c => if c == Fir.arrInfo 0 then none else some (c.key, [])
    | .loc l =>
      match H.cell? l with
      | some (.live _ _ b) =>
        if b.ctor == Fir.arrInfo b.fields.length then none else some (b.ctor.key, b.fields)
      | _ => none
    | _ => none

private theorem liveArrKind_of_arrCell_body {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {l refs : Nat} {mode : Own.OMode} {b : Own.Body}
    (hc : H.cell? l = some (.live refs mode b))
    (harr : b.ctor.key = .arr) (hnat : Own.natCellAt nc mode b = none) :
    b.ctor = Fir.arrInfo b.fields.length ∧ ∃ k, LiveArrKind addresses mem l k := by
  obtain ⟨rfl, slot, _, _, ha, hcell⟩ := hready.idle.live_slot hc
  cases hcell with
  | ctor hne _ _ => exact absurd harr hne
  | arr hctorEq _ k _ _ _ hac _ =>
    exact ⟨hctorEq, k, LiveArrKind.of_arrCell ha hac⟩
  | nat n hb _ _ hlc hnc =>
    subst hb hnc
    have hge := hlc.ge
    simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hnat

private theorem natCellAt_of_arrInfo {b : Own.Body} {m : Own.OMode} {k : Nat}
    (h : b.ctor = Fir.arrInfo k) : Own.natCellAt nc m b = none :=
  Own.natCellAt_of_ctor_ne (by rw [h]; simp [Fir.arrInfo, Own.natInfo])

/-- **`ValRepOk_liveArrKind`**: a non-empty array location `.loc l` satisfying `ValRepOk` at
`.arr e len` has physical header kind `Cfg.Rc.Raw.shapeElemKindToRt e.elemKind`! -/
theorem ValRepOk_liveArrKind {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (_hHok : Own.Rc.HeapOk H)
    {e : Shape.Shape} {len : Option Nat} {v : Own.RVal}
    (hrep : RawW.ValRepOk cert (arrRepModel H addresses mem) (.arr e len) v) :
    ∀ l, v = .loc l → LiveArrKind addresses mem l (Cfg.Rc.Raw.shapeElemKindToRt e.elemKind) := by
  intro l hv
  subst hv
  obtain ⟨k, xs, hasArr, hk, _⟩ := RawW.valRepOk_arr_elemKind hrep
  simp only [arrRepModel] at hasArr
  cases hc : H.cell? l with
  | none => simp [hc] at hasArr
  | some cell =>
    cases cell with
    | dead => simp [hc] at hasArr
    | live refs mode b =>
      simp only [hc] at hasArr
      split at hasArr
      · rename_i hctor
        simp only [Option.some.injEq, Prod.mk.injEq] at hasArr
        obtain ⟨rfl, _⟩ := hasArr
        have hctorEq : b.ctor = Fir.arrInfo b.fields.length := by simpa using hctor
        have hkey : b.ctor.key = .arr := by rw [hctorEq]; rfl
        obtain ⟨_, kRt, hkRt⟩ := liveArrKind_of_arrCell_body hready hc hkey
          (natCellAt_of_arrInfo hctorEq)
        have hcs : cellShapeElemKind addresses mem l = rtElemKindToShape kRt :=
          cellShapeElemKind_of_liveArrKind hkRt
        have heq : rtElemKindToShape kRt = e.elemKind := hcs.symm.trans (hk _ rfl)
        rw [← heq, shapeElemKindToRt_inv]
        exact hkRt
      · cases hasArr

/-- **`ValRepOk_allBoxed_liveArrKind`**: an `AllBoxed` non-empty array location `.loc l` has
physical header kind `.boxed`! -/
theorem ValRepOk_allBoxed_liveArrKind {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (_hHok : Own.Rc.HeapOk H)
    {v : Own.RVal} (hbox : RawW.AllBoxed (arrRepModel H addresses mem) v) :
    ∀ l, v = .loc l → v.asArr H ≠ none → LiveArrKind addresses mem l .boxed := by
  intro l hv has
  subst hv
  cases hc : H.cell? l with
  | none => simp [Own.RVal.asArr_loc, hc] at has
  | some cell =>
    cases cell with
    | dead => simp [Own.RVal.asArr_loc, hc] at has
    | live refs mode b =>
      simp only [Own.RVal.asArr_loc, hc] at has
      split at has
      · rename_i hkey
        obtain ⟨hctorEq, kRt, hkRt⟩ := liveArrKind_of_arrCell_body hready hc hkey.1 hkey.2
        have hAsArr : (arrRepModel H addresses mem).asArr (.loc l) =
            some (some (cellShapeElemKind addresses mem l), b.fields) := by
          simp [arrRepModel, hc, hctorEq]
        cases hbox with
        | arr hA hkB _ =>
          rw [hAsArr] at hA
          simp only [Option.some.injEq, Prod.mk.injEq] at hA
          obtain ⟨rfl, _⟩ := hA
          have hcs := cellShapeElemKind_of_liveArrKind hkRt
          have heq : rtElemKindToShape kRt = .boxed := hcs.symm.trans (hkB _ rfl)
          have hkBox : kRt = .boxed := by
            rw [← shapeElemKindToRt_inv kRt, heq]; rfl
          subst hkBox
          exact hkRt
        | ctor hNo _ _ => rw [hAsArr] at hNo; cases hNo
        | atom hNo _ => rw [hAsArr] at hNo; cases hNo
      · exact absurd rfl has

private theorem toFirList_mem_den {H : Own.Heap nc} :
    ∀ {fuel : Nat} {vs : List Own.RVal} {ws : List Fir.Val},
      fuel ≤ H.size + 1 →
      Own.toFirList H fuel vs = some ws →
      ∀ x ∈ vs, ∃ wx, Own.Proof.Den H x wx
  | _, [], _, _, _, _, hx => nomatch hx
  | fuel, v :: vs, ws, hle, h, x, hx => by
    simp only [Own.toFirList] at h
    cases hv : Own.toFir H fuel v with
    | none => simp [hv] at h
    | some w0 =>
      cases hvs : Own.toFirList H fuel vs with
      | none => simp [hv, hvs] at h
      | some ws' =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨w0, Own.Proof.toFir_ext (Own.Proof.Ext.refl H) hle hv⟩
        · exact toFirList_mem_den hle hvs x hx

/-- A denoting location is a live cell whose fields denote, in either mode (a natural's leaf cell's
one field is its literal). -/
theorem den_loc_fields {H : Own.Heap nc} {l : Nat} {w : Fir.Val}
    (h : Own.Proof.Den H (.loc l) w) :
    ∃ r m b ws, H.cell? l = some (.live r m b) ∧ Own.toFirList H H.size b.fields = some ws := by
  obtain ⟨r, m, b, hc, ⟨n, hn, _⟩ | ⟨_, ws, _, htl⟩⟩ := Own.Proof.den_locN h
  · obtain ⟨_, rfl, _⟩ := Own.natCellAt_eq_some hn
    exact ⟨r, m, _, [.lit (.nat n)], hc, by simp [Own.natBody, Own.toFirList, Own.toFir]⟩
  · exact ⟨r, m, b, ws, hc, htl⟩

private theorem arrRepModel_agree_loc {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {l : Nat} (hl : l < H.size) {r : Nat} {m : Own.OMode} {b : Own.Body}
    (hc' : H'.cell? l = some (.live r m b)) :
    (arrRepModel H' addresses' mem').asArr (.loc l) =
      (arrRepModel H addresses mem).asArr (.loc l) ∧
    (arrRepModel H' addresses' mem').asCtor (.loc l) =
      (arrRepModel H addresses mem).asCtor (.loc l) ∧
    (∀ x ∈ b.fields, Own.Plain.Bounded H.size x) := by
  obtain ⟨r0, hc0⟩ := hcell l r m b hl hc'
  have hbndFields : ∀ x ∈ b.fields, Own.Plain.Bounded H.size x := by
    intro x hx
    cases x with
    | lit _ | ctor0 _ | erased => trivial
    | loc ch =>
      have := (hHok l r0 m b hc0).2.2.2.2 ch hx
      show ch < H.size; omega
  refine ⟨?_, ?_, hbndFields⟩
  · simp only [arrRepModel, hc', hc0]
    by_cases hct : (b.ctor == Fir.arrInfo b.fields.length) = true
    · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      have hkey : b.ctor.key = .arr := by
        have : b.ctor = Fir.arrInfo b.fields.length := by simpa using hct
        rw [this]; rfl
      obtain ⟨_, kRt, hk0⟩ := liveArrKind_of_arrCell_body hready hc0 hkey
        (natCellAt_of_arrInfo (by simpa using hct))
      have hk1 := hak l r m b kRt hl hc' hk0
      rw [cellShapeElemKind_of_liveArrKind hk1, cellShapeElemKind_of_liveArrKind hk0]
    · simp only [Bool.not_eq_true] at hct
      simp only [hct, Bool.false_eq_true, ↓reduceIte]
  · simp only [arrRepModel, hc', hc0]

/-- **`AllBoxed_preserve`**: `AllBoxed` over `arrRepModel` is preserved for any surviving
`H.size`-bounded value that denotes in `H'`, under `ArrKindsPreserved` + live-cell pullback. -/
theorem AllBoxed_preserve {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {v : Own.RVal} (hden : ∃ w, Own.Proof.Den H' v w) (hbnd : Own.Plain.Bounded H.size v)
    (hbox : RawW.AllBoxed (arrRepModel H addresses mem) v) :
    RawW.AllBoxed (arrRepModel H' addresses' mem') v := by
  induction hbox with
  | @arr v k xs hArr hk hxs ih =>
    cases v with
    | lit _ | erased => simp [arrRepModel] at hArr
    | ctor0 c =>
      have hArr' : (arrRepModel H' addresses' mem').asArr (.ctor0 c) = some (k, xs) := hArr
      have hxsNil : xs = [] := by
        simp only [arrRepModel] at hArr; split at hArr <;> simp_all
      subst hxsNil
      exact .arr hArr' hk (fun _ h => nomatch h)
    | loc l =>
      obtain ⟨w, hdw⟩ := hden
      obtain ⟨r, m, b, ws, hc', htl⟩ := den_loc_fields hdw
      obtain ⟨hEqA, _, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      have hArr' : (arrRepModel H' addresses' mem').asArr (.loc l) = some (k, xs) :=
        hEqA.trans hArr
      have hxsEq : xs = b.fields := by
        simp only [arrRepModel, hc'] at hArr'
        split at hArr' <;> simp_all
      subst hxsEq
      refine .arr hArr' hk fun x hx => ?_
      exact ih x hx (toFirList_mem_den (Nat.le_succ _) htl x hx) (hbndF x hx)
  | @ctor v c fs hNoArr hCtor hfs ih =>
    cases v with
    | lit _ | erased => simp [arrRepModel] at hCtor
    | ctor0 ci =>
      have hNoArr' : (arrRepModel H' addresses' mem').asArr (.ctor0 ci) = none := hNoArr
      have hCtor' : (arrRepModel H' addresses' mem').asCtor (.ctor0 ci) = some (c, fs) := hCtor
      have hfsNil : fs = [] := by
        simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
      subst hfsNil
      exact .ctor hNoArr' hCtor' (fun _ h => nomatch h)
    | loc l =>
      obtain ⟨w, hdw⟩ := hden
      obtain ⟨r, m, b, ws, hc', htl⟩ := den_loc_fields hdw
      obtain ⟨hEqA, hEqC, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      have hNoArr' : (arrRepModel H' addresses' mem').asArr (.loc l) = none := hEqA.trans hNoArr
      have hCtor' : (arrRepModel H' addresses' mem').asCtor (.loc l) = some (c, fs) :=
        hEqC.trans hCtor
      have hfsEq : fs = b.fields := by
        simp only [arrRepModel, hc'] at hCtor'
        split at hCtor' <;> simp_all
      subst hfsEq
      refine .ctor hNoArr' hCtor' fun x hx => ?_
      exact ih x hx (toFirList_mem_den (Nat.le_succ _) htl x hx) (hbndF x hx)
  | @atom v hNoArr hNoCtor =>
    cases v with
    | lit l => exact .atom rfl rfl
    | erased => exact .atom rfl rfl
    | ctor0 ci => exact .atom hNoArr hNoCtor
    | loc l =>
      obtain ⟨w, hdw⟩ := hden
      obtain ⟨r, m, b, ws, hc', _⟩ := den_loc_fields hdw
      obtain ⟨hEqA, hEqC, _⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      exact .atom (hEqA.trans hNoArr) (hEqC.trans hNoCtor)

mutual
/-- **`ValRepOk_preserve`**: `ValRepOk` over `arrRepModel` is preserved for any surviving
`H.size`-bounded value that denotes in `H'`, under `ArrKindsPreserved` + live-cell pullback. -/
theorem ValRepOk_preserve {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {σ : Shape.Shape} {v : Own.RVal}
    (hrep : RawW.ValRepOk cert (arrRepModel H addresses mem) σ v)
    (hden : ∃ w, Own.Proof.Den H' v w) (hbnd : Own.Plain.Bounded H.size v) :
    RawW.ValRepOk cert (arrRepModel H' addresses' mem') σ v :=
  match hrep with
  | .any hb => .any (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .irr hb => .irr (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .nat hb => .nat (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .natLt hb => .natLt (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .word hb => .word (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .enum hb => .enum (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .fn hb => .fn (AllBoxed_preserve hready hHok hak hcell hden hbnd hb)
  | .inter ha hb =>
    .inter (ValRepOk_preserve hready hHok hak hcell ha hden hbnd)
      (ValRepOk_preserve hready hHok hak hcell hb hden hbnd)
  | @RawW.ValRepOk.arr _ _ _ e len k v xs hArr hk hElems => by
    have hRec : ∀ x ∈ xs, (∃ w, Own.Proof.Den H' x w) → Own.Plain.Bounded H.size x →
        RawW.ValRepOk cert (arrRepModel H' addresses' mem') e x :=
      fun x hx hd hb => ValRepOk_preserve hready hHok hak hcell (hElems x hx) hd hb
    cases v with
    | lit _ | erased => simp [arrRepModel] at hArr
    | ctor0 ci =>
      have hArr' : (arrRepModel H' addresses' mem').asArr (.ctor0 ci) = some (k, xs) := hArr
      have hxsNil : xs = [] := by
        simp only [arrRepModel] at hArr; split at hArr <;> simp_all
      subst hxsNil
      exact .arr hArr' hk (fun _ h => nomatch h)
    | loc l =>
      obtain ⟨w, hdw⟩ := hden
      obtain ⟨r, m, b, ws, hc', htl⟩ := den_loc_fields hdw
      obtain ⟨hEqA, _, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      have hArr' : (arrRepModel H' addresses' mem').asArr (.loc l) = some (k, xs) :=
        hEqA.trans hArr
      have hxsEq : xs = b.fields := by
        simp only [arrRepModel, hc'] at hArr'
        split at hArr' <;> simp_all
      exact .arr hArr' hk fun x hx =>
        hRec x hx (toFirList_mem_den (Nat.le_succ _) htl x (hxsEq ▸ hx)) (hbndF x (hxsEq ▸ hx))
  | @RawW.ValRepOk.data _ _ _ d D c fl v fs hD hc hNoArr hCtor hfs => by
    have hRecFs : (∀ x ∈ fs, ∃ w, Own.Proof.Den H' x w) →
        (∀ x ∈ fs, Own.Plain.Bounded H.size x) →
        RawW.ValsRepOk cert (arrRepModel H' addresses' mem') fl fs :=
      fun hd hb => ValsRepOk_preserve hready hHok hak hcell hfs hd hb
    cases v with
    | lit _ | erased => simp [arrRepModel] at hCtor
    | ctor0 ci =>
      have hNoArr' : (arrRepModel H' addresses' mem').asArr (.ctor0 ci) = none := hNoArr
      have hCtor' : (arrRepModel H' addresses' mem').asCtor (.ctor0 ci) = some (c, fs) := hCtor
      have hfsNil : fs = [] := by
        simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
      exact .data hD hc hNoArr' hCtor'
        (hRecFs (fun x hx => by rw [hfsNil] at hx; cases hx)
          (fun x hx => by rw [hfsNil] at hx; cases hx))
    | loc l =>
      obtain ⟨w, hdw⟩ := hden
      obtain ⟨r, m, b, ws, hc', htl⟩ := den_loc_fields hdw
      obtain ⟨hEqA, hEqC, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      have hNoArr' : (arrRepModel H' addresses' mem').asArr (.loc l) = none := hEqA.trans hNoArr
      have hCtor' : (arrRepModel H' addresses' mem').asCtor (.loc l) = some (c, fs) :=
        hEqC.trans hCtor
      have hfsEq : fs = b.fields := by
        simp only [arrRepModel, hc'] at hCtor'
        split at hCtor' <;> simp_all
      exact .data hD hc hNoArr' hCtor'
        (hRecFs (fun x hx => toFirList_mem_den (Nat.le_succ _) htl x (hfsEq ▸ hx))
          (fun x hx => hbndF x (hfsEq ▸ hx)))

theorem ValsRepOk_preserve {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {fl : List Shape.Shape} {fs : List Own.RVal}
    (hreps : RawW.ValsRepOk cert (arrRepModel H addresses mem) fl fs)
    (hdens : ∀ x ∈ fs, ∃ w, Own.Proof.Den H' x w)
    (hbnds : ∀ x ∈ fs, Own.Plain.Bounded H.size x) :
    RawW.ValsRepOk cert (arrRepModel H' addresses' mem') fl fs :=
  match hreps with
  | .nil => .nil
  | .cons hx hxs =>
    .cons (ValRepOk_preserve hready hHok hak hcell hx (hdens _ (by simp)) (hbnds _ (by simp)))
      (ValsRepOk_preserve hready hHok hak hcell hxs
        (fun y hy => hdens y (by simp [hy])) (fun y hy => hbnds y (by simp [hy])))
end

/-- Monotone-heap corollary of `AllBoxed_preserve` (for steps like `inc` / `alloc` where every
live cell of `H` stays live in `H'` with the same body, needing no `Den H' v w` hypothesis). -/
theorem AllBoxed_preserve_live {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlive : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
      ∃ r, H'.cell? l' = some (.live r m b))
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {v : Own.RVal} (hbnd : Own.Plain.Bounded H.size v)
    (hbox : RawW.AllBoxed (arrRepModel H addresses mem) v) :
    RawW.AllBoxed (arrRepModel H' addresses' mem') v := by
  induction hbox with
  | @arr v k xs hArr hk hxs ih =>
    cases v with
    | lit _ | erased => simp [arrRepModel] at hArr
    | ctor0 c =>
      have hxsNil : xs = [] := by
        simp only [arrRepModel] at hArr; split at hArr <;> simp_all
      subst hxsNil
      exact .arr hArr hk (fun _ h => nomatch h)
    | loc l =>
      have hc0 : ∃ r0 m b, H.cell? l = some (.live r0 m b) ∧ xs = b.fields := by
        simp only [arrRepModel] at hArr
        cases hc : H.cell? l with
        | none => simp [hc] at hArr
        | some cell =>
          cases cell with
          | dead => simp [hc] at hArr
          | live r0 m b =>
            simp only [hc] at hArr
            split at hArr
            · simp only [Option.some.injEq, Prod.mk.injEq] at hArr
              exact ⟨r0, m, b, rfl, hArr.2.symm⟩
            · cases hArr
      obtain ⟨r0, m, b, hc0, rfl⟩ := hc0
      obtain ⟨r, hc'⟩ := hlive l r0 m b hbnd hc0
      obtain ⟨hEqA, _, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      exact .arr (hEqA.trans hArr) hk fun x hx => ih x hx (hbndF x hx)
  | @ctor v c fs hNoArr hCtor hfs ih =>
    cases v with
    | lit _ | erased => simp [arrRepModel] at hCtor
    | ctor0 ci =>
      have hfsNil : fs = [] := by
        simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
      subst hfsNil
      exact .ctor hNoArr hCtor (fun _ h => nomatch h)
    | loc l =>
      have hc0 : ∃ r0 m b, H.cell? l = some (.live r0 m b) ∧ fs = b.fields := by
        simp only [arrRepModel] at hCtor
        cases hc : H.cell? l with
        | none => simp [hc] at hCtor
        | some cell =>
          cases cell with
          | dead => simp [hc] at hCtor
          | live r0 m b =>
            simp only [hc] at hCtor
            split at hCtor
            · cases hCtor
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCtor
              exact ⟨r0, m, b, rfl, hCtor.2.symm⟩
      obtain ⟨r0, m, b, hc0, rfl⟩ := hc0
      obtain ⟨r, hc'⟩ := hlive l r0 m b hbnd hc0
      obtain ⟨hEqA, hEqC, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      exact .ctor (hEqA.trans hNoArr) (hEqC.trans hCtor) fun x hx => ih x hx (hbndF x hx)
  | @atom v hNoArr hNoCtor =>
    cases v with
    | lit _ | erased | ctor0 _ => exact .atom hNoArr hNoCtor
    | loc l =>
      cases hc' : H'.cell? l with
      | none => exact .atom (by simp [arrRepModel, hc']) (by simp [arrRepModel, hc'])
      | some cell =>
        cases cell with
        | dead => exact .atom (by simp [arrRepModel, hc']) (by simp [arrRepModel, hc'])
        | live r m b =>
          obtain ⟨hEqA, hEqC, _⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
          exact .atom (hEqA.trans hNoArr) (hEqC.trans hNoCtor)

mutual
/-- Monotone-heap corollary of `ValRepOk_preserve`. -/
theorem ValRepOk_preserve_live {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlive : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
      ∃ r, H'.cell? l' = some (.live r m b))
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {σ : Shape.Shape} {v : Own.RVal}
    (hrep : RawW.ValRepOk cert (arrRepModel H addresses mem) σ v)
    (hbnd : Own.Plain.Bounded H.size v) :
    RawW.ValRepOk cert (arrRepModel H' addresses' mem') σ v :=
  match hrep with
  | .any hb => .any (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .irr hb => .irr (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .nat hb => .nat (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .natLt hb => .natLt (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .word hb => .word (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .enum hb => .enum (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .fn hb => .fn (AllBoxed_preserve_live hready hHok hak hlive hcell hbnd hb)
  | .inter ha hb =>
    .inter (ValRepOk_preserve_live hready hHok hak hlive hcell ha hbnd)
      (ValRepOk_preserve_live hready hHok hak hlive hcell hb hbnd)
  | @RawW.ValRepOk.arr _ _ _ e len k v xs hArr hk hElems => by
    have hRec : ∀ x ∈ xs, Own.Plain.Bounded H.size x →
        RawW.ValRepOk cert (arrRepModel H' addresses' mem') e x :=
      fun x hx hb => ValRepOk_preserve_live hready hHok hak hlive hcell (hElems x hx) hb
    cases v with
    | lit _ | erased => simp [arrRepModel] at hArr
    | ctor0 ci =>
      have hxsNil : xs = [] := by
        simp only [arrRepModel] at hArr; split at hArr <;> simp_all
      subst hxsNil
      exact .arr hArr hk (fun _ h => nomatch h)
    | loc l =>
      have hc0 : ∃ r0 m b, H.cell? l = some (.live r0 m b) ∧ xs = b.fields := by
        simp only [arrRepModel] at hArr
        cases hc : H.cell? l with
        | none => simp [hc] at hArr
        | some cell =>
          cases cell with
          | dead => simp [hc] at hArr
          | live r0 m b =>
            simp only [hc] at hArr
            split at hArr
            · simp only [Option.some.injEq, Prod.mk.injEq] at hArr
              exact ⟨r0, m, b, rfl, hArr.2.symm⟩
            · cases hArr
      obtain ⟨r0, m, b, hc0, hxsEq⟩ := hc0
      obtain ⟨r, hc'⟩ := hlive l r0 m b hbnd hc0
      obtain ⟨hEqA, _, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      exact .arr (hEqA.trans hArr) hk fun x hx => hRec x hx (hbndF x (hxsEq ▸ hx))
  | @RawW.ValRepOk.data _ _ _ d D c fl v fs hD hc hNoArr hCtor hfs => by
    have hRecFs : (∀ x ∈ fs, Own.Plain.Bounded H.size x) →
        RawW.ValsRepOk cert (arrRepModel H' addresses' mem') fl fs :=
      fun hb => ValsRepOk_preserve_live hready hHok hak hlive hcell hfs hb
    cases v with
    | lit _ | erased => simp [arrRepModel] at hCtor
    | ctor0 ci =>
      have hfsNil : fs = [] := by
        simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
      exact .data hD hc hNoArr hCtor (hRecFs (fun x hx => by rw [hfsNil] at hx; cases hx))
    | loc l =>
      have hc0 : ∃ r0 m b, H.cell? l = some (.live r0 m b) ∧ fs = b.fields := by
        simp only [arrRepModel] at hCtor
        cases hc : H.cell? l with
        | none => simp [hc] at hCtor
        | some cell =>
          cases cell with
          | dead => simp [hc] at hCtor
          | live r0 m b =>
            simp only [hc] at hCtor
            split at hCtor
            · cases hCtor
            · simp only [Option.some.injEq, Prod.mk.injEq] at hCtor
              exact ⟨r0, m, b, rfl, hCtor.2.symm⟩
      obtain ⟨r0, m, b, hc0, hfsEq⟩ := hc0
      obtain ⟨r, hc'⟩ := hlive l r0 m b hbnd hc0
      obtain ⟨hEqA, hEqC, hbndF⟩ := arrRepModel_agree_loc hready hHok hak hcell hbnd hc'
      exact .data hD hc (hEqA.trans hNoArr) (hEqC.trans hCtor)
        (hRecFs (fun x hx => hbndF x (hfsEq ▸ hx)))

theorem ValsRepOk_preserve_live {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlive : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
      ∃ r, H'.cell? l' = some (.live r m b))
    (hcell : ∀ l' r m b, l' < H.size → H'.cell? l' = some (.live r m b) →
      ∃ r0, H.cell? l' = some (.live r0 m b))
    {fl : List Shape.Shape} {fs : List Own.RVal}
    (hreps : RawW.ValsRepOk cert (arrRepModel H addresses mem) fl fs)
    (hbnds : ∀ x ∈ fs, Own.Plain.Bounded H.size x) :
    RawW.ValsRepOk cert (arrRepModel H' addresses' mem') fl fs :=
  match hreps with
  | .nil => .nil
  | .cons hx hxs =>
    .cons (ValRepOk_preserve_live hready hHok hak hlive hcell hx (hbnds _ (by simp)))
      (ValsRepOk_preserve_live hready hHok hak hlive hcell hxs (fun y hy => hbnds y (by simp [hy])))
end

/-- **`ValOk_of_den_natLt`**: if `Own.Proof.Den H v w` satisfies `Fir.Shape.ValOk` at `σ` and
`σ.le (.natLt b) = true`, then `v = .lit (.nat n)` with `n < b`! -/
theorem ValOk_of_den_natLt {cert : Fir.Shape.ShapeCert} {H : Own.Heap}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {b : Nat}
    (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hle : σ.le (.natLt b) = true) :
    ∃ n, v = .lit (.nat n) ∧ n < b := by
  have hnat : Fir.Shape.ValOk cert Fir.Shape.arrEnc (.natLt b) w :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σ (.natLt b) w hle hv
  obtain ⟨n, rfl, hn⟩ := Fir.Proof.Shape.valOk_natLt_inv hnat
  cases v with
  | lit l =>
    cases l with
    | nat m =>
      simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
        Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at hden
      subst hden
      exact ⟨m, rfl, hn⟩
    | str _ =>
      simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | ctor0 _ | erased =>
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | loc l =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := Own.Proof.den_loc hden
    cases heq

/-- Corollary: `WantFit (some sw) v` directly from `Den H v w` + `ValOk` + `σ.le (.natLt sw.size)`. -/
theorem WantFit_of_den_natLt {cert : Fir.Shape.ShapeCert} {H : Own.Heap}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {sw : Src.Width}
    (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hle : σ.le (.natLt sw.size) = true) :
    WantFit (some sw) v :=
  let ⟨n, h, hlt⟩ := ValOk_of_den_natLt hden hv hle
  ⟨n, h, fun _ => hlt⟩

/-- **`ValOk_of_den_natFit`**: a value of a shape that `Raw.natFitOk` admits at width `w` is a
natural literal, below `w.size` unless `w` is 64 bits. -/
theorem ValOk_of_den_natFit {cert : Fir.Shape.ShapeCert} {H : Own.Heap}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {sw : Src.Width}
    (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hfit : Cfg.Rc.Raw.natFitOk σ sw = true) :
    ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size) := by
  unfold Cfg.Rc.Raw.natFitOk at hfit
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfit
  rcases hfit with hle | ⟨rfl, hle⟩
  · obtain ⟨n, rfl, hlt⟩ := ValOk_of_den_natLt hden hv hle
    exact ⟨n, rfl, fun _ => hlt⟩
  · have hnat : Fir.Shape.ValOk cert Fir.Shape.arrEnc .nat w :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σ .nat w hle hv
    obtain ⟨n, rfl⟩ := Fir.Proof.Shape.valOk_nat_inv hnat
    refine ⟨n, ?_, fun h => absurd rfl h⟩
    cases v with
    | lit l =>
      cases l with
      | nat m =>
        simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
          Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at hden
        rw [hden]
      | str _ =>
        simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
    | ctor0 _ | erased =>
      simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
    | loc l =>
      obtain ⟨_, _, _, _, _, heq, _⟩ := Own.Proof.den_loc hden
      cases heq

/-- `WantFit (some sw) v` from `Den H v w`, `ValOk` and `Raw.natFitOk σ sw`. -/
theorem WantFit_of_den_natFit {cert : Fir.Shape.ShapeCert} {H : Own.Heap}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {sw : Src.Width}
    (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hfit : Cfg.Rc.Raw.natFitOk σ sw = true) :
    WantFit (some sw) v :=
  ValOk_of_den_natFit hden hv hfit

/-- An unchecked raw register's shape bounds it below its width. -/
theorem ArrLayout.checkedVar_false {L : Cfg.Rc.Raw.ArrLayout} {f x : Nat} {sw : Src.Width}
    (hc : L.checkedVar f x = false) (hvw : L.varWidth f x = some sw) :
    ((L.cert.fn f).var x).le (.natLt sw.size) = true := by
  unfold Cfg.Rc.Raw.ArrLayout.checkedVar at hc
  rw [hvw] at hc
  simpa using hc

/-- Structured decomposition of `Cfg.Rc.Raw.arrLayoutOk F L = true`. -/
structure ArrLayoutOkParts (F : Fir.Program) (L : Cfg.Rc.Raw.ArrLayout) : Prop where
  checked : Fir.Shape.Checked F L.cert
  allBoxedOk : Fir.ShapeInfer.allBoxedTableOk L.cert (Fir.ShapeInfer.allBoxedTable L.cert) = true
  flowsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun}, F.fun? f = some fd →
    Fir.ShapeInfer.codeFlowsData F L.cert (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) fd.body = true
  varsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun} {x : Fir.Var} {w : Src.Width},
    F.fun? f = some fd → L.varWidth f x = some w →
    (!(Cfg.Rc.Raw.nonNatSwitchVars F.known fd.body .leaf).contains x) = true ∧
      Cfg.Rc.Raw.natFitOk ((L.cert.fn f).var x) w = true
  retOk : ∀ {f : Fir.FunId} {fd : Fir.Fun} {w : Src.Width},
    F.fun? f = some fd → L.retWidth f = some w →
    (!F.exports.contains f) = true ∧ Cfg.Rc.Raw.natFitOk (L.cert.fn f).ret w = true
  shapeVarsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun} {x : Fir.Var},
    F.fun? f = some fd → fd.vars ≤ x → (L.cert.fn f).var x = .any
  arrCodeOk : ∀ {f : Fir.FunId} {fd : Fir.Fun}, F.fun? f = some fd →
    Cfg.Rc.Raw.arrCodeConsistent F L.cert (L.cert.fn f) fd.body = true
  exportsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun}, f ∈ F.exports → F.fun? f = some fd →
    L.retWidth f = none ∧
      ∀ p ∈ fd.params, L.varWidth f p.1 = none ∧ (L.cert.fn f).var p.1 = .any

/-- **`arrLayoutOk_parts`**: unpacks `Cfg.Rc.Raw.arrLayoutOk F L = true` into `Fir.Shape.Checked`,
`allBoxedTableOk`, per-function `codeFlowsData`, `varsOk`, `retOk`, `shapeVarsOk`,
`arrCodeConsistent`, and `exportsOk`. -/
theorem arrLayoutOk_parts {F : Fir.Program} {L : Cfg.Rc.Raw.ArrLayout}
    (h : Cfg.Rc.Raw.arrLayoutOk F L = true) : ArrLayoutOkParts F L := by
  unfold Cfg.Rc.Raw.arrLayoutOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hchk, hflows⟩, hfuns⟩, hexps⟩ := h
  unfold Fir.ShapeInfer.flowsOkArr at hflows
  simp only [Bool.and_eq_true, List.all_eq_true] at hflows
  obtain ⟨hallBox, hflowsFuns⟩ := hflows
  refine ⟨Fir.Proof.Shape.check_checked hchk, hallBox, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f fd hfd
    exact hflowsFuns (f, fd) (NatMap.mem_toList hfd)
  · intro f fd x w hfd hvw
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    have hvm : (L.vars.getD f .leaf).get? x = some w := hvw
    have hmem : (x, w) ∈ (L.vars.getD f .leaf).toList := NatMap.mem_toList hvm
    exact hfun.1.1.1 (x, w) hmem
  · intro f fd w hfd hrw
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    have hret := hfun.1.1.2
    simp only [hrw, Bool.and_eq_true] at hret
    exact hret
  · intro f fd x hfd hge
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    unfold Fir.Shape.FunShapes.var Src.NatMap.getD
    cases hx : ((L.cert.fn f).vars).get? x with
    | none => rfl
    | some σ =>
      have hlt : x < fd.vars := of_decide_eq_true (hfun.1.2 (x, σ) (NatMap.mem_toList hx))
      exact absurd hlt (Nat.not_lt_of_ge hge)
  · intro f fd hfd
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    exact hfun.2
  · intro f fd hexp hfd
    have hrow := hexps f hexp
    simp only [hfd, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hrow
    refine ⟨hrow.1, fun p hp => ?_⟩
    have hpOk := hrow.2 p hp
    simp only [Cfg.Rc.Raw.exportParamShapeOk] at hpOk
    refine ⟨hpOk.1, beq_iff_eq.mp hpOk.2⟩

/-- Structured decomposition of `Cfg.Rc.Raw.arrLayoutOkWith expParams F L = true`. -/
structure ArrLayoutOkPartsWith (expParams : Cfg.Rc.Raw.ExportParamShapes) (F : Fir.Program)
    (L : Cfg.Rc.Raw.ArrLayout) : Prop where
  checked : Fir.Shape.Checked F L.cert
  allBoxedOk : Fir.ShapeInfer.allBoxedTableOk L.cert (Fir.ShapeInfer.allBoxedTable L.cert) = true
  flowsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun}, F.fun? f = some fd →
    Fir.ShapeInfer.codeFlowsData F L.cert (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) fd.body = true
  varsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun} {x : Fir.Var} {w : Src.Width},
    F.fun? f = some fd → L.varWidth f x = some w →
    (!(Cfg.Rc.Raw.nonNatSwitchVars F.known fd.body .leaf).contains x) = true ∧
      Cfg.Rc.Raw.natFitOk ((L.cert.fn f).var x) w = true
  retOk : ∀ {f : Fir.FunId} {fd : Fir.Fun} {w : Src.Width},
    F.fun? f = some fd → L.retWidth f = some w →
    (!F.exports.contains f) = true ∧ Cfg.Rc.Raw.natFitOk (L.cert.fn f).ret w = true
  shapeVarsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun} {x : Fir.Var},
    F.fun? f = some fd → fd.vars ≤ x → (L.cert.fn f).var x = .any
  arrCodeOk : ∀ {f : Fir.FunId} {fd : Fir.Fun}, F.fun? f = some fd →
    Cfg.Rc.Raw.arrCodeConsistent F L.cert (L.cert.fn f) fd.body = true
  exportsOk : ∀ {f : Fir.FunId} {fd : Fir.Fun}, f ∈ F.exports → F.fun? f = some fd →
    L.retWidth f = none ∧
      ∀ idx p, fd.params[idx]? = some p →
        L.varWidth f p.1 = none ∧ (L.cert.fn f).var p.1 = expParams f idx

/-- **`arrLayoutOkWith_parts`**: unpacks `Cfg.Rc.Raw.arrLayoutOkWith expParams F L = true`. -/
theorem arrLayoutOkWith_parts {expParams : Cfg.Rc.Raw.ExportParamShapes} {F : Fir.Program}
    {L : Cfg.Rc.Raw.ArrLayout} (h : Cfg.Rc.Raw.arrLayoutOkWith expParams F L = true) :
    ArrLayoutOkPartsWith expParams F L := by
  unfold Cfg.Rc.Raw.arrLayoutOkWith at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hchk, hflows⟩, hfuns⟩, hexps⟩, _⟩ := h
  unfold Fir.ShapeInfer.flowsOkArr at hflows
  simp only [Bool.and_eq_true, List.all_eq_true] at hflows
  obtain ⟨hallBox, hflowsFuns⟩ := hflows
  refine ⟨Fir.Proof.Shape.check_checked hchk, hallBox, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f fd hfd
    exact hflowsFuns (f, fd) (NatMap.mem_toList hfd)
  · intro f fd x w hfd hvw
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    have hvm : (L.vars.getD f .leaf).get? x = some w := hvw
    have hmem : (x, w) ∈ (L.vars.getD f .leaf).toList := NatMap.mem_toList hvm
    exact hfun.1.1.1 (x, w) hmem
  · intro f fd w hfd hrw
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    have hret := hfun.1.1.2
    simp only [hrw, Bool.and_eq_true] at hret
    exact hret
  · intro f fd x hfd hge
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    unfold Fir.Shape.FunShapes.var Src.NatMap.getD
    cases hx : ((L.cert.fn f).vars).get? x with
    | none => rfl
    | some σ =>
      have hlt : x < fd.vars := of_decide_eq_true (hfun.1.2 (x, σ) (NatMap.mem_toList hx))
      exact absurd hlt (Nat.not_lt_of_ge hge)
  · intro f fd hfd
    have hfun := hfuns (f, fd) (NatMap.mem_toList hfd)
    exact hfun.2
  · intro f fd hexp hfd
    have hrow := hexps f hexp
    simp only [hfd, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hrow
    refine ⟨hrow.1, fun idx p hget => ?_⟩
    have hmem : (p, idx) ∈ fd.params.zipIdx := by
      have hlt : idx < fd.params.length := (List.getElem?_eq_some_iff.mp hget).1
      have heq : fd.params[idx] = p := (List.getElem?_eq_some_iff.mp hget).2
      have hzi : (fd.params.zipIdx)[idx]? = some (p, idx) := by
        simp [hlt, heq]
      exact List.mem_of_getElem? hzi
    have hpOk := hrow.2 (p, idx) hmem
    simp only [Cfg.Rc.Raw.exportParamShapeOkWith] at hpOk
    exact ⟨hpOk.1, beq_iff_eq.mp hpOk.2⟩

end IxCC.Cfg.Rc.Proof.Array

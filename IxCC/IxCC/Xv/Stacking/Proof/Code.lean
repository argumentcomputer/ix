import IxCC.Xv.Stacking.Proof.Shape
import IxCC.Xv.Stacking.Proof.InstXl

/-!
# Where the stacked code of an Xl position is

A program Stacking accepted (`Stk`) puts label `L` of function `k` at block
`labelBase + L` of the function's context (`ctxOf`), with the prologue
before label 0's body, each body instruction's code in order, and the
terminator's code after (`block_at`, `block_ok`). A checked function's stack
check is its first block (`check_at`); calls find a function's first block
and arity in the entry map (`entry_of`).
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86

/-- A program Stacking accepted, with the layouts, export passing and
convention it ran with. -/
structure Stk where
  p : LProgram
  layouts : List FrameLayout
  reps : Lir.FunId → Option (List ArgRep)
  env : Xl.Env
  st : Stacked
  ok : run p layouts reps env = .ok st

/-- The placed functions. -/
def Stk.placed (S : Stk) : List Placed := runPlaced S.p S.layouts S.reps

/-- Whether a placed function's prologue checks the stack, as a block shift. -/
def shiftOf (pl : Placed) : Nat := if FrameLayout.checked pl.facts pl.layout then 1 else 0

/-- The shrink-wrapping plan of a placed function, if any. -/
def shrinkOf (pl : Placed) : Option ShrinkPlan := ShrinkPlan.compute pl.func pl.layout pl.facts

/-- Blocks per crossing target bridge (2 when checked, 1 otherwise). -/
def strideOf (pl : Placed) : Nat := if FrameLayout.checked pl.facts pl.layout then 2 else 1

/-- First bridge block of a shrink-wrapped placed function. -/
def bridgeBaseOf (pl : Placed) (plan : ShrinkPlan) : Nat := pl.start + plan.preLabels.length

/-- First framed label block of a placed function. -/
def framedBaseOf (pl : Placed) : Nat :=
  match shrinkOf pl with
  | none => pl.start + shiftOf pl
  | some plan => bridgeBaseOf pl plan + plan.targets.length * strideOf pl

/-- Prefix emitted before framed label `L` of a placed function. -/
def framedPreOf (pl : Placed) (L : Nat) : List Instr :=
  if (shrinkOf pl).isNone && L == 0 then prologue pl.layout else []

/-- The framed context Stacking emits a placed function with. -/
def ctxOf (placed : List Placed) (pl : Placed) : FnCtx :=
  ⟨pl.layout, pl.facts.inArgs, framedBaseOf pl, pl.func.blocks.size, entriesOf placed, 0, none⟩

/-- The frameless pre-prologue context Stacking emits for a shrink-wrapped placed function. -/
def preCtxOf (placed : List Placed) (pl : Placed) (plan : ShrinkPlan) : FnCtx :=
  ⟨FrameLayout.empty, 0, pl.start, pl.func.blocks.size, entriesOf placed, 0,
    some (preTargetMap plan pl.start (bridgeBaseOf pl plan) (strideOf pl))⟩

private theorem foldl_insert_nodup {α : Type} :
    ∀ (ps : List (Nat × α)) (m : NatMap α), (ps.map Prod.fst).Nodup →
      ∀ k, (ps.foldl (fun m p => m.insert p.1 p.2) m).get? k =
        match ps.find? (fun p => p.1 == k) with
        | some p => some p.2
        | none => m.get? k
  | [], m, _, k => rfl
  | (a, v) :: rest, m, hnd, k => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, foldl_insert_nodup rest _ hnd.2 k]
    by_cases hak : a = k
    · subst hak
      have hnone : rest.find? (fun p => p.1 == a) = none := by
        rw [List.find?_eq_none]
        intro p hp heq
        have he : p.1 = a := beq_iff_eq.1 heq
        exact hnd.1 (List.mem_map.2 ⟨p, hp, he⟩)
      simp only [hnone, List.find?_cons, beq_self_eq_true]
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
    · have hneq : (a == k) = false := beq_false_of_ne hak
      simp only [List.find?_cons, hneq]
      cases rest.find? (fun p => p.1 == k) with
      | some p => rfl
      | none =>
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, ← Std.TreeMap.get?_eq_getElem?]
        have hc : compare a k ≠ .eq := fun e => hak (Nat.compare_eq_eq.1 e)
        simp [hc]

private theorem zipIdx_map_fst {α : Type} : ∀ (xs : List α) (n : Nat),
    (xs.zipIdx n).map Prod.fst = xs
  | [], _ => rfl
  | x :: xs, n => by simp [List.zipIdx_cons, zipIdx_map_fst xs (n + 1)]

private theorem nodup_getElem?_inj_aux {α : Type} : ∀ {xs : List α}, xs.Nodup →
    ∀ {i j : Nat} {a : α}, xs[i]? = some a → xs[j]? = some a → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, a, hi, hj => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact absurd (List.mem_of_getElem? (by simpa using hj)) hnd.1
  | x :: xs, hnd, i + 1, 0, a, hi, hj => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact absurd (List.mem_of_getElem? (by simpa using hi)) hnd.1
  | x :: xs, hnd, i + 1, j + 1, a, hi, hj => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem?_inj_aux hnd.2 (by simpa using hi) (by simpa using hj))

private theorem zipIdx_find?_eq_some {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (_hnd : xs.Nodup)
    {k : α} {p : α × Nat} (h : xs.zipIdx.find? (fun q => q.1 == k) = some p) :
    p.1 = k ∧ xs[p.2]? = some k := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred : p.1 = k := by simpa using List.find?_some h
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  simp only [List.getElem_zipIdx, Nat.zero_add] at hget
  have hp2 : p.2 = i := by rw [← hget]
  have hp1 : p.1 = xs[i]'(by simp at hi; exact hi) := by rw [← hget]
  refine ⟨hpred, ?_⟩
  rw [hp2, List.getElem?_eq_getElem (by simp at hi; exact hi), ← hp1, hpred]

private theorem zipIdx_find?_of_getElem? {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (hnd : xs.Nodup)
    {i : Nat} {k : α} (hi : xs[i]? = some k) :
    xs.zipIdx.find? (fun q => q.1 == k) = some (k, i) := by
  cases hf : xs.zipIdx.find? (fun q => q.1 == k) with
  | none =>
    have hmem : (k, i) ∈ xs.zipIdx := by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by simp [List.getElem?_zipIdx, hi]⟩
    have := List.find?_eq_none.1 hf (k, i) hmem
    simp at this
  | some p =>
    obtain ⟨hp1, hp2⟩ := zipIdx_find?_eq_some hnd hf
    have heq : p.2 = i := nodup_getElem?_inj_aux hnd hp2 hi
    cases p; simp only at hp1 heq; subst hp1 heq; rfl

theorem preTargetMap_get {f : Func Loc} {l : FrameLayout} {a : Facts} {plan : ShrinkPlan}
    (hspec : plan.Spec f l a) (start bridgeBase stride L : Nat) :
    ((preTargetMap plan start bridgeBase stride).get? L = some blk ↔
      (∃ i, plan.preLabels[i]? = some L ∧ blk = start + i) ∨
      (∃ k, plan.targets[k]? = some L ∧ blk = bridgeBase + k * stride)) := by
  unfold preTargetMap
  have hndT : ((plan.targets.zipIdx.map fun (t, k) => (t, bridgeBase + k * stride)).map Prod.fst).Nodup := by
    have : ((plan.targets.zipIdx.map fun (t, k) => (t, bridgeBase + k * stride)).map Prod.fst) = plan.targets := by
      rw [List.map_map]; simp [Function.comp_def, zipIdx_map_fst]
    rw [this]; exact hspec.tgtNodup
  have hndP : ((plan.preLabels.zipIdx.map fun (L, i) => (L, start + i)).map Prod.fst).Nodup := by
    have : ((plan.preLabels.zipIdx.map fun (L, i) => (L, start + i)).map Prod.fst) = plan.preLabels := by
      rw [List.map_map]; simp [Function.comp_def, zipIdx_map_fst]
    rw [this]; exact hspec.preNodup
  have hfold1 : ∀ (xs : List (Nat × Nat)) (m : NatMap Nat) (g : Nat → Nat),
      xs.foldl (fun m p => m.insert p.1 (g p.2)) m =
        (xs.map fun p => (p.1, g p.2)).foldl (fun m p => m.insert p.1 p.2) m := by
    intro xs; induction xs with
    | nil => intros; rfl
    | cons p ps ih => intros; simp [List.foldl_cons, ih]
  rw [hfold1 _ _ (fun k => bridgeBase + k * stride), hfold1 _ _ (fun i => start + i)]
  rw [foldl_insert_nodup _ _ hndT L, foldl_insert_nodup _ _ hndP L]
  have hfindMap : ∀ (xs : List (Nat × Nat)) (g : Nat → Nat),
      (xs.map fun p => (p.1, g p.2)).find? (fun p => p.1 == L) =
        (xs.find? (fun p => p.1 == L)).map (fun p => (p.1, g p.2)) := by
    intro xs g; induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.find?_cons]
      cases p.1 == L <;> simp [ih]
  rw [hfindMap _ (fun k => bridgeBase + k * stride), hfindMap _ (fun i => start + i)]
  cases ht : plan.targets.zipIdx.find? (fun q => q.1 == L) with
  | some pt =>
    obtain ⟨hpt1, hpt2⟩ := zipIdx_find?_eq_some hspec.tgtNodup ht
    have hnotP : L ∉ plan.preLabels := (hspec.tgtValid L (List.mem_of_getElem? hpt2)).2
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro hb; exact .inr ⟨pt.2, hpt2, hb.symm⟩
    · rintro (⟨i, hi, _⟩ | ⟨k, hk, hb⟩)
      · exact absurd (List.mem_of_getElem? hi) hnotP
      · have hfk := zipIdx_find?_of_getElem? hspec.tgtNodup hk
        rw [hfk, Option.some.injEq] at ht
        rw [hb, ← ht]
  | none =>
    simp only [Option.map_none]
    have hnotT : L ∉ plan.targets := by
      intro hmem
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hmem
      have := zipIdx_find?_of_getElem? hspec.tgtNodup hk
      rw [this] at ht; cases ht
    cases hp : plan.preLabels.zipIdx.find? (fun q => q.1 == L) with
    | some pp =>
      obtain ⟨hpp1, hpp2⟩ := zipIdx_find?_eq_some hspec.preNodup hp
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hb; exact .inl ⟨pp.2, hpp2, hb.symm⟩
      · rintro (⟨i, hi, hb⟩ | ⟨k, hk, _⟩)
        · have hfi := zipIdx_find?_of_getElem? hspec.preNodup hi
          rw [hfi, Option.some.injEq] at hp
          rw [hb, ← hp]
        · exact absurd (List.mem_of_getElem? hk) hnotT
    | none =>
      have hempty : (({} : NatMap Nat).get? L) = none := by
        rw [Std.TreeMap.get?_eq_getElem?]; rfl
      simp only [Option.map_none, hempty, reduceCtorEq, false_iff, not_or]
      refine ⟨fun ⟨i, hi, _⟩ => ?_, fun ⟨k, hk, _⟩ => hnotT (List.mem_of_getElem? hk)⟩
      have := zipIdx_find?_of_getElem? hspec.preNodup hi
      rw [this] at hp; cases hp

/-- Label `L`'s framed block, at `(ctxOf S.placed pl).labelBase + L`. -/
theorem block_at (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} (hf : S.p.funcs[k]? = some f)
    (hl : S.layouts[k]? = some l) {L : Nat} {b : Block Loc} (hb : f.blocks[L]? = some b) :
    ∃ pl blk, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      (ctxOf S.placed pl).block (framedPreOf pl L) b = .ok blk ∧
      S.st.program.blocks[(ctxOf S.placed pl).labelBase + L]? = some blk := by
  obtain ⟨pl, blks, hpl, hfunc, hfn, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, hcases⟩ := emitFunc_ok hemit
  have hz : f.blocks.toList.zipIdx[L]? = some (b, L) := by
    simp [List.getElem?_zipIdx, hb]
  rcases hcases with ⟨hsw, body, hbody, rfl⟩ | ⟨plan, preCode, framedCode, hsw, hpre, hfr, rfl⟩
  · obtain ⟨hlen, hget⟩ := mapM_ok hbody
    obtain ⟨blk, hblk, hok⟩ := hget L _ hz
    have hsh : shrinkOf pl = none := by simp [shrinkOf, hfunc, hlay, hfacts, hsw]
    have hctx : ctxOf S.placed pl =
        FnCtx.mk l f.facts.inArgs (pl.start + if FrameLayout.checked f.facts l then 1 else 0) f.blocks.size
          (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none := by
      simp [ctxOf, framedBaseOf, shiftOf, hsh, hfunc, hlay, hfacts, Stk.placed]
    refine ⟨pl, blk, hpl, hfunc, hfn, hlay, hfacts, ?_, ?_⟩
    · rw [hctx]
      have := mapError_ok.1 hok
      simp only [framedPreOf, hsh, Option.isNone_none, Bool.true_and, hlay]
      exact this
    · have hL : L < body.length := (List.getElem?_eq_some_iff.1 hblk).1
      have hj : (if FrameLayout.checked f.facts l then 1 else 0) + L <
          ((if FrameLayout.checked f.facts l then
            [stackCheck l (FnCtx.failBlock (FnCtx.mk l f.facts.inArgs (pl.start + 1) f.blocks.size
              (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none) 2) (UInt32.ofNat (pl.start + 1))] else []) ++
            body).length := by
        split <;> simp <;> omega
      have := hat _ hj
      rw [hctx]
      simp only [Nat.add_assoc] at this ⊢
      rw [this]
      split
      · simp [List.getElem?_cons_succ, hblk, Nat.add_comm]
      · simpa using hblk
  · obtain ⟨hlen, hget⟩ := mapM_ok hfr
    obtain ⟨blk, hblk, hok⟩ := hget L _ hz
    have hsh : shrinkOf pl = some plan := by simp [shrinkOf, hfunc, hlay, hfacts, hsw]
    have hpreLen : preCode.length = plan.preLabels.length := (mapM_ok hpre).1
    have hbrLen := bridges_length l (FrameLayout.checked f.facts l)
      ((FnCtx.mk l f.facts.inArgs (pl.start + plan.preLabels.length +
        plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1)) f.blocks.size
        (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none).failBlock 2)
      (pl.start + plan.preLabels.length)
      (pl.start + plan.preLabels.length +
        plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1))
      plan.targets
    have hfb : framedBaseOf pl = pl.start + plan.preLabels.length +
        plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1) := by
      simp [framedBaseOf, hsh, bridgeBaseOf, strideOf, hlay, hfacts]
    have hctx : ctxOf S.placed pl =
        FnCtx.mk l f.facts.inArgs (pl.start + plan.preLabels.length +
          plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1)) f.blocks.size
          (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none := by
      simp [ctxOf, hfb, hfunc, hlay, hfacts, Stk.placed]
    refine ⟨pl, blk, hpl, hfunc, hfn, hlay, hfacts, ?_, ?_⟩
    · rw [hctx]
      simp only [framedPreOf, hsh, Option.isNone_some, Bool.false_and, ↓reduceIte]
      exact mapError_ok.1 hok
    · have hL : L < framedCode.length := (List.getElem?_eq_some_iff.1 hblk).1
      let offset := plan.preLabels.length + plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1) + L
      have hj : offset < (preCode ++
          (plan.targets.zipIdx.map fun (t, k) =>
            emitBridge l (FrameLayout.checked f.facts l)
              ((FnCtx.mk l f.facts.inArgs (pl.start + plan.preLabels.length +
                plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1)) f.blocks.size
                (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none).failBlock 2)
              (pl.start + plan.preLabels.length + k * (if FrameLayout.checked f.facts l then 2 else 1))
              (pl.start + plan.preLabels.length +
                plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1)) t).flatten ++
          framedCode).length := by
        simp only [List.length_append, hpreLen, hbrLen]; omega
      have h1 := hat offset hj
      have hidx : (ctxOf S.placed pl).labelBase + L = pl.start + offset := by
        rw [hctx]; dsimp only [offset]; omega
      rw [hidx, h1, List.getElem?_append_right (by simp only [List.length_append, hpreLen, hbrLen]; omega)]
      have hsub : offset - (preCode ++
          (plan.targets.zipIdx.map fun (t, k) =>
            emitBridge l (FrameLayout.checked f.facts l)
              ((FnCtx.mk l f.facts.inArgs (pl.start + plan.preLabels.length +
                plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1)) f.blocks.size
                (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none).failBlock 2)
              (pl.start + plan.preLabels.length + k * (if FrameLayout.checked f.facts l then 2 else 1))
              (pl.start + plan.preLabels.length +
                plan.targets.length * (if FrameLayout.checked f.facts l then 2 else 1)) t).flatten).length = L := by
        simp only [List.length_append, hpreLen, hbrLen, offset]; omega
      rw [hsub]
      exact hblk

/-- A non-shrink-wrapped checked function's first block is its stack check. -/
theorem check_at (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} (hf : S.p.funcs[k]? = some f)
    (hl : S.layouts[k]? = some l) (hno : ShrinkPlan.compute f l f.facts = none)
    (hc : FrameLayout.checked f.facts l = true) :
    ∃ pl, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      S.st.program.blocks[pl.start]? = some (stackCheck l 1 (UInt32.ofNat (pl.start + 1))) := by
  obtain ⟨pl, blks, hpl, hfunc, -, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, hcases⟩ := emitFunc_ok hemit
  rcases hcases with ⟨-, body, -, rfl⟩ | ⟨plan, -, -, hsw, -⟩
  · refine ⟨pl, hpl, hfunc, hlay, hfacts, ?_⟩
    have := hat 0 (by simp [hc])
    rw [Nat.add_zero] at this
    rw [this]
    simp [hc, FnCtx.failBlock]
  · rw [hno] at hsw; cases hsw

/-- A shrink-wrapped function's `i`-th pre-prologue block, at `pl.start + i`. -/
theorem preBlock_at (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} (hf : S.p.funcs[k]? = some f)
    (hl : S.layouts[k]? = some l) {plan : ShrinkPlan} (hsw : ShrinkPlan.compute f l f.facts = some plan)
    {i : Nat} {L : Lir.Label} (hi : plan.preLabels[i]? = some L) {b : Block Loc} (hb : f.blocks[L]? = some b) :
    ∃ pl blk, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      (preCtxOf S.placed pl plan).block [] b = .ok blk ∧
      S.st.program.blocks[pl.start + i]? = some blk := by
  obtain ⟨pl, blks, hpl, hfunc, hfn, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, hcases⟩ := emitFunc_ok hemit
  rcases hcases with ⟨hno, -⟩ | ⟨plan', preCode, framedCode, hsw', hpre, -, rfl⟩
  · rw [hsw] at hno; cases hno
  · have e : plan' = plan := Option.some.inj (hsw'.symm.trans hsw)
    subst e
    obtain ⟨hlen, hget⟩ := mapM_ok hpre
    obtain ⟨blk, hblk, hok⟩ := hget i L hi
    simp only [hb] at hok
    have hctx : preCtxOf S.placed pl plan' =
        FnCtx.mk FrameLayout.empty 0 pl.start f.blocks.size (entriesOf (runPlaced S.p S.layouts S.reps)) 0
          (some (preTargetMap plan' pl.start (pl.start + plan'.preLabels.length)
            (if FrameLayout.checked f.facts l then 2 else 1))) := by
      simp [preCtxOf, bridgeBaseOf, strideOf, hfunc, hlay, hfacts, Stk.placed]
    refine ⟨pl, blk, hpl, hfunc, hfn, hlay, hfacts, ?_, ?_⟩
    · rw [hctx]; exact mapError_ok.1 hok
    · have hiLt : i < preCode.length := (List.getElem?_eq_some_iff.1 hblk).1
      have hj := hat i (by simp only [List.length_append]; omega)
      rw [hj, List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hiLt]
      exact hblk

/-- A shrink-wrapped function's `k`-th crossing bridge blocks, at `bridgeBaseOf pl plan + k * strideOf pl`. -/
theorem bridge_at (S : Stk) {fn : Lir.FunId} {f : Func Loc} {l : FrameLayout} (hf : S.p.funcs[fn]? = some f)
    (hl : S.layouts[fn]? = some l) {plan : ShrinkPlan} (hsw : ShrinkPlan.compute f l f.facts = some plan)
    {k : Nat} {t : Lir.Label} (hk : plan.targets[k]? = some t) :
    ∃ pl, S.placed[fn]? = some pl ∧ pl.func = f ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      let bAt := bridgeBaseOf pl plan + k * strideOf pl
      let fBase := (ctxOf S.placed pl).labelBase
      if FrameLayout.checked f.facts l then
        S.st.program.blocks[bAt]? = some (stackCheck l 1 (UInt32.ofNat (bAt + 1))) ∧
        S.st.program.blocks[bAt + 1]? =
          some { instructions := (prologue l).toArray, terminator := .jump (UInt32.ofNat (fBase + t)) }
      else
        S.st.program.blocks[bAt]? =
          some { instructions := (prologue l).toArray, terminator := .jump (UInt32.ofNat (fBase + t)) } := by
  obtain ⟨pl, blks, hpl, hfunc, -, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, hcases⟩ := emitFunc_ok hemit
  rcases hcases with ⟨hno, -⟩ | ⟨plan', preCode, framedCode, hsw', hpre, -, rfl⟩
  · rw [hsw] at hno; cases hno
  · have e : plan' = plan := Option.some.inj (hsw'.symm.trans hsw)
    subst e
    have hpreLen : preCode.length = plan'.preLabels.length := (mapM_ok hpre).1
    have hsh : shrinkOf pl = some plan' := by simp [shrinkOf, hfunc, hlay, hfacts, hsw']
    have hstr : strideOf pl = if FrameLayout.checked f.facts l then 2 else 1 := by
      simp [strideOf, hlay, hfacts]
    have hfb : (ctxOf S.placed pl).labelBase =
        pl.start + plan'.preLabels.length +
          plan'.targets.length * (if FrameLayout.checked f.facts l then 2 else 1) := by
      simp [ctxOf, framedBaseOf, hsh, bridgeBaseOf, hstr]
    let chk := FrameLayout.checked f.facts l
    let stride := if chk then 2 else 1
    let bBase := pl.start + plan'.preLabels.length
    let fBase := bBase + plan'.targets.length * stride
    let fail2 := (FnCtx.mk l f.facts.inArgs fBase f.blocks.size
      (entriesOf (runPlaced S.p S.layouts S.reps)) 0 none).failBlock 2
    have hfail2 : fail2 = 1 := by simp [fail2, FnCtx.failBlock]
    let brLists := plan'.targets.zipIdx.map fun (t, k) =>
      emitBridge l chk fail2 (bBase + k * stride) fBase t
    have hbrGet : brLists[k]? = some (emitBridge l chk fail2 (bBase + k * stride) fBase t) := by
      simp [brLists, List.getElem?_zipIdx, hk]
    have hbrSum : ((brLists.take k).map List.length).sum = k * stride := by
      have hkLt : k < plan'.targets.length := (List.getElem?_eq_some_iff.1 hk).1
      have hmap : (brLists.take k).map List.length = List.replicate k stride := by
        apply List.ext_getElem
        · simp [brLists]; omega
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_take, List.getElem_zipIdx, List.getElem_replicate, brLists]
          exact emitBridge_length ..
      rw [hmap, sum_replicate_nat]
    have hbrLen : brLists.flatten.length = plan'.targets.length * stride :=
      bridges_length l chk fail2 bBase fBase plan'.targets
    have hkLt : k < plan'.targets.length := (List.getElem?_eq_some_iff.1 hk).1
    have hbrAt : ∀ d, d < stride →
        S.st.program.blocks[bBase + k * stride + d]? =
          (emitBridge l chk fail2 (bBase + k * stride) fBase t)[d]? := by
      intro d hd
      have hpos : plan'.preLabels.length + k * stride + d <
          (preCode ++ brLists.flatten ++ framedCode).length := by
        simp only [List.length_append, hpreLen, hbrLen]
        have : k * stride + d < plan'.targets.length * stride := by
          have : (k + 1) * stride ≤ plan'.targets.length * stride := Nat.mul_le_mul_right stride hkLt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      have h1 := hat (plan'.preLabels.length + k * stride + d) hpos
      have heq : bBase + k * stride + d = pl.start + (plan'.preLabels.length + k * stride + d) := by
        dsimp only [bBase]; omega
      have hltPreBr : plan'.preLabels.length + k * stride + d < (preCode ++ brLists.flatten).length := by
        simp only [List.length_append, hpreLen, hbrLen]
        have : (k + 1) * stride ≤ plan'.targets.length * stride := Nat.mul_le_mul_right stride hkLt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [heq, h1, List.getElem?_append_left hltPreBr, List.getElem?_append_right (by omega)]
      have hsub : plan'.preLabels.length + k * stride + d - preCode.length = k * stride + d := by omega
      rw [hsub]
      have hflat := flatten_getElem? brLists k d _ hbrGet (by rw [emitBridge_length]; exact hd)
      rwa [hbrSum] at hflat
    refine ⟨pl, hpl, hfunc, hlay, hfacts, ?_⟩
    dsimp only
    rw [bridgeBaseOf, hstr, hfb]
    cases hchk : FrameLayout.checked f.facts l with
    | true =>
      have hs2 : stride = 2 := by simp [stride, chk, hchk]
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · have := hbrAt 0 (by omega)
        simp only [Nat.add_zero, emitBridge, chk, hchk, ↓reduceIte, hfail2, List.getElem?_cons_zero] at this
        simpa [bBase, stride, chk, hchk] using this
      · have := hbrAt 1 (by omega)
        simp only [emitBridge, chk, hchk, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero] at this
        simpa [bBase, fBase, stride, chk, hchk] using this
    | false =>
      have hs1 : stride = 1 := by simp [stride, chk, hchk]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := hbrAt 0 (by omega)
      simp only [Nat.add_zero, emitBridge, chk, hchk, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero] at this
      simpa [bBase, fBase, stride, chk, hchk] using this

/-- A function's first block and arity, as calls find them. -/
theorem entry_of (S : Stk) (g : Lir.FunId) :
    (entriesOf S.placed).get? g = (S.placed[g]?).map fun pl => (pl.start, pl.func.params.length) :=
  entries_get g


/-- What `FnCtx.block` emits: the prefix, each instruction's code, and the
terminator's code. -/
theorem block_ok {c : FnCtx} {pre : List Instr} {b : Block Loc} {blk : X86.Block} (h : c.block pre b = .ok blk) :
    b.params = [] ∧ ∃ (codes : List (List Instr)) (post : List Instr) (t : X86.Terminator),
      codes.length = b.body.size ∧
      (∀ (i : Nat) (x : Inst Loc), b.body[i]? = some x → ∃ code, codes[i]? = some code ∧ c.inst x = .ok code) ∧
      c.term b.term = .ok (post, t) ∧
      blk = { instructions := (pre ++ codes.flatten ++ post).toArray, terminator := t } := by
  unfold FnCtx.block at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i hp
    split at h
    · simp at h
    · rename_i codes hcodes
      split at h
      · simp at h
      · rename_i pt hterm
        simp only [Except.ok.injEq] at h
        obtain ⟨hlen, hget⟩ := mapM_ok hcodes
        refine ⟨by simpa using hp, codes, pt.1, pt.2, by simpa using hlen, fun i x hx => ?_,
          mapError_ok.1 hterm, h.symm⟩
        have hz : b.body.toList.zipIdx[i]? = some (x, i) := by
          simp [List.getElem?_zipIdx, hx]
        obtain ⟨code, hc, hok⟩ := hget i _ hz
        exact ⟨code, hc, mapError_ok.1 hok⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

end IxCC.Xv.Stacking.Proof

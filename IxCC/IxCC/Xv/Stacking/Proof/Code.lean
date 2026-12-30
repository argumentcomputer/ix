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

/-- The placed external leaf blob map. -/
def Stk.externMap (S : Stk) : Nat → Option (Nat × X86.ExternBlob) := runExternMap S.p S.layouts S.reps

/-- Number of header blocks before a placed function's label 0. -/
def shiftOf (pl : Placed) : Nat := headerBlocks pl.func pl.layout pl.facts

/-- The context Stacking emits a placed function with (without `externBlocks`). -/
def ctxOf (placed : List Placed) (pl : Placed) : FnCtx :=
  ⟨pl.layout, pl.facts.inArgs, pl.start + shiftOf pl, pl.func.blocks.size, entriesOf placed, 0, fun _ => none⟩

private theorem chainRows_externBlocks_indep (c : FnCtx) (m1 m2 : Nat → Option (Nat × X86.ExternBlob)) :
    ∀ bss, ({ c with externBlocks := m1 }).chainRows bss = ({ c with externBlocks := m2 }).chainRows bss
  | [] => rfl
  | (o, bs) :: rest => by
      simp only [FnCtx.chainRows, chainRows_externBlocks_indep c m1 m2 rest]
      rfl

/-- Changing `externBlocks` preserves `FnCtx.inst` on every non-`externCall` instruction. -/
theorem inst_externBlocks_indep {c : FnCtx} {m1 m2 : Nat → Option (Nat × X86.ExternBlob)} {x : Inst Loc}
    (hnot : ∀ id a r, x ≠ .externCall id a r) :
    ({ c with externBlocks := m1 }).inst x = ({ c with externBlocks := m2 }).inst x := by
  cases x with
  | externCall id a r => exact absurd rfl (hnot id a r)
  | chain parts =>
      simp only [FnCtx.inst]
      cases bindParts parts with
      | none => rfl
      | some bss =>
          dsimp only
          unfold FnCtx.chainCode
          rw [chainRows_externBlocks_indep c m1 m2 bss]
  | _ => rfl

/-- Changing `externBlocks` preserves `FnCtx.term`. -/
theorem term_externBlocks_indep {c : FnCtx} {m1 m2 : Nat → Option (Nat × X86.ExternBlob)} {t : Term Loc} :
    ({ c with externBlocks := m1 }).term t = ({ c with externBlocks := m2 }).term t := by
  cases t <;> rfl

/-- Label `L`'s block, at `labelBase + L`. -/
theorem block_at (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} (hf : S.p.funcs[k]? = some f)
    (hl : S.layouts[k]? = some l) {L : Nat} {b : Block Loc} (hb : f.blocks[L]? = some b) :
    ∃ pl blk, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      ({ ctxOf S.placed pl with externBlocks := S.externMap }).block (if L = 0 then prologue l else []) b = .ok blk ∧
      S.st.program.blocks[(ctxOf S.placed pl).labelBase + L]? = some blk := by
  obtain ⟨pl, blks, hpl, hfunc, hfn, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, header, body, hhead, hbody, rfl⟩ := emitFunc_ok hemit
  have hhlen := emitHeader_length hhead
  obtain ⟨hlen, hget⟩ := mapM_ok hbody
  have hz : f.blocks.toList.zipIdx[L]? = some (b, L) := by
    simp [List.getElem?_zipIdx, hb]
  obtain ⟨blk, hblk, hok⟩ := hget L _ hz
  have hctx : { ctxOf S.placed pl with externBlocks := S.externMap } =
      FnCtx.mk l f.facts.inArgs (pl.start + headerBlocks f l f.facts) f.blocks.size
        (entriesOf (runPlaced S.p S.layouts S.reps)) 0 (runExternMap S.p S.layouts S.reps) := by
    simp [ctxOf, shiftOf, hfunc, hlay, hfacts, Stk.placed, Stk.externMap]
  have hbase : (ctxOf S.placed pl).labelBase = pl.start + headerBlocks f l f.facts := by
    simp [ctxOf, shiftOf, hfunc, hlay, hfacts]
  refine ⟨pl, blk, hpl, hfunc, hfn, hlay, hfacts, ?_, ?_⟩
  · rw [hctx]
    have := mapError_ok.1 hok
    by_cases h0 : L = 0
    · subst h0; simpa using this
    · simpa [h0] using this
  · have hL : L < body.length := (List.getElem?_eq_some_iff.1 hblk).1
    have hj : headerBlocks f l f.facts + L < (header ++ body).length := by
      simp [hhlen]; omega
    have := hat _ hj
    rw [hbase]
    simp only [Nat.add_assoc] at this ⊢
    rw [this, List.getElem?_append_right (by omega), hhlen, Nat.add_sub_cancel_left]
    exact hblk

/-- A non-shrink-wrapped checked function's first block is its stack check. -/
theorem check_at (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} (hf : S.p.funcs[k]? = some f)
    (hl : S.layouts[k]? = some l) (hc : FrameLayout.checked f.facts l = true)
    (hsw : shrinkWrap? f l f.facts = none) :
    ∃ pl, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      S.st.program.blocks[pl.start]? = some (stackCheck l 1 (UInt32.ofNat (pl.start + 1))) := by
  obtain ⟨pl, blks, hpl, hfunc, -, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, header, body, hhead, -, rfl⟩ := emitFunc_ok hemit
  simp only [emitHeader, hsw, hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hhead
  subst hhead
  refine ⟨pl, hpl, hfunc, hlay, hfacts, ?_⟩
  have := hat 0 (by simp)
  rw [Nat.add_zero] at this
  rw [this]
  rfl

/-- Unframed entry context of a shrink-wrapped function at `pl.start`. -/
def swCtxOf (placed : List Placed) (pl : Placed) : FnCtx :=
  ⟨emptyLayout, 0, pl.start, shiftOf pl, entriesOf placed, 0, fun _ => none⟩

private theorem sw_header_parts (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} {sw : ShrinkWrap}
    (hf : S.p.funcs[k]? = some f) (hl : S.layouts[k]? = some l)
    (hsw : shrinkWrap? f l f.facts = some sw) :
    ∃ pl pfxBlks fastBlks body,
      S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧ pl.facts = f.facts ∧
      sw.pfx.mapM (fun lbl => do
        let some b := f.blocks[lbl]? | throw "shrink-wrap: missing prefix block"
        (({ swCtxOf S.placed pl with externBlocks := S.externMap }).block [] (swEntryBlock b sw)).mapError (fun e => "shrink-wrap entry: " ++ e)) = .ok pfxBlks ∧
      sw.fastRets.mapM (fun lbl => do
        let some b := f.blocks[lbl]? | throw "shrink-wrap fast: missing fast block"
        (({ swCtxOf S.placed pl with externBlocks := S.externMap }).block [] b).mapError (fun e => "shrink-wrap fast: " ++ e)) = .ok fastBlks ∧
      ∀ j < (pfxBlks ++ fastBlks ++
          (sw.slows.zipIdx.map fun x =>
            emitSlowTrampoline l sw.checked 1
              (pl.start + sw.pfx.length + sw.fastRets.length + x.2 * sw.slowStride)
              ((ctxOf S.placed pl).labelBase + x.1)).flatten ++ body).length,
        S.st.program.blocks[pl.start + j]? =
          (pfxBlks ++ fastBlks ++
            (sw.slows.zipIdx.map fun x =>
              emitSlowTrampoline l sw.checked 1
                (pl.start + sw.pfx.length + sw.fastRets.length + x.2 * sw.slowStride)
                ((ctxOf S.placed pl).labelBase + x.1)).flatten ++ body)[j]? := by
  obtain ⟨pl, blks, hpl, hfunc, hfn, hlay, hfacts, hemit, hat⟩ := func_at S.ok hf hl
  obtain ⟨-, -, -, header, body, hhead, -, rfl⟩ := emitFunc_ok hemit
  unfold emitHeader at hhead
  simp only [hsw, bind, Except.bind, pure, Except.pure] at hhead
  obtain ⟨pfxBlks, hpfx, h1⟩ := bind_ok.1 hhead
  obtain ⟨fastBlks, hfast, h2⟩ := bind_ok.1 h1
  cases h2
  have hctxBase : (ctxOf S.placed pl).labelBase = pl.start + headerBlocks f l f.facts := by
    simp [ctxOf, shiftOf, hfunc, hlay, hfacts]
  have hswCtx : { swCtxOf S.placed pl with externBlocks := S.externMap } =
      FnCtx.mk emptyLayout 0 pl.start (headerBlocks f l f.facts)
        (entriesOf (runPlaced S.p S.layouts S.reps)) 0 (runExternMap S.p S.layouts S.reps) := by
    simp [swCtxOf, shiftOf, hfunc, hlay, hfacts, Stk.placed, Stk.externMap]
  refine ⟨pl, pfxBlks, fastBlks, body, hpl, hfunc, hfn, hlay, hfacts, ?_, ?_, ?_⟩
  · rw [hswCtx]; exact hpfx
  · rw [hswCtx]; exact hfast
  · intro j hj
    rw [hctxBase] at hj ⊢
    simpa [List.append_assoc] using hat j (by simpa [List.append_assoc] using hj)

/-- Prefix block `i` (`sw.pfx[i]? = some lbl`) placed at `pl.start + i`. -/
theorem sw_at_pfx (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} {sw : ShrinkWrap}
    (hf : S.p.funcs[k]? = some f) (hl : S.layouts[k]? = some l)
    (hsw : shrinkWrap? f l f.facts = some sw) {i : Nat} {lbl : Lir.Label} (hi : sw.pfx[i]? = some lbl) :
    ∃ pl b blk, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧
      pl.facts = f.facts ∧ f.blocks[lbl]? = some b ∧
      ({ swCtxOf S.placed pl with externBlocks := S.externMap }).block [] (swEntryBlock b sw) = .ok blk ∧
      S.st.program.blocks[pl.start + i]? = some blk := by
  obtain ⟨pl, pfxBlks, fastBlks, body, hpl, hfunc, hfn, hlay, hfacts, hpfx, -, hat⟩ :=
    sw_header_parts S hf hl hsw
  obtain ⟨hlenP, hgetP⟩ := mapM_ok hpfx
  obtain ⟨blk, hblk, hok⟩ := hgetP i lbl hi
  cases hb : f.blocks[lbl]? with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hok
  | some b =>
      simp only [hb] at hok
      have hiLt : i < pfxBlks.length := (List.getElem?_eq_some_iff.1 hblk).1
      have hfound := hat i (by simp only [List.length_append]; omega)
      rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_left hiLt, hblk] at hfound
      exact ⟨pl, b, blk, hpl, hfunc, hfn, hlay, hfacts, rfl, mapError_ok.1 hok, hfound⟩

/-- Fast-return block `j` (`sw.fastRets[j]? = some lbl`) placed at `pl.start + sw.pfx.length + j`. -/
theorem sw_at_fast (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} {sw : ShrinkWrap}
    (hf : S.p.funcs[k]? = some f) (hl : S.layouts[k]? = some l)
    (hsw : shrinkWrap? f l f.facts = some sw) {j : Nat} {lbl : Lir.Label} (hj : sw.fastRets[j]? = some lbl) :
    ∃ pl b blk, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧
      pl.facts = f.facts ∧ f.blocks[lbl]? = some b ∧
      ({ swCtxOf S.placed pl with externBlocks := S.externMap }).block [] b = .ok blk ∧
      S.st.program.blocks[pl.start + sw.pfx.length + j]? = some blk := by
  obtain ⟨pl, pfxBlks, fastBlks, body, hpl, hfunc, hfn, hlay, hfacts, hpfx, hfast, hat⟩ :=
    sw_header_parts S hf hl hsw
  have hlenP := (mapM_ok hpfx).1
  obtain ⟨hlenF, hgetF⟩ := mapM_ok hfast
  obtain ⟨blk, hblk, hok⟩ := hgetF j lbl hj
  cases hb : f.blocks[lbl]? with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hok
  | some b =>
      simp only [hb] at hok
      have hjLt : j < fastBlks.length := (List.getElem?_eq_some_iff.1 hblk).1
      have hfound := hat (sw.pfx.length + j) (by simp only [List.length_append]; omega)
      rw [Nat.add_assoc, ← hlenP] at hfound
      rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_left (by simp only [List.length_append]; omega),
          List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, hblk] at hfound
      refine ⟨pl, b, blk, hpl, hfunc, hfn, hlay, hfacts, rfl, mapError_ok.1 hok, ?_⟩
      simpa [hlenP, Nat.add_assoc] using hfound

/-- Slow trampoline `idx` (`sw.slows[idx]? = some lbl`) placed at
`pl.start + sw.pfx.length + sw.fastRets.length + idx * sw.slowStride`. -/
theorem sw_at_slow (S : Stk) {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} {sw : ShrinkWrap}
    (hf : S.p.funcs[k]? = some f) (hl : S.layouts[k]? = some l)
    (hsw : shrinkWrap? f l f.facts = some sw) {idx : Nat} {lbl : Lir.Label} (hidx : sw.slows[idx]? = some lbl) :
    ∃ pl, S.placed[k]? = some pl ∧ pl.func = f ∧ pl.fn = k ∧ pl.layout = l ∧
      pl.facts = f.facts ∧
      let slowStart := pl.start + sw.pfx.length + sw.fastRets.length + idx * sw.slowStride
      (if sw.checked then
        S.st.program.blocks[slowStart]? = some (stackCheck l 1 (UInt32.ofNat (slowStart + 1))) ∧
        S.st.program.blocks[slowStart + 1]? =
          some { instructions := (prologue l).toArray,
                 terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + lbl)) }
      else
        S.st.program.blocks[slowStart]? =
          some { instructions := (prologue l).toArray,
                 terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + lbl)) }) := by
  obtain ⟨pl, pfxBlks, fastBlks, body, hpl, hfunc, hfn, hlay, hfacts, hpfx, hfast, hat⟩ :=
    sw_header_parts S hf hl hsw
  have hlenP := (mapM_ok hpfx).1
  have hlenF := (mapM_ok hfast).1
  let slowStart := pl.start + sw.pfx.length + sw.fastRets.length + idx * sw.slowStride
  let slowList := sw.slows.zipIdx.map fun x =>
    emitSlowTrampoline l sw.checked 1
      (pl.start + sw.pfx.length + sw.fastRets.length + x.2 * sw.slowStride)
      ((ctxOf S.placed pl).labelBase + x.1)
  have hallLen : ∀ z ∈ slowList, z.length = sw.slowStride := by
    intro z hz
    obtain ⟨⟨lbl', k'⟩, _, rfl⟩ := List.mem_map.1 hz
    exact emitSlowTrampoline_length l sw.checked _ _ _
  have hlenS : slowList.flatten.length = sw.slows.length * sw.slowStride := by
    rw [flatten_const_length slowList hallLen]; simp [slowList]
  have hlenS' : (sw.slows.zipIdx.map fun x =>
    emitSlowTrampoline l sw.checked 1
      (pl.start + sw.pfx.length + sw.fastRets.length + x.2 * sw.slowStride)
      ((ctxOf S.placed pl).labelBase + x.1)).flatten.length = sw.slows.length * sw.slowStride := hlenS
  have hidxLt : idx < sw.slows.length := (List.getElem?_eq_some_iff.1 hidx).1
  have hgetSL : slowList[idx]? =
      some (emitSlowTrampoline l sw.checked 1 slowStart ((ctxOf S.placed pl).labelBase + lbl)) := by
    simp [slowList, List.getElem?_map, List.getElem?_zipIdx, hidx, slowStart]
  have hgetSlow : ∀ off < sw.slowStride,
      S.st.program.blocks[slowStart + off]? =
        (emitSlowTrampoline l sw.checked 1 slowStart ((ctxOf S.placed pl).labelBase + lbl))[off]? := by
    intro off hoff
    have hposLt : idx * sw.slowStride + off < sw.slows.length * sw.slowStride := by
      have : (idx + 1) * sw.slowStride ≤ sw.slows.length * sw.slowStride := Nat.mul_le_mul_right _ hidxLt
      rw [Nat.succ_mul] at this; omega
    have hfound := hat (sw.pfx.length + sw.fastRets.length + (idx * sw.slowStride + off))
      (by simp only [List.length_append, hlenP, hlenF, hlenS']; omega)
    rw [List.getElem?_append_left (by simp only [List.length_append, hlenP, hlenF, hlenS']; omega),
        List.getElem?_append_right (by simp only [List.length_append, hlenP, hlenF]; omega)] at hfound
    have hsub : sw.pfx.length + sw.fastRets.length + (idx * sw.slowStride + off) -
        (pfxBlks ++ fastBlks).length = idx * sw.slowStride + off := by
      simp only [List.length_append, hlenP, hlenF]; omega
    rw [hsub, flatten_const_get slowList idx off _ hallLen hgetSL hoff] at hfound
    have heqPos : pl.start + (sw.pfx.length + sw.fastRets.length + (idx * sw.slowStride + off)) =
        slowStart + off := by simp [slowStart]; omega
    rw [heqPos] at hfound
    exact hfound
  refine ⟨pl, hpl, hfunc, hfn, hlay, hfacts, ?_⟩
  cases hc : sw.checked with
  | true =>
      have hst : sw.slowStride = 2 := by simp [ShrinkWrap.slowStride, hc]
      simp only [↓reduceIte]
      have h0 := hgetSlow 0 (by omega)
      have h1 := hgetSlow 1 (by omega)
      simp only [Nat.add_zero, emitSlowTrampoline, hc, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
      exact ⟨h0, h1⟩
  | false =>
      have hst : sw.slowStride = 1 := by simp [ShrinkWrap.slowStride, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := hgetSlow 0 (by omega)
      simp only [Nat.add_zero, emitSlowTrampoline, hc, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_cons_zero] at h0
      exact h0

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

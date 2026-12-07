import IxCC.Cfg.Rc.StaticFree
import IxCC.Cfg.Rc.Proof.Prune

/-! # Semantic Preservation of Boxed-Array Count-Free Static-Free Passes (`ArrStaticFree.lean`)

Proves exact `Lir.eval` semantic preservation for the boxed-array `freeDeepArr` LIR passes:
1. `StaticFree.inlineArrProgram_sim` / `StaticFree.inlineArrProgram_sim_clock`: inlining
   `l.freeDeepArrWrapper` sites in source functions (`f < l.sourceCount`) into a 2-block `tnz`
   fast path + direct `call [] l.freeDeepArrProc [.v x]` preserves exact `Lir.eval` execution
   with identical register environments (zero fresh temporaries, zero heap invariant).
2. `StaticFree.pruneDeadArrStaticFree_eval_eq`: replacing uncalled procedures in
   `[l.arrStaticFreeBase, l.arrStaticFreeBase + 2)` with 1-block `.trap` stubs preserves exact
   0-charge `Lir.eval` equality. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.StaticFree

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (relabelEdge relabelTerm reaches_of_star_reuse)

/-! ## Section 1: Runtime precondition & basic lookup lemmas -/

structure ArrStaticFreeRuntime (l : Layout) (p : Lir.Program) : Prop where
  freeDeepArrProc : p.funcs[l.freeDeepArrProc]? = some Rt.Rc.Gen.freeDeepArr
  freeDeepArrWrap : p.funcs[l.freeDeepArrWrapper]? = some (freeDeepArrWrapperFunc l.freeDeepArrProc)

private theorem freeDeepArr_params : Rt.Rc.Gen.freeDeepArr.params = [0] := rfl
private theorem freeDeepArr_blk0 : Rt.Rc.Gen.freeDeepArr.blocks[0]? =
    some ({ term := .jump ⟨1, [.v 0, .imm 0]⟩ } : Lir.Block) := rfl
private theorem freeDeepArr_blk1 : Rt.Rc.Gen.freeDeepArr.blocks[1]? =
    some ({ params := [1, 2], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨3, [.v 2]⟩ ⟨2, []⟩ } : Lir.Block) := rfl
private theorem freeDeepArr_blk3 : Rt.Rc.Gen.freeDeepArr.blocks[3]? =
    some ({ params := [8], term := .br .eq .w64 (.v 8) (.imm 0) ⟨7, []⟩ ⟨4, []⟩ } : Lir.Block) := rfl
private theorem freeDeepArr_blk7 : Rt.Rc.Gen.freeDeepArr.blocks[7]? =
    some ({ term := .ret [] } : Lir.Block) := rfl

theorem inlineArrProgram_main (l : Layout) (p : Lir.Program) :
    (inlineArrProgram l p).main = p.main := rfl

@[simp] theorem inlineArrProgram_funcs_size (l : Layout) (p : Lir.Program) :
    (inlineArrProgram l p).funcs.size = p.funcs.size := by
  simp [inlineArrProgram]

theorem inlineArrProgram_get_lt (l : Layout) (p : Lir.Program) {f : Nat} (hlt : f < l.sourceCount) :
    (inlineArrProgram l p).funcs[f]? = (p.funcs[f]?).map (inlineArrFunc l) := by
  simp only [inlineArrProgram, Array.getElem?_mapIdx]
  cases p.funcs[f]? with
  | none => simp
  | some F => simp [hlt]

theorem inlineArrProgram_get_ge (l : Layout) (p : Lir.Program) {f : Nat} (hge : l.sourceCount ≤ f) :
    (inlineArrProgram l p).funcs[f]? = p.funcs[f]? := by
  simp only [inlineArrProgram, Array.getElem?_mapIdx]
  cases p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hge]

theorem inlineArrProgram_push (l : Layout) (p : Lir.Program) (fn : Lir.Func)
    (hsrc : l.sourceCount ≤ p.funcs.size) :
    inlineArrProgram l { p with funcs := p.funcs.push fn } =
      { inlineArrProgram l p with funcs := (inlineArrProgram l p).funcs.push fn } := by
  simp [inlineArrProgram, Array.mapIdx_push, Nat.not_lt.mpr hsrc]

theorem inlineArrFunc_params (l : Layout) (F : Lir.Func) :
    (inlineArrFunc l F).params = F.params := rfl
theorem inlineArrFunc_results (l : Layout) (F : Lir.Func) :
    (inlineArrFunc l F).results = F.results := rfl
theorem inlineArrFunc_conv (l : Layout) (F : Lir.Func) :
    (inlineArrFunc l F).conv = F.conv := rfl

theorem classifyArr_eq_some {l : Layout} {s : Lir.Stmt} {dst x : Lir.VReg}
    (h : classifyArr l s = some (.freeDeepArr dst x)) :
    s = .call [dst] l.freeDeepArrWrapper [.v x] := by
  unfold classifyArr at h
  cases s with
  | assign _ _ | limb _ _ _ | store _ _ _ => cases h
  | call rs f as =>
    cases rs with
    | nil => cases h
    | cons d rs' =>
      cases rs' with
      | cons _ _ => cases h
      | nil =>
        cases as with
        | nil => cases h
        | cons a1 as1 =>
          cases a1 with
          | imm _ => cases h
          | v x' =>
            cases as1 with
            | cons _ _ => cases h
            | nil =>
              by_cases hf : (f == l.freeDeepArrWrapper) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq, ArrSfSite.freeDeepArr.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [beq_iff_eq.mp hf]
              · simp [hf] at h

/-! ## Section 2: Label arithmetic and block-expansion structure -/

theorem arrNewLabel_zero (l : Layout) (F : Lir.Func) : arrNewLabel l F 0 = 0 := by
  simp [arrNewLabel]

theorem arrNewLabel_succ (l : Layout) (F : Lir.Func) {i : Nat} {b : Lir.Block}
    (hb : F.blocks[i]? = some b) :
    arrNewLabel l F (i + 1) = arrNewLabel l F i + 1 + arrBlockExtra l b := by
  have hi : i < F.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hbi : F.blocks.toList[i] = b := by
    have := Array.getElem?_eq_some_iff.mp hb
    simpa [Array.getElem_toList] using this.2
  have hlt : i < (F.blocks.toList.map (arrBlockExtra l)).length := by simpa using hi
  simp only [arrNewLabel, List.take_add_one, List.getElem?_eq_getElem hlt, List.getElem_map,
    hbi, Option.toList_some, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem arrNewLabel_mono (l : Layout) (F : Lir.Func) {i j : Nat} (hle : i ≤ j) :
    arrNewLabel l F i ≤ arrNewLabel l F j := by
  have hpref : ((F.blocks.toList.map (arrBlockExtra l)).take i).sum ≤
      ((F.blocks.toList.map (arrBlockExtra l)).take j).sum := by
    induction hle with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      rw [List.take_add_one, List.sum_append]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  simp only [arrNewLabel]; omega

theorem expandArrStmts_length (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (stmts : List Lir.Stmt) (cur : Lir.Label)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    (expandArrStmts l rel term cold stmts cur params acc).length = 1 + arrStmtsExtra l stmts := by
  induction stmts generalizing cur params acc with
  | nil => simp [expandArrStmts, arrStmtsExtra]
  | cons s rest ih =>
    simp only [expandArrStmts, arrStmtsExtra, arrStmtExtra, stepArrSingle]
    cases hc : classifyArr l s with
    | none =>
      simp only [List.nil_append]
      rw [ih]; omega
    | some site =>
      cases site with
      | freeDeepArr dst x =>
        simp only [arrSiteExtra, List.cons_append, List.nil_append, List.length_cons]
        rw [ih]; omega

theorem expandArrBlock_length (l : Layout) (rel : Lir.Label → Lir.Label) (cur : Lir.Label)
    (b : Lir.Block) :
    (expandArrBlock l rel cur b).length = 1 + arrBlockExtra l b :=
  expandArrStmts_length l rel b.term b.cold b.body.toList cur b.params []

theorem expandArrBlocks_length (l : Layout) (rel : Lir.Label → Lir.Label)
    (bs : List Lir.Block) (cur : Lir.Label) :
    (expandArrBlocks l rel bs cur).length = bs.length + (bs.map (arrBlockExtra l)).sum := by
  induction bs generalizing cur with
  | nil => simp [expandArrBlocks]
  | cons b bs ih =>
    simp only [expandArrBlocks, List.length_append, expandArrBlock_length, ih,
      List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem inlineArrFunc_blocks_size (l : Layout) (F : Lir.Func) :
    (inlineArrFunc l F).blocks.size =
      F.blocks.size + (F.blocks.toList.map (arrBlockExtra l)).sum := by
  simp [inlineArrFunc, expandArrBlocks_length]

theorem expandArrBlocks_getElem?_block (l : Layout) (rel : Lir.Label → Lir.Label)
    (bs : List Lir.Block) (cur i : Nat) (b : Lir.Block) (hb : bs[i]? = some b)
    (off : Nat) (hoff : off < 1 + arrBlockExtra l b) :
    (expandArrBlocks l rel bs cur)[i + ((bs.map (arrBlockExtra l)).take i).sum + off]? =
      (expandArrBlock l rel (cur + i + ((bs.map (arrBlockExtra l)).take i).sum) b)[off]? := by
  induction bs generalizing cur i with
  | nil => cases hb
  | cons b0 rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.take_zero, List.sum_nil, Nat.add_zero, Nat.zero_add, expandArrBlocks]
      rw [List.getElem?_append_left (by rw [expandArrBlock_length]; exact hoff)]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hb
      simp only [expandArrBlocks, List.map_cons, List.take_succ_cons, List.sum_cons]
      have hlen : (expandArrBlock l rel cur b0).length = 1 + arrBlockExtra l b0 :=
        expandArrBlock_length l rel cur b0
      have hge : (expandArrBlock l rel cur b0).length ≤
          i' + 1 + (arrBlockExtra l b0 + ((rest.map (arrBlockExtra l)).take i').sum) + off := by
        rw [hlen]; omega
      rw [List.getElem?_append_right hge]
      have hsub : i' + 1 + (arrBlockExtra l b0 + ((rest.map (arrBlockExtra l)).take i').sum) + off -
          (expandArrBlock l rel cur b0).length =
          i' + ((rest.map (arrBlockExtra l)).take i').sum + off := by
        rw [hlen]; omega
      rw [hsub, ih (cur + 1 + arrBlockExtra l b0) i' hb]
      have hcur : cur + 1 + arrBlockExtra l b0 + i' + ((rest.map (arrBlockExtra l)).take i').sum =
          cur + (i' + 1) + (arrBlockExtra l b0 + ((rest.map (arrBlockExtra l)).take i').sum) := by
        omega
      rw [hcur]

theorem inlineArrFunc_getElem?_block (l : Layout) (F : Lir.Func) {i : Nat} {b : Lir.Block}
    (hb : F.blocks[i]? = some b) {off : Nat} (hoff : off < 1 + arrBlockExtra l b) :
    (inlineArrFunc l F).blocks[arrNewLabel l F i + off]? =
      (expandArrBlock l (arrNewLabel l F) (arrNewLabel l F i) b)[off]? := by
  have hb' : F.blocks.toList[i]? = some b := by simpa [Array.getElem?_toList] using hb
  have h := expandArrBlocks_getElem?_block l (arrNewLabel l F) F.blocks.toList 0 i b hb' off hoff
  simp only [Nat.zero_add] at h
  simpa [inlineArrFunc, arrNewLabel] using h

theorem arrNewLabel_bound_of_block (l : Layout) (F : Lir.Func) {i : Nat} {b : Lir.Block}
    (hb : F.blocks[i]? = some b) {off : Nat} (hoff : off ≤ arrBlockExtra l b) :
    arrNewLabel l F i + off < arrNewLabel l F (i + 1) := by
  rw [arrNewLabel_succ l F hb]; omega

/-! ## Section 3: Chunk-position invariant for `expandArrStmts` -/

structure ArrChunkPos (l : Layout) (F : Lir.Func) (rawLbl : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat) : Prop where
  rawBlk : F.blocks[rawLbl]? = some B
  posLe : rawPos ≤ B.body.size
  chunk : ∃ (params : List Lir.VReg) (acc : List Lir.Stmt) (off : Nat),
    inLbl = arrNewLabel l F rawLbl + off ∧
    inPos = acc.length ∧
    off + arrStmtsExtra l (B.body.toList.drop rawPos) = arrBlockExtra l B ∧
    ∀ (k : Nat), k < 1 + arrStmtsExtra l (B.body.toList.drop rawPos) →
      (inlineArrFunc l F).blocks[inLbl + k]? =
        (expandArrStmts l (arrNewLabel l F) B.term B.cold (B.body.toList.drop rawPos) inLbl params acc)[k]?

theorem arrChunkPos_entry (l : Layout) (F : Lir.Func) {lbl : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[lbl]? = some B) :
    ArrChunkPos l F lbl B 0 (arrNewLabel l F lbl) 0 where
  rawBlk := hB
  posLe := Nat.zero_le _
  chunk := ⟨B.params, [], 0, by simp, rfl, by simp [arrBlockExtra], fun k hk => by
    simp only [List.drop_zero] at hk ⊢
    exact inlineArrFunc_getElem?_block l F hB (by simpa [arrBlockExtra] using hk)⟩

private theorem expandArrStmts_head_block (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) (cur : Lir.Label)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    ∃ hd, (expandArrStmts l rel term cold stmts cur params acc)[0]? = some hd ∧
      hd.params = params ∧
      (∀ (i : Nat), i < acc.length → hd.body[i]? = acc.reverse[i]?) ∧
      (stmts = [] → hd.body.size = acc.length ∧ hd.term = relabelTerm rel term) ∧
      (∀ s rest, stmts = s :: rest → classifyArr l s = none →
        acc.length < hd.body.size ∧ hd.body[acc.length]? = some s) ∧
      (∀ s rest dst x, stmts = s :: rest → classifyArr l s = some (.freeDeepArr dst x) →
        hd.body.size = acc.length ∧
        hd.term = .br .tnz .w64 (.v x) (.imm 1) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩) := by
  induction stmts generalizing cur params acc with
  | nil =>
    refine ⟨{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold },
      by simp [expandArrStmts], rfl, (fun i _ => by simp),
      (fun _ => ⟨by simp, rfl⟩),
      (fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | cons s rest ih =>
    cases hc : classifyArr l s with
    | none =>
      obtain ⟨hd, h0, hpar, hpref, _, _, _⟩ := ih cur params (s :: acc)
      have h0' : (expandArrStmts l rel term cold (s :: rest) cur params acc)[0]? = some hd := by
        simpa [expandArrStmts, stepArrSingle, hc] using h0
      refine ⟨hd, h0', hpar, ?_, (fun h => by cases h), ?_, ?_⟩
      · intro i hi
        have hi' : i < (s :: acc).length := by simp; omega
        have hp := hpref i hi'
        simp only [List.reverse_cons] at hp
        rw [List.getElem?_append_left (by simp; omega)] at hp
        exact hp
      · intro s' rest' heq _
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        have hp := hpref acc.length (by simp)
        simp only [List.reverse_cons] at hp
        rw [List.getElem?_append_right (by simp)] at hp
        simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero] at hp
        exact ⟨(Array.getElem?_eq_some_iff.mp hp).1, hp⟩
      · intro s' rest' _ _ heq hc'
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        rw [hc] at hc'; cases hc'
    | some site =>
      cases site with
      | freeDeepArr dst x =>
        let hd : Lir.Block := {
          params := params
          body := acc.reverse.toArray
          term := .br .tnz .w64 (.v x) (.imm 1) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩
          cold := cold }
        refine ⟨hd, by simp [expandArrStmts, stepArrSingle, hc, hd], rfl,
          (fun i _ => by simp [hd]),
          (fun h => by cases h),
          (fun s' rest' heq hc' => by
            obtain ⟨rfl, rfl⟩ := List.cons.inj heq; rw [hc] at hc'; cases hc'),
          (fun s' rest' dst' x' heq hc' => by
            obtain ⟨rfl, rfl⟩ := List.cons.inj heq
            rw [hc] at hc'; cases hc'
            exact ⟨by simp [hd], rfl⟩)⟩

theorem arrChunkPos_block_params {l : Layout} {F : Lir.Func} {rawLbl : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[rawLbl]? = some B) :
    ∃ hd, (inlineArrFunc l F).blocks[arrNewLabel l F rawLbl]? = some hd ∧ hd.params = B.params := by
  have h0 := inlineArrFunc_getElem?_block l F hB (off := 0) (by omega)
  simp only [Nat.add_zero] at h0
  obtain ⟨hd, hhd, hpar, _, _, _, _⟩ :=
    expandArrStmts_head_block l (arrNewLabel l F) B.term B.cold B.body.toList (arrNewLabel l F rawLbl) B.params []
  exact ⟨hd, by rw [h0]; exact hhd, hpar⟩

theorem arrChunkPos_step_none {l : Layout} {F : Lir.Func} {rawLbl : Lir.Label} {B : Lir.Block}
    {rawPos : Nat} {inLbl : Lir.Label} {inPos : Nat}
    (hcp : ArrChunkPos l F rawLbl B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hnone : classifyArr l (B.body[rawPos]'hlt) = none) :
    ∃ inBlk, (inlineArrFunc l F).blocks[inLbl]? = some inBlk ∧
      ∃ (hinLt : inPos < inBlk.body.size), inBlk.body[inPos]'hinLt = B.body[rawPos]'hlt ∧
      ArrChunkPos l F rawLbl B (rawPos + 1) inLbl (inPos + 1) := by
  obtain ⟨params, acc, off, hinLbl, hinPos, hoff, hblks⟩ := hcp.chunk
  have hdrop : B.body.toList.drop rawPos = B.body[rawPos] :: B.body.toList.drop (rawPos + 1) := by
    have hlt' : rawPos < B.body.toList.length := by simpa using hlt
    rw [List.drop_eq_getElem_cons hlt']; rfl
  have h0 := hblks 0 (by omega)
  simp only [Nat.add_zero] at h0
  obtain ⟨hd, hhd, _, _, _, hstep, _⟩ :=
    expandArrStmts_head_block l (arrNewLabel l F) B.term B.cold (B.body.toList.drop rawPos) inLbl params acc
  obtain ⟨hposLt, hstmt⟩ := hstep B.body[rawPos] (B.body.toList.drop (rawPos + 1)) hdrop hnone
  refine ⟨hd, h0.trans hhd, hinPos ▸ hposLt, ?_, ?_⟩
  · have := hinPos ▸ hstmt
    rw [Array.getElem?_eq_getElem (hinPos ▸ hposLt), Option.some.injEq] at this
    exact this
  · refine ⟨hcp.rawBlk, by omega, params, B.body[rawPos] :: acc, off, hinLbl, by simp [hinPos], ?_, ?_⟩
    · rw [hdrop] at hoff; simpa [arrStmtsExtra, arrStmtExtra, hnone] using hoff
    · intro k hk
      have hbl := hblks k (by rw [hdrop]; simpa [arrStmtsExtra, arrStmtExtra, hnone] using hk)
      rw [hdrop] at hbl
      simpa [expandArrStmts, stepArrSingle, hnone] using hbl

theorem arrChunkPos_end {l : Layout} {F : Lir.Func} {rawLbl : Lir.Label} {B : Lir.Block}
    {inLbl : Lir.Label} {inPos : Nat}
    (hcp : ArrChunkPos l F rawLbl B B.body.size inLbl inPos) :
    ∃ inBlk, (inlineArrFunc l F).blocks[inLbl]? = some inBlk ∧
      inPos = inBlk.body.size ∧ inBlk.term = relabelTerm (arrNewLabel l F) B.term ∧
      arrNewLabel l F rawLbl ≤ inLbl ∧ inLbl < arrNewLabel l F (rawLbl + 1) := by
  obtain ⟨params, acc, off, hinLbl, hinPos, hoff, hblks⟩ := hcp.chunk
  have hdrop : B.body.toList.drop B.body.size = [] := by simp
  have h0 := hblks 0 (by omega)
  simp only [Nat.add_zero] at h0
  obtain ⟨hd, hhd, _, _, hend, _, _⟩ :=
    expandArrStmts_head_block l (arrNewLabel l F) B.term B.cold (B.body.toList.drop B.body.size) inLbl params acc
  obtain ⟨hsz, hterm⟩ := hend hdrop
  rw [hdrop] at hoff; simp [arrStmtsExtra] at hoff
  refine ⟨hd, h0.trans hhd, hinPos.trans hsz.symm, hterm, ?_, ?_⟩
  · rw [hinLbl]; omega
  · rw [hinLbl]; exact arrNewLabel_bound_of_block l F hcp.rawBlk (by omega)

theorem arrChunkPos_step_freeDeepArr {l : Layout} {F : Lir.Func} {rawLbl : Lir.Label} {B : Lir.Block}
    {rawPos : Nat} {inLbl : Lir.Label} {inPos : Nat} {dst x : Lir.VReg}
    (hcp : ArrChunkPos l F rawLbl B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size)
    (hc : classifyArr l (B.body[rawPos]'hlt) = some (.freeDeepArr dst x)) :
    (∃ b0, (inlineArrFunc l F).blocks[inLbl]? = some b0 ∧
      inPos = b0.body.size ∧
      b0.term = .br .tnz .w64 (.v x) (.imm 1) ⟨inLbl + 2, []⟩ ⟨inLbl + 1, []⟩) ∧
    (∃ b1, (inlineArrFunc l F).blocks[inLbl + 1]? = some b1 ∧
      b1.params = [] ∧ b1.body = #[.call [] l.freeDeepArrProc [.v x]] ∧
      b1.term = .jump ⟨inLbl + 2, []⟩) ∧
    (∃ jb, (inlineArrFunc l F).blocks[inLbl + 2]? = some jb ∧
      jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1)))) ∧
    ArrChunkPos l F rawLbl B (rawPos + 1) (inLbl + 2) 1 := by
  obtain ⟨params, acc, off, hinLbl, hinPos, hoff, hblks⟩ := hcp.chunk
  have hdrop : B.body.toList.drop rawPos = B.body[rawPos] :: B.body.toList.drop (rawPos + 1) := by
    have hlt' : rawPos < B.body.toList.length := by simpa using hlt
    rw [List.drop_eq_getElem_cons hlt']; rfl
  have hextra : arrStmtsExtra l (B.body.toList.drop rawPos) =
      2 + arrStmtsExtra l (B.body.toList.drop (rawPos + 1)) := by
    rw [hdrop]; simp [arrStmtsExtra, arrStmtExtra, hc, arrSiteExtra]
  have h0 := hblks 0 (by omega)
  simp only [Nat.add_zero] at h0
  obtain ⟨b0, hb0, _, _, _, _, hfd⟩ :=
    expandArrStmts_head_block l (arrNewLabel l F) B.term B.cold (B.body.toList.drop rawPos) inLbl params acc
  obtain ⟨hb0Sz, hb0Term⟩ := hfd B.body[rawPos] (B.body.toList.drop (rawPos + 1)) dst x hdrop hc
  have h1 := hblks 1 (by omega)
  rw [hdrop] at h1
  simp only [expandArrStmts, stepArrSingle, hc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
  have h2 := hblks 2 (by omega)
  rw [hdrop] at h2
  simp only [expandArrStmts, stepArrSingle, hc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h2
  obtain ⟨jb, hjb, hjbPar, hjbPref, _, _, _⟩ :=
    expandArrStmts_head_block l (arrNewLabel l F) B.term B.cold (B.body.toList.drop (rawPos + 1))
      (inLbl + 2) [] [.assign dst (.arg (.imm 1))]
  have hjb0 : jb.body[0]? = some (.assign dst (.arg (.imm 1))) := by
    simpa using hjbPref 0 (by simp)
  have hjbSz : 0 < jb.body.size := (Array.getElem?_eq_some_iff.mp hjb0).1
  have hoff' : off + 2 + arrStmtsExtra l (B.body.toList.drop (rawPos + 1)) = arrBlockExtra l B := by
    rw [hextra] at hoff; omega
  refine ⟨⟨b0, h0.trans hb0, hinPos.trans hb0Sz.symm, hb0Term⟩,
    ⟨_, h1, rfl, rfl, rfl⟩,
    ⟨jb, h2.trans hjb, hjbPar, hjbSz, hjb0⟩,
    ⟨hcp.rawBlk, by omega, [], [.assign dst (.arg (.imm 1))], off + 2,
      by dsimp only [Lir.Label] at hinLbl ⊢; omega, rfl, hoff', fun k hk => ?_⟩⟩
  have hbk := hblks (k + 2) (by rw [hextra]; omega)
  rw [hdrop] at hbk
  simp only [expandArrStmts, stepArrSingle, hc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at hbk
  have hcomm : inLbl + 2 + k = inLbl + (k + 2) := Nat.add_assoc inLbl 2 k ▸ congrArg (inLbl + ·) (Nat.add_comm 2 k)
  rw [hcomm]; exact hbk

/-! ## Section 4: `inlineArrProgram` simulation relation and step theorem -/

inductive ArrFrameRel (l : Layout) (raw : Lir.Program) : Lir.Frame → Lir.Frame → Prop where
  | runtime {fr : Lir.Frame} (hge : l.sourceCount ≤ fr.fn) : ArrFrameRel l raw fr fr
  | sourceEmpty {fr₁ fr₂ : Lir.Frame} {F : Lir.Func}
      (hlt : fr₁.fn < l.sourceCount)
      (hfn : fr₂.fn = fr₁.fn)
      (hF : raw.funcs[fr₁.fn]? = some F)
      (hnone₁ : F.blocks[fr₁.label]? = none)
      (hnone₂ : (inlineArrFunc l F).blocks[fr₂.label]? = none)
      (henv : fr₂.env = fr₁.env)
      (hdsts : fr₂.dsts = fr₁.dsts) :
      ArrFrameRel l raw fr₁ fr₂
  | source {fr₁ fr₂ : Lir.Frame} {F : Lir.Func} {B : Lir.Block}
      (hlt : fr₁.fn < l.sourceCount)
      (hfn : fr₂.fn = fr₁.fn)
      (hF : raw.funcs[fr₁.fn]? = some F)
      (hcp : ArrChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
      (henv : fr₂.env = fr₁.env)
      (hdsts : fr₂.dsts = fr₁.dsts) :
      ArrFrameRel l raw fr₁ fr₂

inductive ArrStackRel (l : Layout) (raw : Lir.Program) : List Lir.Frame → List Lir.Frame → Prop where
  | nil : ArrStackRel l raw [] []
  | cons {fr₁ fr₂ : Lir.Frame} {t₁ t₂ : List Lir.Frame}
      (hfr : ArrFrameRel l raw fr₁ fr₂)
      (ht : ArrStackRel l raw t₁ t₂) :
      ArrStackRel l raw (fr₁ :: t₁) (fr₂ :: t₂)
  | consFreeDeepArr {wrapFr caller₁ caller₂ : Lir.Frame} {t₁ t₂ : List Lir.Frame}
      {F : Lir.Func} {B : Lir.Block} {dst x : Lir.VReg} {inLbl : Lir.Label}
      (hwrap : wrapFr.fn = l.freeDeepArrWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
      (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
      (hpos₂ : caller₂.label = inLbl + 1 ∧ caller₂.pos = 1)
      (hcallBlk : ∃ cb, (inlineArrFunc l F).blocks[inLbl + 1]? = some cb ∧
        cb.body = #[.call [] l.freeDeepArrProc [.v x]] ∧ cb.term = .jump ⟨inLbl + 2, []⟩)
      (hjoinBlk : ∃ jb, (inlineArrFunc l F).blocks[inLbl + 2]? = some jb ∧
        jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
      (hcpNext : ArrChunkPos l F caller₁.label B caller₁.pos (inLbl + 2) 1)
      (henv : caller₂.env = caller₁.env)
      (ht : ArrStackRel l raw t₁ t₂) :
      ArrStackRel l raw (wrapFr :: caller₁ :: t₁) (caller₂ :: t₂)

def ArrStateRel (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop :=
  s₁.mem = s₂.mem ∧ s₁.ctx = s₂.ctx ∧ ArrStackRel l raw s₁.stack s₂.stack ∧
  (∀ fr rest, s₁.stack = fr :: rest → fr.dsts = [])

inductive ArrMatchedStep (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop where
  | sameFinal {r : Sem.Result (List Lir.Word × X86.Memory)}
      (hf₁ : Sem.Final (Lir.semStep raw s₁) r)
      (hf₂ : Sem.Final (Lir.semStep (inlineArrProgram l raw) s₂) r)
  | sync {s₁' s₁'' s₂' s₂'' : Lir.State} {b₁ b₂ : Bool} {c₁ c₂ : Nat}
      (hs₁ : Lir.semStep raw s₁ = .next s₁' b₁)
      (ht₁ : Sem.Star (Lir.semStep raw) s₁' c₁ s₁'')
      (hs₂ : Lir.semStep (inlineArrProgram l raw) s₂ = .next s₂' b₂)
      (ht₂ : Sem.Star (Lir.semStep (inlineArrProgram l raw)) s₂' c₂ s₂'')
      (hchg : (if b₁ then 1 else 0) + c₁ ≤ (if b₂ then 1 else 0) + c₂ + 2)
      (hrel : ArrStateRel l raw s₁'' s₂'')

private theorem same_stuck {l : Layout} {raw : Lir.Program} {s₁ s₂ : Lir.State}
    (h₁ : Lir.step raw s₁ = .stuck) (h₂ : Lir.step (inlineArrProgram l raw) s₂ = .stuck) :
    ArrMatchedStep l raw s₁ s₂ :=
  .sameFinal (by rw [Lir.semStep, h₁]; exact .stuck) (by rw [Lir.semStep, h₂]; exact .stuck)

private theorem enter_dsts {p : Lir.Program} {g : Lir.FunId} {vals : List Lir.Word} {fr : Lir.Frame}
    (h : Lir.enter p g vals = some fr) : fr.dsts = [] := by
  simp only [Lir.enter, bind, Option.bind] at h
  cases hF : p.funcs[g]? with
  | none => rw [hF] at h; cases h
  | some F =>
    rw [hF] at h; dsimp only at h
    cases hbp : Lir.bindParams {} F.params vals with
    | none => rw [hbp] at h; cases h
    | some ρ => rw [hbp] at h; cases h; rfl

private theorem enter_rel {l : Layout} {raw : Lir.Program} {g : Lir.FunId} {vals : List Lir.Word} :
    (Lir.enter raw g vals = none ∧ Lir.enter (inlineArrProgram l raw) g vals = none) ∨
    (∃ fr₁ fr₂, Lir.enter raw g vals = some fr₁ ∧ Lir.enter (inlineArrProgram l raw) g vals = some fr₂ ∧
      ArrFrameRel l raw fr₁ fr₂) := by
  by_cases hlt : g < l.sourceCount
  · cases hF : raw.funcs[g]? with
    | none =>
      left; simp [Lir.enter, hF, inlineArrProgram_get_lt l raw hlt]
    | some F =>
      have hF' : (inlineArrProgram l raw).funcs[g]? = some (inlineArrFunc l F) := by
        rw [inlineArrProgram_get_lt l raw hlt, hF]; rfl
      cases hbp : Lir.bindParams {} F.params vals with
      | none =>
        left; simp [Lir.enter, hF, hF', inlineArrFunc_params, hbp]
      | some ρ =>
        cases hB0 : F.blocks[0]? with
        | none =>
          have hsz0 : F.blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp hB0; omega
          have hsz0' : (inlineArrFunc l F).blocks.size = 0 := by
            rw [inlineArrFunc_blocks_size, hsz0]
            have hnil : F.blocks.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
            simp [hnil]
          have hB0' : (inlineArrFunc l F).blocks[0]? = none := Array.getElem?_eq_none (by omega)
          right
          refine ⟨{ fn := g, label := 0, pos := 0, env := ρ },
            { fn := g, label := 0, pos := 0, env := ρ },
            by simp [Lir.enter, hF, hbp],
            by simp [Lir.enter, hF', inlineArrFunc_params, hbp],
            .sourceEmpty hlt rfl hF hB0 hB0' rfl rfl⟩
        | some B0 =>
          right
          refine ⟨{ fn := g, label := 0, pos := 0, env := ρ },
            { fn := g, label := 0, pos := 0, env := ρ },
            by simp [Lir.enter, hF, hbp],
            by simp [Lir.enter, hF', inlineArrFunc_params, hbp],
            .source hlt rfl hF (by simpa [arrNewLabel_zero] using arrChunkPos_entry l F hB0) rfl rfl⟩
  · have hge : l.sourceCount ≤ g := Nat.le_of_not_lt hlt
    have hEq : (inlineArrProgram l raw).funcs[g]? = raw.funcs[g]? := inlineArrProgram_get_ge l raw hge
    cases hent : Lir.enter raw g vals with
    | none =>
      left; exact ⟨rfl, by unfold Lir.enter at hent ⊢; rw [hEq]; exact hent⟩
    | some fr =>
      have hfn : fr.fn = g := by
        simp only [Lir.enter, bind, Option.bind] at hent
        cases hF : raw.funcs[g]? with
        | none => rw [hF] at hent; cases hent
        | some F =>
          rw [hF] at hent; dsimp only at hent
          cases hbp : Lir.bindParams {} F.params vals with
          | none => rw [hbp] at hent; cases hent
          | some ρ => rw [hbp] at hent; cases hent; rfl
      right
      refine ⟨fr, fr, rfl, ?_, .runtime (hfn ▸ hge)⟩
      unfold Lir.enter at hent ⊢; rw [hEq]; exact hent

private theorem takeEdge_rel {l : Layout} {raw : Lir.Program} {F : Lir.Func}
    {fr₁ fr₂ : Lir.Frame} {t₁ t₂ : List Lir.Frame} {mem : X86.Memory} {ctx : Lir.Word}
    {e : Lir.Edge} {ρ : Lir.Env}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hgeLbl : arrNewLabel l F fr₁.label ≤ fr₂.label)
    (hltLbl : fr₂.label < arrNewLabel l F (fr₁.label + 1))
    (hdsts : fr₂.dsts = fr₁.dsts) (htop : fr₁.dsts = [])
    (ht : ArrStackRel l raw t₁ t₂) :
    (Lir.takeEdge F { mem, ctx, stack := fr₁ :: t₁ } fr₁ t₁ ρ e = .stuck ∧
      Lir.takeEdge (inlineArrFunc l F) { mem, ctx, stack := fr₂ :: t₂ } fr₂ t₂ ρ
        (relabelEdge (arrNewLabel l F) e) = .stuck) ∨
    (∃ s₁' s₂' chg,
      Lir.takeEdge F { mem, ctx, stack := fr₁ :: t₁ } fr₁ t₁ ρ e = .next s₁' chg ∧
      Lir.takeEdge (inlineArrFunc l F) { mem, ctx, stack := fr₂ :: t₂ } fr₂ t₂ ρ
        (relabelEdge (arrNewLabel l F) e) = .next s₂' chg ∧
      ArrStateRel l raw s₁' s₂') := by
  unfold Lir.takeEdge relabelEdge
  cases hTB : F.blocks[e.target]? with
  | none =>
    have hgt : F.blocks.size ≤ e.target := Array.getElem?_eq_none_iff.mp hTB
    have hgt' : (inlineArrFunc l F).blocks.size ≤ arrNewLabel l F e.target := by
      rw [inlineArrFunc_blocks_size, arrNewLabel]
      have htake : (F.blocks.toList.map (arrBlockExtra l)).take e.target =
          F.blocks.toList.map (arrBlockExtra l) :=
        List.take_of_length_le (by simpa using hgt)
      rw [htake]; omega
    have hTB' : (inlineArrFunc l F).blocks[arrNewLabel l F e.target]? = none :=
      Array.getElem?_eq_none hgt'
    left; exact ⟨by simp, by simp [hTB']⟩
  | some TB =>
    obtain ⟨hd, hhd, hpar⟩ := arrChunkPos_block_params (l := l) hTB
    cases hev : Lir.evalArgs ρ e.args with
    | none => left; exact ⟨by simp, by simp⟩
    | some vals =>
      cases hbp : Lir.bindParams ρ TB.params vals with
      | none => left; exact ⟨by simp [hbp], by simp [hhd, hpar, hbp]⟩
      | some ρ' =>
        have hchgEq : decide (arrNewLabel l F e.target ≤ fr₂.label) = decide (e.target ≤ fr₁.label) := by
          by_cases hle : e.target ≤ fr₁.label
          · have h1 : arrNewLabel l F e.target ≤ fr₂.label :=
              Nat.le_trans (arrNewLabel_mono l F hle) hgeLbl
            simp [hle, h1]
          · have hgt : fr₁.label + 1 ≤ e.target := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
            have h1 : fr₂.label < arrNewLabel l F e.target :=
              Nat.lt_of_lt_of_le hltLbl (arrNewLabel_mono l F hgt)
            simp [hle, Nat.not_le.mpr h1]
        right
        refine ⟨{ mem, ctx, stack := { fr₁ with label := e.target, pos := 0, env := ρ' } :: t₁ },
          { mem, ctx, stack := { fr₂ with label := arrNewLabel l F e.target, pos := 0, env := ρ' } :: t₂ },
          decide (e.target ≤ fr₁.label),
          by simp [hbp],
          by simp [hhd, hpar, hbp, hchgEq],
          rfl, rfl, .cons (.source hlt hfn hF (arrChunkPos_entry l F hTB) rfl hdsts) ht,
          fun _ _ h => by cases h; exact htop⟩

private theorem step_ret_match {l : Layout} {raw : Lir.Program}
    {fr₁ fr₂ : Lir.Frame} {t₁ t₂ : List Lir.Frame} {mem : X86.Memory} {ctx : Lir.Word}
    {vals : List Lir.Word} (ht : ArrStackRel l raw t₁ t₂)
    (hret₁ : Lir.step raw { mem, ctx, stack := fr₁ :: t₁ } =
      match t₁ with
      | [] => .done vals mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vals with
        | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false
        | none => .stuck)
    (hret₂ : Lir.step (inlineArrProgram l raw) { mem, ctx, stack := fr₂ :: t₂ } =
      match t₂ with
      | [] => .done vals mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vals with
        | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false
        | none => .stuck) :
    ArrMatchedStep l raw { mem, ctx, stack := fr₁ :: t₁ } { mem, ctx, stack := fr₂ :: t₂ } := by
  cases ht with
  | nil =>
    exact .sameFinal (by rw [Lir.semStep, hret₁]; exact .done)
      (by rw [Lir.semStep, hret₂]; exact .done)
  | cons hcaller hrest =>
    dsimp only at hret₁ hret₂
    cases hcaller with
    | runtime hge =>
      cases hbp : Lir.bindParams _ _ vals with
      | none => exact same_stuck (by rw [hbp] at hret₁; exact hret₁) (by rw [hbp] at hret₂; exact hret₂)
      | some ρ =>
        rw [hbp] at hret₁ hret₂; dsimp only at hret₁ hret₂
        exact .sync (Lir.semStep_next.mpr hret₁) (.refl _)
          (Lir.semStep_next.mpr hret₂) (.refl _) (by simp)
          ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; rfl⟩
    | sourceEmpty hlt hfn hF hn₁ hn₂ henv hdsts =>
      rw [henv, hdsts] at hret₂
      cases hbp : Lir.bindParams _ _ vals with
      | none => exact same_stuck (by rw [hbp] at hret₁; exact hret₁) (by rw [hbp] at hret₂; exact hret₂)
      | some ρ =>
        rw [hbp] at hret₁ hret₂; dsimp only at hret₁ hret₂
        exact .sync (Lir.semStep_next.mpr hret₁) (.refl _)
          (Lir.semStep_next.mpr hret₂) (.refl _) (by simp)
          ⟨rfl, rfl, .cons (.sourceEmpty hlt hfn hF hn₁ hn₂ rfl rfl) hrest, fun _ _ h => by cases h; rfl⟩
    | source hlt hfn hF hcp henv hdsts =>
      rw [henv, hdsts] at hret₂
      cases hbp : Lir.bindParams _ _ vals with
      | none => exact same_stuck (by rw [hbp] at hret₁; exact hret₁) (by rw [hbp] at hret₂; exact hret₂)
      | some ρ =>
        rw [hbp] at hret₁ hret₂; dsimp only at hret₁ hret₂
        exact .sync (Lir.semStep_next.mpr hret₁) (.refl _)
          (Lir.semStep_next.mpr hret₂) (.refl _) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcp rfl rfl) hrest, fun _ _ h => by cases h; rfl⟩
  | consFreeDeepArr hwrap hlt hfn hF hdsts₁ hdsts₂ hpos₂ hcallBlk hjoinBlk hcpNext henv hrest =>
    dsimp only at hret₁ hret₂
    cases vals with
    | nil =>
      simp only [hwrap.2.2.2, hdsts₂, Lir.bindParams] at hret₁ hret₂
      exact .sync (Lir.semStep_next.mpr hret₁) (.refl _) (Lir.semStep_next.mpr hret₂) (.refl _) (by simp)
        ⟨rfl, rfl, .consFreeDeepArr ⟨hwrap.1, hwrap.2.1, hwrap.2.2.1, rfl⟩ hlt hfn hF hdsts₁ rfl hpos₂ hcallBlk hjoinBlk hcpNext henv hrest,
          fun _ _ h => by cases h; rfl⟩
    | cons _ _ =>
      simp only [hwrap.2.2.2, hdsts₂, Lir.bindParams] at hret₁ hret₂
      exact same_stuck hret₁ hret₂

private theorem step_consFreeDeepArr {l : Layout} {raw : Lir.Program}
    (hr : ArrStaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
    {t₁ t₂ : List Lir.Frame} {dst x : Lir.VReg} {inLbl : Lir.Label}
    {mem : X86.Memory} {ctx : Lir.Word}
    (hwrap : wrapFr.fn = l.freeDeepArrWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
    (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
    (hF : raw.funcs[caller₁.fn]? = some F)
    (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
    (hpos₂ : caller₂.label = inLbl + 1 ∧ caller₂.pos = 1)
    (hcallBlk : ∃ cb, (inlineArrFunc l F).blocks[inLbl + 1]? = some cb ∧
      cb.body = #[.call [] l.freeDeepArrProc [.v x]] ∧ cb.term = .jump ⟨inLbl + 2, []⟩)
    (hjoinBlk : ∃ jb, (inlineArrFunc l F).blocks[inLbl + 2]? = some jb ∧
      jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
    (hcpNext : ArrChunkPos l F caller₁.label B caller₁.pos (inLbl + 2) 1)
    (henv : caller₂.env = caller₁.env)
    (ht : ArrStackRel l raw t₁ t₂) :
    ArrMatchedStep l raw { mem, ctx, stack := wrapFr :: caller₁ :: t₁ }
      { mem, ctx, stack := caller₂ :: t₂ } := by
  have hwf : raw.funcs[wrapFr.fn]? = some (freeDeepArrWrapperFunc l.freeDeepArrProc) := by
    rw [hwrap.1]; exact hr.freeDeepArrWrap
  have hwb : (freeDeepArrWrapperFunc l.freeDeepArrProc).blocks[wrapFr.label]? =
      some { body := #[.call [] l.freeDeepArrProc [.v 0]], term := .ret [.imm 1] } := by
    rw [hwrap.2.1]; rfl
  have hwrapRet : Lir.semStep raw { mem, ctx, stack := wrapFr :: caller₁ :: t₁ } =
      .next { mem, ctx, stack := { caller₁ with env := caller₁.env.insert dst 1, dsts := [] } :: t₁ } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term hwf hwb (by simp [hwrap.2.2.1])]
    simp [Lir.evalArgs, Lir.Arg.eval, hdsts₁, Lir.bindParams]
  have hF' : (inlineArrProgram l raw).funcs[caller₂.fn]? = some (inlineArrFunc l F) := by
    rw [hfn, inlineArrProgram_get_lt l raw hlt, hF]; rfl
  obtain ⟨cb, hcb, hcbBody, hcbTerm⟩ := hcallBlk
  obtain ⟨jb, hjb, hjbPar, hjbSz, hjb0⟩ := hjoinBlk
  have hcbLbl : (inlineArrFunc l F).blocks[caller₂.label]? = some cb := by rw [hpos₂.1]; exact hcb
  have hcbSz : caller₂.pos = cb.body.size := by rw [hpos₂.2, hcbBody]; rfl
  let c2j0 : Lir.Frame := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] }
  let c2j1 : Lir.Frame := { caller₂ with label := inLbl + 2, pos := 1, env := caller₂.env.insert dst 1, dsts := [] }
  have hinlJmp : Lir.semStep (inlineArrProgram l raw) { mem, ctx, stack := caller₂ :: t₂ } =
      .next { mem, ctx, stack := c2j0 :: t₂ } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term hF' hcbLbl hcbSz]
    have hfwd : ¬ (inLbl + 2 ≤ caller₂.label) := by rw [hpos₂.1]; dsimp only [Lir.Label]; omega
    simp [hcbTerm, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hdsts₂, hfwd, c2j0]
  have hjb0' : jb.body[0] = .assign dst (.arg (.imm 1)) := by
    simp only [Array.getElem?_eq_getElem hjbSz, Option.some.injEq] at hjb0; exact hjb0
  have hinlAss : Lir.semStep (inlineArrProgram l raw) { mem, ctx, stack := c2j0 :: t₂ } =
      .next { mem, ctx, stack := c2j1 :: t₂ } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt (fr := c2j0) hF' hjb hjbSz hjb0' rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, c2j0])
  refine .sync hwrapRet (.refl _) hinlJmp (.free hinlAss (.refl _)) (by simp) ?_
  exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (by simp [c2j1, henv]) rfl) ht,
    fun _ _ h => by cases h; rfl⟩

private theorem step_freeDeepArr_site {l : Layout} {raw : Lir.Program}
    (hr : ArrStaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {t₁ t₂ : List Lir.Frame}
    {dst x : Lir.VReg} {mem : X86.Memory} {ctx : Lir.Word}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ArrChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hposLt : fr₁.pos < B.body.size)
    (hc : classifyArr l (B.body[fr₁.pos]'hposLt) = some (.freeDeepArr dst x))
    (henv : fr₂.env = fr₁.env) (hdsts : fr₂.dsts = fr₁.dsts) (htop : fr₁.dsts = [])
    (ht : ArrStackRel l raw t₁ t₂) :
    ArrMatchedStep l raw { mem, ctx, stack := fr₁ :: t₁ } { mem, ctx, stack := fr₂ :: t₂ } := by
  have hstmt := classifyArr_eq_some hc
  obtain ⟨⟨b0, hb0, hpos0, hb0Term⟩, ⟨b1, hb1, hb1Par, hb1Body, hb1Term⟩,
    ⟨jb, hjb, hjbPar, hjbSz, hjb0⟩, hcpNext⟩ := arrChunkPos_step_freeDeepArr hcp hposLt hc
  have hF' : (inlineArrProgram l raw).funcs[fr₂.fn]? = some (inlineArrFunc l F) := by
    rw [hfn, inlineArrProgram_get_lt l raw hlt, hF]; rfl
  cases hx : fr₁.env[x]? with
  | none =>
    exact same_stuck
      (by simp [Lir.step, hF, hcp.rawBlk, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx])
      (by rw [Lir.step_term hF' hb0 hpos0, hb0Term]; simp [Lir.Arg.eval, henv, hx])
  | some val =>
    have hwf : raw.funcs[l.freeDeepArrWrapper]? = some (freeDeepArrWrapperFunc l.freeDeepArrProc) :=
      hr.freeDeepArrWrap
    have hpf : raw.funcs[l.freeDeepArrProc]? = some Rt.Rc.Gen.freeDeepArr :=
      hr.freeDeepArrProc
    have hfdGe : l.sourceCount ≤ l.freeDeepArrProc := by
      simp only [Layout.freeDeepArrProc, Layout.arrStaticFreeBase, ArrayNative.arrBase,
        Layout.init, Layout.incProc]
      omega
    have hpf' : (inlineArrProgram l raw).funcs[l.freeDeepArrProc]? = some Rt.Rc.Gen.freeDeepArr := by
      rw [inlineArrProgram_get_ge l raw hfdGe]; exact hpf
    let wrapEnv : Lir.Env := ({} : Lir.Env).insert 0 val
    let wrapFr0 : Lir.Frame := { fn := l.freeDeepArrWrapper, label := 0, pos := 0, env := wrapEnv }
    let wrapFr1 : Lir.Frame := { fn := l.freeDeepArrWrapper, label := 0, pos := 1, env := wrapEnv, dsts := [] }
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let procFr0 : Lir.Frame := { fn := l.freeDeepArrProc, label := 0, pos := 0, env := wrapEnv }
    have hrawCall1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: t₁ } =
        .next { mem, ctx, stack := wrapFr0 :: caller₁' :: t₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (vs := [val]) hF hcp.rawBlk hposLt hstmt
        (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
        (by simp [Lir.enter, hwf, freeDeepArrWrapperFunc, Native.decrementWrapper, Lir.bindParams, wrapFr0, wrapEnv])
    have hrawCall2 : Lir.semStep raw { mem, ctx, stack := wrapFr0 :: caller₁' :: t₁ } =
        .next { mem, ctx, stack := procFr0 :: wrapFr1 :: caller₁' :: t₁ } true := by
      apply Lir.semStep_next.mpr
      have hwb0 : (freeDeepArrWrapperFunc l.freeDeepArrProc).blocks[0]? =
          some { body := #[.call [] l.freeDeepArrProc [.v 0]], term := .ret [.imm 1] } := rfl
      exact Lir.step_call (vs := [val]) hwf hwb0 (by simp [wrapFr0]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wrapFr0, wrapEnv])
        (by simp [Lir.enter, hpf, freeDeepArr_params, Lir.bindParams, procFr0, wrapEnv])
    cases htnz : Lir.Cond.holds .tnz .w64 val 1 with
    | true =>
      let e1 : Lir.Env := (wrapEnv.insert 1 val).insert 2 0
      let pFr1 : Lir.Frame := { procFr0 with label := 1, pos := 0, env := e1 }
      let pFr3 : Lir.Frame := { procFr0 with label := 3, pos := 0, env := e1.insert 8 0 }
      let pFr7 : Lir.Frame := { procFr0 with label := 7, pos := 0, env := e1.insert 8 0 }
      have hfd0 : Lir.semStep raw { mem, ctx, stack := procFr0 :: wrapFr1 :: caller₁' :: t₁ } =
          .next { mem, ctx, stack := pFr1 :: wrapFr1 :: caller₁' :: t₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hpf freeDeepArr_blk0 rfl]
        have hev0 : Lir.evalArgs procFr0.env [.v 0, .imm 0] = some [val, 0] := by
          simp [Lir.evalArgs, Lir.Arg.eval, procFr0, wrapEnv]
        simp [Lir.takeEdge, hev0, freeDeepArr_blk1, Lir.bindParams, procFr0, pFr1, e1]
      have he1_1 : e1[1]? = some val := by
        simp only [e1, Std.HashMap.getElem?_insert]; rfl
      have he1_2 : e1[2]? = some 0 := by simp [e1]
      have hfd1 : Lir.semStep raw { mem, ctx, stack := pFr1 :: wrapFr1 :: caller₁' :: t₁ } =
          .next { mem, ctx, stack := pFr3 :: wrapFr1 :: caller₁' :: t₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hpf freeDeepArr_blk1 rfl]
        simp [Lir.Arg.eval, pFr1, he1_1, htnz, Lir.takeEdge, Lir.evalArgs, he1_2, freeDeepArr_blk3, Lir.bindParams, pFr3]
      have hfd3 : Lir.semStep raw { mem, ctx, stack := pFr3 :: wrapFr1 :: caller₁' :: t₁ } =
          .next { mem, ctx, stack := pFr7 :: wrapFr1 :: caller₁' :: t₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hpf freeDeepArr_blk3 rfl]
        have heq0 : Lir.Cond.holds .eq .w64 0 0 = true := by decide
        simp [Lir.Arg.eval, pFr3, heq0, Lir.takeEdge, Lir.evalArgs, freeDeepArr_blk7, Lir.bindParams, pFr7]
      have hfd7 : Lir.semStep raw { mem, ctx, stack := pFr7 :: wrapFr1 :: caller₁' :: t₁ } =
          .next { mem, ctx, stack := wrapFr1 :: caller₁' :: t₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hpf freeDeepArr_blk7 rfl]
        simp [Lir.evalArgs, Lir.bindParams, wrapFr1]
      have hwrapRet : Lir.semStep raw { mem, ctx, stack := wrapFr1 :: caller₁' :: t₁ } =
          .next { mem, ctx, stack := { caller₁' with env := fr₁.env.insert dst 1, dsts := [] } :: t₁ } false := by
        apply Lir.semStep_next.mpr
        have hwb0 : (freeDeepArrWrapperFunc l.freeDeepArrProc).blocks[0]? =
            some { body := #[.call [] l.freeDeepArrProc [.v 0]], term := .ret [.imm 1] } := rfl
        rw [Lir.step_term hwf hwb0 rfl]
        simp [Lir.evalArgs, Lir.Arg.eval, caller₁', Lir.bindParams]
      let f2j0 : Lir.Frame := { fr₂ with label := fr₂.label + 2, pos := 0 }
      let f2j1 : Lir.Frame := { fr₂ with label := fr₂.label + 2, pos := 1, env := fr₂.env.insert dst 1 }
      have hinlBr : Lir.semStep (inlineArrProgram l raw) { mem, ctx, stack := fr₂ :: t₂ } =
          .next { mem, ctx, stack := f2j0 :: t₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hF' hb0 hpos0]
        have hfwd : ¬ (fr₂.label + 2 ≤ fr₂.label) := by dsimp only [Lir.Label]; omega
        simp [hb0Term, Lir.Arg.eval, henv, hx, htnz, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hfwd, f2j0]
      have hjb0' : jb.body[0] = .assign dst (.arg (.imm 1)) := by
        simp only [Array.getElem?_eq_getElem hjbSz, Option.some.injEq] at hjb0; exact hjb0
      have hinlAss : Lir.semStep (inlineArrProgram l raw) { mem, ctx, stack := f2j0 :: t₂ } =
          .next { mem, ctx, stack := f2j1 :: t₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := f2j0) hF' hjb hjbSz hjb0' rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, f2j0])
      refine .sync hrawCall1
        (.charge hrawCall2 (.free hfd0 (.free hfd1 (.free hfd3 (.free hfd7 (.free hwrapRet (.refl _)))))))
        hinlBr (.free hinlAss (.refl _)) (by simp) ?_
      exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (by simp [f2j1, henv]) (by simp [f2j1, hdsts, htop])) ht,
        fun _ _ h => by cases h; rfl⟩
    | false =>
      let f2c0 : Lir.Frame := { fr₂ with label := fr₂.label + 1, pos := 0 }
      let f2c1 : Lir.Frame := { fr₂ with label := fr₂.label + 1, pos := 1, dsts := [] }
      have hinlBr : Lir.semStep (inlineArrProgram l raw) { mem, ctx, stack := fr₂ :: t₂ } =
          .next { mem, ctx, stack := f2c0 :: t₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hF' hb0 hpos0]
        have hfwd : ¬ (fr₂.label + 1 ≤ fr₂.label) := by dsimp only [Lir.Label]; omega
        simp [hb0Term, Lir.Arg.eval, henv, hx, htnz, Lir.takeEdge, Lir.evalArgs, hb1, hb1Par, Lir.bindParams, hfwd, f2c0]
      have hb1Sz : 0 < b1.body.size := by rw [hb1Body]; simp
      have hb1Stmt : b1.body[0] = .call [] l.freeDeepArrProc [.v x] := by simp [hb1Body]
      have hinlCall : Lir.semStep (inlineArrProgram l raw) { mem, ctx, stack := f2c0 :: t₂ } =
          .next { mem, ctx, stack := procFr0 :: f2c1 :: t₂ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (vs := [val]) (fr := f2c0) hF' hb1 hb1Sz hb1Stmt
          (by simp [Lir.evalArgs, Lir.Arg.eval, f2c0, henv, hx])
          (by simp [Lir.enter, hpf', freeDeepArr_params, Lir.bindParams, procFr0, wrapEnv])
      refine .sync hrawCall1 (.charge hrawCall2 (.refl _)) hinlBr (.charge hinlCall (.refl _)) (by simp) ?_
      exact ⟨rfl, rfl, .cons (.runtime hfdGe)
        (.consFreeDeepArr ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl ⟨rfl, rfl⟩
          ⟨b1, hb1, hb1Body, hb1Term⟩ ⟨jb, hjb, hjbPar, hjbSz, hjb0⟩ hcpNext henv ht),
        fun _ _ h => by cases h; rfl⟩

private theorem step_source {l : Layout} {raw : Lir.Program}
    (hr : ArrStaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {t₁ t₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ArrChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (henv : fr₂.env = fr₁.env) (hdsts : fr₂.dsts = fr₁.dsts) (htop : fr₁.dsts = [])
    (ht : ArrStackRel l raw t₁ t₂) :
    ArrMatchedStep l raw { mem, ctx, stack := fr₁ :: t₁ } { mem, ctx, stack := fr₂ :: t₂ } := by
  have hF' : (inlineArrProgram l raw).funcs[fr₂.fn]? = some (inlineArrFunc l F) := by
    rw [hfn, inlineArrProgram_get_lt l raw hlt, hF]; rfl
  by_cases hposLt : fr₁.pos < B.body.size
  · cases hc : classifyArr l (B.body[fr₁.pos]'hposLt) with
    | some site =>
      cases site with
      | freeDeepArr dst x =>
        exact step_freeDeepArr_site hr hlt hfn hF hcp hposLt hc henv hdsts htop ht
    | none =>
      obtain ⟨inBlk, hinBlk, hinPosLt, hinStmt, hcpNext⟩ := arrChunkPos_step_none hcp hposLt hc
      cases hstmt : B.body[fr₁.pos]'hposLt with
      | call rs g as =>
        have hinStmt' : inBlk.body[fr₂.pos]'hinPosLt = .call rs g as := hinStmt.trans hstmt
        cases hev : Lir.evalArgs fr₁.env as with
        | none =>
          exact same_stuck
            (by simp [Lir.step, hF, hcp.rawBlk, hposLt, hstmt, hev])
            (by simp [Lir.step, hF', hinBlk, hinPosLt, hinStmt', henv, hev])
        | some vals =>
          rcases enter_rel (l := l) (raw := raw) (g := g) (vals := vals) with ⟨hn₁, hn₂⟩ | ⟨c₁, c₂, he₁, he₂, hcf⟩
          · exact same_stuck
              (by simp [Lir.step, hF, hcp.rawBlk, hposLt, hstmt, hev, hn₁])
              (by simp [Lir.step, hF', hinBlk, hinPosLt, hinStmt', henv, hev, hn₂])
          · exact .sync
              (Lir.semStep_next.mpr (Lir.step_call hF hcp.rawBlk hposLt hstmt hev he₁)) (.refl _)
              (Lir.semStep_next.mpr (Lir.step_call hF' hinBlk hinPosLt hinStmt' (henv ▸ hev) he₂)) (.refl _)
              (by omega)
              ⟨rfl, rfl, .cons hcf (.cons (.source hlt hfn hF hcpNext henv rfl) ht),
                fun _ _ h => by cases h; exact enter_dsts he₁⟩
      | assign _ _ | limb _ _ _ | store _ _ _ =>
        cases hex : (B.body[fr₁.pos]'hposLt).exec fr₁.env mem ctx with
        | none =>
          exact same_stuck
            (by unfold Lir.step; simp only [hF, hcp.rawBlk, hposLt, ↓reduceDIte, hstmt]
                rw [← hstmt, hex])
            (by unfold Lir.step; simp only [hF', hinBlk, hinPosLt, ↓reduceDIte, hinStmt, hstmt]
                rw [← hstmt, henv, hex])
        | some pm =>
          have hnotCall : (B.body[fr₁.pos]'hposLt).isCall = false := by
            rw [hstmt]; rfl
          have hinNotCall : (inBlk.body[fr₂.pos]'hinPosLt).isCall = false := by
            rw [hinStmt]; exact hnotCall
          exact .sync
            (Lir.semStep_next.mpr (Lir.step_stmt hF hcp.rawBlk hposLt rfl hnotCall hex)) (.refl _)
            (Lir.semStep_next.mpr (Lir.step_stmt hF' hinBlk hinPosLt rfl hinNotCall (by rw [hinStmt, henv]; exact hex)))
            (.refl _) (by simp)
            ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext rfl hdsts) ht,
              fun _ _ h => by cases h; exact htop⟩
  · have hposEq : fr₁.pos = B.body.size := Nat.le_antisymm hcp.posLe (Nat.le_of_not_lt hposLt)
    obtain ⟨inBlk, hinBlk, hinPosEq, hinTerm, hgeLbl, hltLbl⟩ := arrChunkPos_end (hposEq ▸ hcp)
    cases hterm : B.term with
    | jump e =>
      rcases takeEdge_rel hlt hfn hF hgeLbl hltLbl hdsts htop ht (mem := mem) (ctx := ctx) (e := e) (ρ := fr₁.env) with
        ⟨hs₁, hs₂⟩ | ⟨s₁', s₂', chg, hs₁, hs₂, hrel'⟩
      · exact same_stuck
          (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; exact hs₁)
          (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm, henv]; exact hs₂)
      · exact .sync
          (Lir.semStep_next.mpr (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; exact hs₁)) (.refl _)
          (Lir.semStep_next.mpr (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm, henv]; exact hs₂))
          (.refl _) (by omega) hrel'
    | br c w a b tE fE =>
      cases ha : a.eval fr₁.env with
      | none =>
        exact same_stuck
          (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [ha])
          (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, ha])
      | some va =>
        cases hb : b.eval fr₁.env with
        | none =>
          exact same_stuck
            (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [ha, hb])
            (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, ha, hb])
        | some vb =>
          let e := if c.holds w va vb then tE else fE
          have hcond : (if c.holds w va vb then relabelEdge (arrNewLabel l F) tE
              else relabelEdge (arrNewLabel l F) fE) = relabelEdge (arrNewLabel l F) e := by
            dsimp only [e]; cases c.holds w va vb <;> rfl
          rcases takeEdge_rel hlt hfn hF hgeLbl hltLbl hdsts htop ht (mem := mem) (ctx := ctx) (e := e) (ρ := fr₁.env) with
            ⟨hs₁, hs₂⟩ | ⟨s₁', s₂', chg, hs₁, hs₂, hrel'⟩
          · exact same_stuck
              (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp only [ha, hb]; exact hs₁)
              (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]
                  simp only [henv, ha, hb, hcond]; exact hs₂)
          · exact .sync
              (Lir.semStep_next.mpr (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp only [ha, hb]; exact hs₁))
              (.refl _)
              (Lir.semStep_next.mpr (by
                rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]
                simp only [henv, ha, hb, hcond]; exact hs₂))
              (.refl _) (by omega) hrel'
    | brOvf op dst a b okE ovfE =>
      cases ha : a.eval fr₁.env with
      | none =>
        exact same_stuck
          (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [ha])
          (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, ha])
      | some va =>
        cases hb : b.eval fr₁.env with
        | none =>
          exact same_stuck
            (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [ha, hb])
            (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, ha, hb])
        | some vb =>
          let ov := op.eval va vb
          let e := if ov.2 then ovfE else okE
          let ρ' := fr₁.env.insert dst ov.1
          rcases takeEdge_rel hlt hfn hF hgeLbl hltLbl hdsts htop ht (mem := mem) (ctx := ctx) (e := e) (ρ := ρ') with
            ⟨hs₁, hs₂⟩ | ⟨s₁', s₂', chg, hs₁, hs₂, hrel'⟩
          · exact same_stuck
              (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp only [ha, hb]
                  cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ', ov] at hs₁ ⊢ <;> simpa using hs₁)
              (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]
                  simp only [henv, ha, hb]
                  cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ', ov] at hs₂ ⊢ <;> simpa using hs₂)
          · exact .sync
              (Lir.semStep_next.mpr (by
                rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp only [ha, hb]
                cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ', ov] at hs₁ ⊢ <;> simpa using hs₁))
              (.refl _)
              (Lir.semStep_next.mpr (by
                rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp only [henv, ha, hb]
                cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ', ov] at hs₂ ⊢ <;> simpa using hs₂))
              (.refl _) (by omega) hrel'
    | ret as =>
      cases hev : Lir.evalArgs fr₁.env as with
      | none =>
        exact same_stuck
          (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [hev])
          (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, hev])
      | some vals =>
        have hret₁ : Lir.step raw { mem, ctx, stack := fr₁ :: t₁ } =
            match t₁ with
            | [] => .done vals mem
            | caller :: rest =>
              match Lir.bindParams caller.env caller.dsts vals with
              | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false
              | none => .stuck := by
          rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp only [hev]
          cases t₁ with | nil => rfl | cons c r => cases Lir.bindParams c.env c.dsts vals <;> rfl
        have hret₂ : Lir.step (inlineArrProgram l raw) { mem, ctx, stack := fr₂ :: t₂ } =
            match t₂ with
            | [] => .done vals mem
            | caller :: rest =>
              match Lir.bindParams caller.env caller.dsts vals with
              | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false
              | none => .stuck := by
          rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp only [henv, hev]
          cases t₂ with | nil => rfl | cons c r => cases Lir.bindParams c.env c.dsts vals <;> rfl
        exact step_ret_match ht hret₁ hret₂
    | tail g as =>
      cases hev : Lir.evalArgs fr₁.env as with
      | none =>
        exact same_stuck
          (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [hev])
          (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, hev])
      | some vals =>
        rcases enter_rel (l := l) (raw := raw) (g := g) (vals := vals) with ⟨hn₁, hn₂⟩ | ⟨c₁, c₂, he₁, he₂, hcf⟩
        · exact same_stuck
            (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [hev, hn₁])
            (by rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, hev, hn₂])
        · exact .sync (s₁' := { mem, ctx, stack := c₁ :: t₁ }) (b₁ := true)
            (s₂' := { mem, ctx, stack := c₂ :: t₂ }) (b₂ := true)
            (Lir.semStep_next.mpr (by rw [Lir.step_term hF hcp.rawBlk hposEq, hterm]; simp [hev, he₁]))
            (.refl _)
            (Lir.semStep_next.mpr (by
              rw [Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; simp [henv, hev, he₂]))
            (.refl _) (by simp)
            ⟨rfl, rfl, .cons hcf ht, fun _ _ h => by cases h; exact enter_dsts he₁⟩
    | fail f =>
      exact .sameFinal
        (by rw [Lir.semStep, Lir.step_term hF hcp.rawBlk hposEq, hterm]; exact .fail)
        (by rw [Lir.semStep, Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; exact .fail)
    | trap =>
      exact .sameFinal
        (by rw [Lir.semStep, Lir.step_term hF hcp.rawBlk hposEq, hterm]; exact .trap)
        (by rw [Lir.semStep, Lir.step_term hF' hinBlk hinPosEq, hinTerm, hterm, relabelTerm]; exact .trap)

private theorem takeEdge_runtime_rel {l : Layout} {raw : Lir.Program} {F : Lir.Func}
    {fr : Lir.Frame} {t₁ t₂ : List Lir.Frame} {mem : X86.Memory} {ctx : Lir.Word}
    {ρ : Lir.Env} {e : Lir.Edge}
    (hge : l.sourceCount ≤ fr.fn) (htop : fr.dsts = []) (ht : ArrStackRel l raw t₁ t₂) :
    (Lir.takeEdge F { mem, ctx, stack := fr :: t₁ } fr t₁ ρ e = .stuck ∧
      Lir.takeEdge F { mem, ctx, stack := fr :: t₂ } fr t₂ ρ e = .stuck) ∨
    (∃ s₁' s₂' chg,
      Lir.takeEdge F { mem, ctx, stack := fr :: t₁ } fr t₁ ρ e = .next s₁' chg ∧
      Lir.takeEdge F { mem, ctx, stack := fr :: t₂ } fr t₂ ρ e = .next s₂' chg ∧
      ArrStateRel l raw s₁' s₂') := by
  unfold Lir.takeEdge
  cases hTB : F.blocks[e.target]? with
  | none => left; exact ⟨by simp, by simp⟩
  | some TB =>
    cases hev : Lir.evalArgs ρ e.args with
    | none => left; exact ⟨by simp, by simp⟩
    | some vals =>
      cases hbp : Lir.bindParams ρ TB.params vals with
      | none => left; exact ⟨by simp [hbp], by simp [hbp]⟩
      | some ρ' =>
        right
        refine ⟨{ mem, ctx, stack := { fr with label := e.target, pos := 0, env := ρ' } :: t₁ },
          { mem, ctx, stack := { fr with label := e.target, pos := 0, env := ρ' } :: t₂ },
          decide (e.target ≤ fr.label),
          by simp [hbp], by simp [hbp],
          rfl, rfl, .cons (.runtime hge) ht, fun _ _ h => by cases h; exact htop⟩

private theorem step_runtime {l : Layout} {raw : Lir.Program}
    {fr : Lir.Frame} {t₁ t₂ : List Lir.Frame} {mem : X86.Memory} {ctx : Lir.Word}
    (hge : l.sourceCount ≤ fr.fn) (htop : fr.dsts = [])
    (ht : ArrStackRel l raw t₁ t₂) :
    ArrMatchedStep l raw { mem, ctx, stack := fr :: t₁ } { mem, ctx, stack := fr :: t₂ } := by
  have hfnEq : (inlineArrProgram l raw).funcs[fr.fn]? = raw.funcs[fr.fn]? :=
    inlineArrProgram_get_ge l raw hge
  cases hF : raw.funcs[fr.fn]? with
  | none => exact same_stuck (by simp [Lir.step, hF]) (by simp [Lir.step, hfnEq, hF])
  | some F =>
    cases hb : F.blocks[fr.label]? with
    | none => exact same_stuck (by simp [Lir.step, hF, hb]) (by simp [Lir.step, hfnEq, hF, hb])
    | some b =>
      by_cases hpos : fr.pos < b.body.size
      · cases hstmt : b.body[fr.pos]'hpos with
        | call rs g as =>
          cases hev : Lir.evalArgs fr.env as with
          | none =>
            exact same_stuck (by simp [Lir.step, hF, hb, hpos, hstmt, hev])
              (by simp [Lir.step, hfnEq, hF, hb, hpos, hstmt, hev])
          | some vals =>
            rcases enter_rel (l := l) (raw := raw) (g := g) (vals := vals) with ⟨hn₁, hn₂⟩ | ⟨c₁, c₂, he₁, he₂, hcf⟩
            · exact same_stuck (by simp [Lir.step, hF, hb, hpos, hstmt, hev, hn₁])
                (by simp [Lir.step, hfnEq, hF, hb, hpos, hstmt, hev, hn₂])
            · exact .sync
                (Lir.semStep_next.mpr (Lir.step_call hF hb hpos hstmt hev he₁)) (.refl _)
                (Lir.semStep_next.mpr (Lir.step_call (hfnEq.trans hF) hb hpos hstmt hev he₂)) (.refl _)
                (by omega)
                ⟨rfl, rfl, .cons hcf (.cons (.runtime hge) ht), fun _ _ h => by cases h; exact enter_dsts he₁⟩
        | assign _ _ | limb _ _ _ | store _ _ _ =>
          cases hex : (b.body[fr.pos]'hpos).exec fr.env mem ctx with
          | none =>
            exact same_stuck
              (by unfold Lir.step; simp only [hF, hb, hpos, ↓reduceDIte, hstmt]; rw [← hstmt, hex])
              (by unfold Lir.step; simp only [hfnEq, hF, hb, hpos, ↓reduceDIte, hstmt]; rw [← hstmt, hex])
          | some pm =>
            have hnotCall : (b.body[fr.pos]'hpos).isCall = false := by
              rw [hstmt]; rfl
            exact .sync
              (Lir.semStep_next.mpr (Lir.step_stmt hF hb hpos rfl hnotCall hex)) (.refl _)
              (Lir.semStep_next.mpr (Lir.step_stmt (hfnEq.trans hF) hb hpos rfl hnotCall hex)) (.refl _)
              (by simp)
              ⟨rfl, rfl, .cons (.runtime hge) ht, fun _ _ h => by cases h; exact htop⟩
      · have hposEq : ¬ fr.pos < b.body.size := hpos
        cases hterm : b.term with
        | jump e =>
          rcases takeEdge_runtime_rel (F := F) (mem := mem) (ctx := ctx) (ρ := fr.env) (e := e) hge htop ht with
            ⟨hs₁, hs₂⟩ | ⟨s₁', s₂', chg, hs₁, hs₂, hrel'⟩
          · exact same_stuck (by simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm]; exact hs₁)
              (by simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm]; exact hs₂)
          · exact .sync (Lir.semStep_next.mpr (by simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm]; exact hs₁))
              (.refl _)
              (Lir.semStep_next.mpr (by simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm]; exact hs₂))
              (.refl _) (by omega) hrel'
        | br c w a b' tE fE =>
          cases ha : a.eval fr.env with
          | none =>
            exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, ha])
              (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, ha])
          | some va =>
            cases hb' : b'.eval fr.env with
            | none =>
              exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, ha, hb'])
                (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, ha, hb'])
            | some vb =>
              let e := if c.holds w va vb then tE else fE
              rcases takeEdge_runtime_rel (F := F) (mem := mem) (ctx := ctx) (ρ := fr.env) (e := e) hge htop ht with
                ⟨hs₁, hs₂⟩ | ⟨s₁', s₂', chg, hs₁, hs₂, hrel'⟩
              · exact same_stuck (by simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']; exact hs₁)
                  (by simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']; exact hs₂)
              · exact .sync
                  (Lir.semStep_next.mpr (by simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']; exact hs₁))
                  (.refl _)
                  (Lir.semStep_next.mpr (by simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']; exact hs₂))
                  (.refl _) (by omega) hrel'
        | brOvf op dst a b' okE ovfE =>
          cases ha : a.eval fr.env with
          | none =>
            exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, ha])
              (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, ha])
          | some va =>
            cases hb' : b'.eval fr.env with
            | none =>
              exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, ha, hb'])
                (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, ha, hb'])
            | some vb =>
              let ov := op.eval va vb
              let e := if ov.2 then ovfE else okE
              let ρ := fr.env.insert dst ov.1
              rcases takeEdge_runtime_rel (F := F) (mem := mem) (ctx := ctx) (ρ := ρ) (e := e) hge htop ht with
                ⟨hs₁, hs₂⟩ | ⟨s₁', s₂', chg, hs₁, hs₂, hrel'⟩
              · exact same_stuck
                  (by simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']
                      cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ, ov] at hs₁ ⊢ <;> simpa using hs₁)
                  (by simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']
                      cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ, ov] at hs₂ ⊢ <;> simpa using hs₂)
              · exact .sync
                  (Lir.semStep_next.mpr (by
                    simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']
                    cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ, ov] at hs₁ ⊢ <;> simpa using hs₁))
                  (.refl _)
                  (Lir.semStep_next.mpr (by
                    simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm, ha, hb']
                    cases hov : (op.eval va vb).2 <;> simp only [hov, e, ρ, ov] at hs₂ ⊢ <;> simpa using hs₂))
                  (.refl _) (by omega) hrel'
        | ret as =>
          cases hev : Lir.evalArgs fr.env as with
          | none =>
            exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, hev])
              (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, hev])
          | some vals =>
            refine step_ret_match (vals := vals) ht ?_ ?_
            · simp only [Lir.step, hF, hb, hposEq, ↓reduceDIte, hterm, hev]
              cases t₁ with | nil => rfl | cons c r => cases Lir.bindParams c.env c.dsts vals <;> rfl
            · simp only [Lir.step, hfnEq, hF, hb, hposEq, ↓reduceDIte, hterm, hev]
              cases t₂ with | nil => rfl | cons c r => cases Lir.bindParams c.env c.dsts vals <;> rfl
        | tail g as =>
          cases hev : Lir.evalArgs fr.env as with
          | none =>
            exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, hev])
              (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, hev])
          | some vals =>
            rcases enter_rel (l := l) (raw := raw) (g := g) (vals := vals) with ⟨hn₁, hn₂⟩ | ⟨c₁, c₂, he₁, he₂, hcf⟩
            · exact same_stuck (by simp [Lir.step, hF, hb, hposEq, hterm, hev, hn₁])
                (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, hev, hn₂])
            · exact .sync (s₁' := { mem, ctx, stack := c₁ :: t₁ }) (b₁ := true)
                (s₂' := { mem, ctx, stack := c₂ :: t₂ }) (b₂ := true)
                (Lir.semStep_next.mpr (by simp [Lir.step, hF, hb, hposEq, hterm, hev, he₁])) (.refl _)
                (Lir.semStep_next.mpr (by simp [Lir.step, hfnEq, hF, hb, hposEq, hterm, hev, he₂])) (.refl _)
                (by simp)
                ⟨rfl, rfl, .cons hcf ht, fun _ _ h => by cases h; exact enter_dsts he₁⟩
        | fail f =>
          exact .sameFinal (by simp [Lir.semStep, Lir.step, hF, hb, hposEq, hterm]; exact .fail)
            (by simp [Lir.semStep, Lir.step, hfnEq, hF, hb, hposEq, hterm]; exact .fail)
        | trap =>
          exact .sameFinal (by simp [Lir.semStep, Lir.step, hF, hb, hposEq, hterm]; exact .trap)
            (by simp [Lir.semStep, Lir.step, hfnEq, hF, hb, hposEq, hterm]; exact .trap)

private theorem step_match {l : Layout} {raw : Lir.Program}
    (hr : ArrStaticFreeRuntime l raw) {s₁ s₂ : Lir.State}
    (hrel : ArrStateRel l raw s₁ s₂) : ArrMatchedStep l raw s₁ s₂ := by
  obtain ⟨hmem, hctx, hstack, htop⟩ := hrel
  cases s₁ with | mk mem₁ ctx₁ st₁ =>
  cases s₂ with | mk mem₂ ctx₂ st₂ =>
  dsimp only at hmem hctx hstack htop
  subst hmem; subst hctx
  cases hstack with
  | nil => exact same_stuck (by simp [Lir.step]) (by simp [Lir.step])
  | cons hfr ht =>
    have htd : _ = [] := htop _ _ rfl
    cases hfr with
    | runtime hge => exact step_runtime hge htd ht
    | sourceEmpty hlt hfn hF hn₁ hn₂ _ _ =>
      have hF' := (inlineArrProgram_get_lt l raw hlt).trans (congrArg (Option.map (inlineArrFunc l)) hF)
      rw [← hfn] at hF'
      exact same_stuck (by simp [Lir.step, hF, hn₁]) (by simp [Lir.step, hF', hn₂])
    | source hlt hfn hF hcp henv hdsts =>
      exact step_source hr hlt hfn hF hcp henv hdsts htd ht
  | consFreeDeepArr hwrap hlt hfn hF hdsts₁ hdsts₂ hpos₂ hcallBlk hjoinBlk hcpNext henv ht =>
    exact step_consFreeDeepArr hr hwrap hlt hfn hF hdsts₁ hdsts₂ hpos₂ hcallBlk hjoinBlk hcpNext henv ht

private theorem runClocked_step_inv {σ α : Type} {st : σ → Sem.Step σ α}
    {s s' : σ} {b : Bool} {fuel k : Nat} {r : Sem.Result α}
    (hs : st s = .next s' b) (hrun : Sem.runClocked st fuel k s = r) (hnt : r ≠ .timeout) :
    ∃ fuel' k', fuel' < fuel ∧ k = k' + (if b then 1 else 0) ∧ Sem.runClocked st fuel' k' s' = r := by
  cases fuel with
  | zero => simp [Sem.runClocked] at hrun; exact absurd hrun.symm hnt
  | succ f =>
    simp only [Sem.runClocked, hs] at hrun
    cases b with
    | false => exact ⟨f, k, Nat.lt_succ_self f, rfl, hrun⟩
    | true =>
      cases k with
      | zero => simp at hrun; exact absurd hrun.symm hnt
      | succ k' => exact ⟨f, k', Nat.lt_succ_self f, rfl, hrun⟩

private theorem runClocked_star_inv {σ α : Type} {st : σ → Sem.Step σ α} :
    ∀ {s s' : σ} {c : Nat}, Sem.Star st s c s' →
      ∀ {fuel k : Nat} {r : Sem.Result α},
        Sem.runClocked st fuel k s = r → r ≠ .timeout →
        ∃ fuel' k', fuel' ≤ fuel ∧ k = k' + c ∧ Sem.runClocked st fuel' k' s' = r
  | _, _, _, .refl _, fuel, k, _, hrun, _ => ⟨fuel, k, Nat.le_refl _, rfl, hrun⟩
  | _, _, _, .free hs htail, fuel, k, _, hrun, hnt => by
    obtain ⟨f1, k1, hf1, hk1, hrun1⟩ := runClocked_step_inv hs hrun hnt
    obtain ⟨f2, k2, hf2, hk2, hrun2⟩ := runClocked_star_inv htail hrun1 hnt
    exact ⟨f2, k2, by omega, by simp at hk1; omega, hrun2⟩
  | _, _, _, .charge hs htail, fuel, k, _, hrun, hnt => by
    obtain ⟨f1, k1, hf1, hk1, hrun1⟩ := runClocked_step_inv hs hrun hnt
    obtain ⟨f2, k2, hf2, hk2, hrun2⟩ := runClocked_star_inv htail hrun1 hnt
    exact ⟨f2, k2, by omega, by simp at hk1; omega, hrun2⟩

private theorem runClocked_star_inv_lt {σ α : Type} {st : σ → Sem.Step σ α}
    {s s' s'' : σ} {b : Bool} {c fuel k : Nat} {r : Sem.Result α}
    (hs : st s = .next s' b) (hstar : Sem.Star st s' c s'')
    (hrun : Sem.runClocked st fuel k s = r) (hnt : r ≠ .timeout) :
    ∃ fuel' k', fuel' < fuel ∧ k = k' + (if b then 1 else 0) + c ∧ Sem.runClocked st fuel' k' s'' = r := by
  obtain ⟨f1, k1, hf1, hk1, hrun1⟩ := runClocked_step_inv hs hrun hnt
  obtain ⟨f2, k2, hf2, hk2, hrun2⟩ := runClocked_star_inv hstar hrun1 hnt
  exact ⟨f2, k2, by omega, by omega, hrun2⟩

private theorem forward_run {l : Layout} {raw : Lir.Program} (hr : ArrStaticFreeRuntime l raw) :
    ∀ fuel k s₁ s₂ r, ArrStateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep raw) fuel k s₁ = r →
      r ≠ .timeout → r ≠ .stuck →
      ∃ k' r₂, Sem.Reaches (Lir.semStep (inlineArrProgram l raw)) s₂ k' r₂ ∧ Sem.Result.Refines Eq r r₂ := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hns
    have hr1 : Sem.Reaches (Lir.semStep raw) s₁ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr1.det (.final hf₁)
      subst heq
      exact ⟨0, _, .final hf₂, Sem.Result.Refines.refl (fun _ => rfl)⟩
    | sync hs₁ hstar₁ hs₂ hstar₂ _ hrel' =>
      obtain ⟨fuel', k', hflt, _, hrun'⟩ := runClocked_star_inv_lt hs₁ hstar₁ hrun hnt
      obtain ⟨k₂, r₂, hreach₂, href⟩ := ih fuel' hflt k' _ _ r hrel' hrun' hnt hns
      exact ⟨_, r₂, reaches_of_star_reuse (Sem.Star.head hs₂ hstar₂) hreach₂, href⟩

private theorem backward_run {l : Layout} {raw : Lir.Program} (hr : ArrStaticFreeRuntime l raw) :
    ∀ fuel k s₁ s₂ r, ArrStateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep (inlineArrProgram l raw)) fuel k s₂ = r →
      r ≠ .timeout → (∀ fail, r ≠ .resource fail) →
      ∃ r₁, r₁ ≠ .timeout ∧ Sem.Reaches (Lir.semStep raw) s₁ (k + 2 * fuel) r₁ := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hnr
    have hfuelPos : 1 ≤ fuel := by
      cases fuel with
      | zero => simp [Sem.runClocked] at hrun; exact absurd hrun.symm hnt
      | succ _ => omega
    have hr2 : Sem.Reaches (Lir.semStep (inlineArrProgram l raw)) s₂ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr2.det (.final hf₂)
      subst heq
      exact ⟨r, hnt, .final hf₁⟩
    | @sync _ s₁'' _ s₂'' b₁ b₂ c₁ c₂ hs₁ hstar₁ hs₂ hstar₂ hchg hrel' =>
      obtain ⟨fuel', k', hflt, hkEq, hrun'⟩ := runClocked_star_inv_lt hs₂ hstar₂ hrun hnt
      obtain ⟨r₁, hr₁nt, hreach₁⟩ := ih fuel' hflt k' s₁'' s₂'' r hrel' hrun' hnt hnr
      have htotal := reaches_of_star_reuse (Sem.Star.head hs₁ hstar₁) hreach₁
      exact ⟨r₁, hr₁nt, htotal.mono hr₁nt (by cases b₁ <;> cases b₂ <;> simp at hchg hkEq ⊢ <;> omega)⟩

theorem inlineArrProgram_sim {l : Layout} {raw : Lir.Program} (hr : ArrStaticFreeRuntime l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (fun k => k + 2 * Lir.fuelFor (inlineArrProgram l raw) k)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineArrProgram l raw) k args mem ctx) := by
  let inl := inlineArrProgram l raw
  have hmain : inl.main = raw.main := rfl
  rcases enter_rel (l := l) (raw := raw) (g := raw.main) (vals := args) with
    ⟨hn₁, hn₂⟩ | ⟨fr₁, fr₂, he₁, he₂, hfr⟩
  · have he1 : ∀ k, Lir.eval raw k args mem ctx = .stuck := fun k => by
      simp [Lir.eval, Lir.State.initial, hn₁]
    have he2 : ∀ k, Lir.eval inl k args mem ctx = .stuck := fun k => by
      simp [Lir.eval, Lir.State.initial, hmain, inl, hn₂]
    exact {
      forward := fun k _ => ⟨k, by rw [he1, he2]; exact .stuck⟩
      timeout := fun k hk => by rw [he1] at hk; cases hk }
  · have hdst₁ : fr₁.dsts = [] := enter_dsts he₁
    let s₁ : Lir.State := { mem, ctx, stack := [fr₁] }
    let s₂ : Lir.State := { mem, ctx, stack := [fr₂] }
    have hinit₁ : Lir.State.initial raw args mem ctx = some s₁ := by simp [Lir.State.initial, he₁, s₁]
    have hinit₂ : Lir.State.initial inl args mem ctx = some s₂ := by simp [Lir.State.initial, hmain, inl, he₂, s₂]
    have hruns₁ := Lir.runs_eval hinit₁
    have hruns₂ := Lir.runs_eval hinit₂
    have hrel : ArrStateRel l raw s₁ s₂ :=
      ⟨rfl, rfl, .cons hfr .nil, fun _ _ h => by cases h; exact hdst₁⟩
    exact {
      forward := fun k hk => by
        by_cases hst : Lir.eval raw k args mem ctx = .stuck
        · exact ⟨0, hst ▸ .stuck⟩
        · have hrun : Sem.runClocked (Lir.semStep raw) (Lir.fuelFor raw k) k s₁ =
              Lir.eval raw k args mem ctx := by rw [Lir.eval_eq, hinit₁]
          obtain ⟨k', r₂, hreach₂, href⟩ := forward_run hr (Lir.fuelFor raw k) k s₁ s₂ _ hrel hrun hk hst
          exact ⟨k', hruns₂.eq hreach₂ ▸ href⟩
      timeout := fun k hk => by
        by_cases hto : Lir.eval inl k args mem ctx = .timeout
        · exact .inl hto
        · by_cases hres : ∃ fail, Lir.eval inl k args mem ctx = .resource fail
          · exact .inr hres
          · have hres' : ∀ fail, Lir.eval inl k args mem ctx ≠ .resource fail := fun fail h => hres ⟨fail, h⟩
            have hrun₂ : Sem.runClocked (Lir.semStep inl) (Lir.fuelFor inl k) k s₂ =
                Lir.eval inl k args mem ctx := by rw [Lir.eval_eq, hinit₂]
            obtain ⟨r₁, hr₁nt, hreach₁⟩ := backward_run hr (Lir.fuelFor inl k) k s₁ s₂ _ hrel hrun₂ hto hres'
            have hto₁ : Sem.Reaches (Lir.semStep raw) s₁ (k + 2 * Lir.fuelFor inl k) .timeout :=
              hk ▸ hruns₁ (k + 2 * Lir.fuelFor inl k)
            exact absurd (hreach₁.det hto₁) hr₁nt }

theorem inlineArrProgram_sim_clock {l : Layout} {raw : Lir.Program} (hr : ArrStaticFreeRuntime l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word)
    {f : Nat → Nat} (hf : ∀ k, k + 2 * Lir.fuelFor (inlineArrProgram l raw) k ≤ f k) :
    Sem.Sim Eq f
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineArrProgram l raw) k args mem ctx) :=
  let hsim := inlineArrProgram_sim hr args mem ctx
  { forward := hsim.forward
    timeout := fun k hk => by
      apply hsim.timeout k
      by_cases h0 : Lir.eval raw (k + 2 * Lir.fuelFor (inlineArrProgram l raw) k) args mem ctx = .timeout
      · exact h0
      · have heq := Lir.eval_mono raw args mem ctx (hf k) h0
        dsimp only at heq; rw [hk] at heq; exact absurd heq.symm h0 }

/-! ## Section 5: Dead `freeDeepArr` pruning (`pruneDeadArrStaticFree_eval_eq`) -/

def stmtCalls : Lir.Stmt → List Nat
  | .call _ g _ => [g]
  | _ => []

def termCalls : Lir.Term → List Nat
  | .tail g _ => [g]
  | _ => []

def blockCalls (b : Lir.Block) : List Nat :=
  (b.body.toList.flatMap stmtCalls) ++ termCalls b.term

def funcCalls (F : Lir.Func) : List Nat :=
  F.blocks.toList.flatMap blockCalls

def NoArrStaticFreeCallsInFunc (l : Layout) (F : Lir.Func) : Prop :=
  ∀ b ∈ F.blocks.toList,
    (∀ rs g as, Lir.Stmt.call rs g as ∈ b.body.toList → isPrunableArrStaticFree l g = false) ∧
    (∀ g as, b.term = .tail g as → isPrunableArrStaticFree l g = false)

theorem noArrStaticFreeCalls_of_funcCalls {l : Layout} {F : Lir.Func}
    (h : ∀ g ∈ funcCalls F, g < l.arrStaticFreeBase) :
    NoArrStaticFreeCallsInFunc l F := by
  intro b hb
  constructor
  · intro rs g as hcall
    have hmem : g ∈ funcCalls F :=
      List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ (List.mem_flatMap.mpr ⟨.call rs g as, hcall, by simp [stmtCalls]⟩)⟩
    have hlt := h g hmem
    simp [isPrunableArrStaticFree]; omega
  · intro g as htail
    have hmem : g ∈ funcCalls F :=
      List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ (by simp [termCalls, htail])⟩
    have hlt := h g hmem
    simp [isPrunableArrStaticFree]; omega

def NoArrStaticFreeCalls (l : Layout) (p : Lir.Program) : Prop :=
  ∀ fi F, l.sourceCount ≤ fi → fi ≠ l.freeDeepArrWrapper →
    p.funcs[fi]? = some F → NoArrStaticFreeCallsInFunc l F

def ArrWrapperOnlyCallsFreeDeepArr (l : Layout) (p : Lir.Program) : Prop :=
  ∀ F, p.funcs[l.freeDeepArrWrapper]? = some F →
    ∀ b ∈ F.blocks.toList,
      (∀ rs g as, Lir.Stmt.call rs g as ∈ b.body.toList → g = l.freeDeepArrProc) ∧
      (∀ g as, b.term = .tail g as → g = l.freeDeepArrProc)

def LiveArrSfFn (l : Layout) (p : Lir.Program) (fi : Nat) : Prop :=
  (isPrunableArrStaticFree l fi = false ∨ (calledArrStaticFree l p).contains fi = true) ∧
  (fi = l.freeDeepArrWrapper → (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains fi = true)

theorem liveArrSfFn_of_not_prunable {l : Layout} {p : Lir.Program} {fi : Nat}
    (hnp : isPrunableArrStaticFree l fi = false) : LiveArrSfFn l p fi :=
  ⟨.inl hnp, fun heq => by
    subst heq
    simp [isPrunableArrStaticFree, Layout.freeDeepArrWrapper] at hnp⟩

private theorem pruneDeadArrStaticFree_main (l : Layout) (p : Lir.Program) :
    (pruneDeadArrStaticFree l p).main = p.main := rfl

@[simp] theorem pruneDeadArrStaticFree_funcs_size (l : Layout) (p : Lir.Program) :
    (pruneDeadArrStaticFree l p).funcs.size = p.funcs.size := by
  simp [pruneDeadArrStaticFree]

private theorem liveArrSfFn_get {l : Layout} {p : Lir.Program} {fi : Nat}
    (h : LiveArrSfFn l p fi) :
    (pruneDeadArrStaticFree l p).funcs[fi]? = p.funcs[fi]? := by
  simp only [pruneDeadArrStaticFree, Array.getElem?_mapIdx]
  cases hf : p.funcs[fi]? with
  | none => rfl
  | some F =>
    simp only [Option.map_some, Option.some.injEq]
    rcases h.1 with hnp | hused
    · simp [hnp]
    · simp [hused]

private theorem natSet_contains_insert_self' (s : Src.NatSet) (k : Nat) :
    (s.insert k).contains k = true := by
  simp [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_self]

private theorem natSet_contains_insert_mono' {s : Src.NatSet} {k g : Nat}
    (h : s.contains g = true) : (s.insert k).contains g = true := by
  by_cases hgk : g = k
  · subst hgk; exact natSet_contains_insert_self' s g
  · simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hgk]; exact h

private theorem stmtCallee_mono' {s : Lir.Stmt} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.stmtCallee s acc).contains g = true := by
  cases s with | call _ _ _ => exact natSet_contains_insert_mono' h | _ => exact h

private theorem termCallee_mono' {t : Lir.Term} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.termCallee t acc).contains g = true := by
  cases t with | tail _ _ => exact natSet_contains_insert_mono' h | _ => exact h

private theorem foldl_stmtCallee_mono' :
    ∀ (ss : List Lir.Stmt) (acc : Src.NatSet) {g : Nat},
      acc.contains g = true → (ss.foldl (fun m s => Prune.stmtCallee s m) acc).contains g = true
  | [], _, _, h => h
  | s :: ss, acc, _, h => foldl_stmtCallee_mono' ss (Prune.stmtCallee s acc) (stmtCallee_mono' h)

private theorem blockCallees_mono' {b : Lir.Block} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.blockCallees b acc).contains g = true :=
  termCallee_mono' (foldl_stmtCallee_mono' b.body.toList acc h)

private theorem foldl_blockCallees_mono' :
    ∀ (bs : List Lir.Block) (acc : Src.NatSet) {g : Nat},
      acc.contains g = true → (bs.foldl (fun m b => Prune.blockCallees b m) acc).contains g = true
  | [], _, _, h => h
  | b :: bs, acc, _, h => foldl_blockCallees_mono' bs (Prune.blockCallees b acc) (blockCallees_mono' h)

private theorem calledByIndices_mono' (p : Lir.Program) :
    ∀ (fs : List Nat) (acc : Src.NatSet) {g : Nat},
      acc.contains g = true → (Prune.calledByIndices fs p acc).contains g = true
  | [], _, _, h => h
  | fi :: fs, acc, _, h => by
    simp only [Prune.calledByIndices, List.foldl_cons]
    cases p.funcs[fi]? with
    | none => exact calledByIndices_mono' p fs acc h
    | some F => exact calledByIndices_mono' p fs (Prune.funcCallees F acc) (foldl_blockCallees_mono' F.blocks.toList acc h)

private theorem foldl_stmtCallee_mem' :
    ∀ (ss : List Lir.Stmt) (acc : Src.NatSet) {rs : List Lir.VReg} {g : Nat} {as : List Lir.Arg},
      Lir.Stmt.call rs g as ∈ ss →
      (ss.foldl (fun m s => Prune.stmtCallee s m) acc).contains g = true
  | [], _, _, _, _, h => nomatch h
  | s :: ss, acc, rs, g, as, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact foldl_stmtCallee_mono' ss _ (natSet_contains_insert_self' acc g)
    · exact foldl_stmtCallee_mem' ss (Prune.stmtCallee s acc) hrest

private theorem foldl_blockCallees_mem_call' :
    ∀ (bs : List Lir.Block) (acc : Src.NatSet) {b : Lir.Block} {rs : List Lir.VReg} {g : Nat} {as : List Lir.Arg},
      b ∈ bs → Lir.Stmt.call rs g as ∈ b.body.toList →
      (bs.foldl (fun m b => Prune.blockCallees b m) acc).contains g = true
  | [], _, _, _, _, _, h, _ => nomatch h
  | b0 :: bs, acc, b, rs, g, as, hb, hs => by
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact foldl_blockCallees_mono' bs _ (termCallee_mono' (foldl_stmtCallee_mem' b.body.toList acc hs))
    · exact foldl_blockCallees_mem_call' bs (Prune.blockCallees b0 acc) hrest hs

private theorem foldl_blockCallees_mem_tail' :
    ∀ (bs : List Lir.Block) (acc : Src.NatSet) {b : Lir.Block} {g : Nat} {as : List Lir.Arg},
      b ∈ bs → b.term = .tail g as →
      (bs.foldl (fun m b => Prune.blockCallees b m) acc).contains g = true
  | [], _, _, _, _, h, _ => nomatch h
  | b0 :: bs, acc, b, g, as, hb, ht => by
    rcases List.mem_cons.mp hb with rfl | hrest
    · refine foldl_blockCallees_mono' bs _ ?_
      simp only [Prune.blockCallees, ht, Prune.termCallee]
      exact natSet_contains_insert_self' _ g
    · exact foldl_blockCallees_mem_tail' bs (Prune.blockCallees b0 acc) hrest ht

private theorem calledByIndices_mem' (p : Lir.Program) :
    ∀ (fs : List Nat) (acc : Src.NatSet) {fi g : Nat} {F : Lir.Func},
      fi ∈ fs → p.funcs[fi]? = some F →
      (∀ m, (Prune.funcCallees F m).contains g = true) →
      (Prune.calledByIndices fs p acc).contains g = true
  | [], _, _, _, _, h, _, _ => nomatch h
  | f0 :: fs, acc, fi, g, F, hmem, hF, hcal => by
    simp only [Prune.calledByIndices, List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [hF]; exact calledByIndices_mono' p fs (Prune.funcCallees F acc) (hcal acc)
    · cases p.funcs[f0]? with
      | none => exact calledByIndices_mem' p fs acc hrest hF hcal
      | some F0 => exact calledByIndices_mem' p fs (Prune.funcCallees F0 acc) hrest hF hcal

private theorem calledArrStaticFree_mono_s1 {l : Layout} {p : Lir.Program} {g : Nat}
    (h : (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains g = true) :
    (calledArrStaticFree l p).contains g = true := by
  unfold calledArrStaticFree
  dsimp only
  split
  · exact calledByIndices_mono' p [l.freeDeepArrWrapper] _ h
  · exact h

private theorem liveArrSfFn_callee {l : Layout} {p : Lir.Program}
    (hno : NoArrStaticFreeCalls l p) (hw : ArrWrapperOnlyCallsFreeDeepArr l p)
    {fi g : Nat} {F : Lir.Func}
    (hlive : LiveArrSfFn l p fi) (hF : p.funcs[fi]? = some F)
    (hcal : ∀ m, (Prune.funcCallees F m).contains g = true)
    (hnotPrun : NoArrStaticFreeCallsInFunc l F → isPrunableArrStaticFree l g = false)
    (honlyProc : (∀ b ∈ F.blocks.toList,
      (∀ rs g' as, Lir.Stmt.call rs g' as ∈ b.body.toList → g' = l.freeDeepArrProc) ∧
      (∀ g' as, b.term = .tail g' as → g' = l.freeDeepArrProc)) → g = l.freeDeepArrProc) :
    LiveArrSfFn l p g := by
  by_cases hsrc : fi < l.sourceCount
  · have hs1 : (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains g = true :=
      calledByIndices_mem' p (List.range l.sourceCount) .leaf (List.mem_range.mpr hsrc) hF hcal
    exact ⟨.inr (calledArrStaticFree_mono_s1 hs1), fun _ => hs1⟩
  · by_cases hwrap : fi = l.freeDeepArrWrapper
    · have hs1 := hlive.2 hwrap
      have hF' : p.funcs[l.freeDeepArrWrapper]? = some F := hwrap ▸ hF
      have hgeq : g = l.freeDeepArrProc := honlyProc (hw F hF')
      have hs1' : (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains l.freeDeepArrWrapper = true :=
        hwrap ▸ hs1
      have hused : (calledArrStaticFree l p).contains g = true := by
        unfold calledArrStaticFree
        simp only [hs1', ↓reduceIte]
        exact calledByIndices_mem' p [l.freeDeepArrWrapper] _ (by simp) hF' hcal
      refine ⟨.inr hused, fun heq => ?_⟩
      exfalso; rw [hgeq] at heq
      simp [Layout.freeDeepArrProc, Layout.freeDeepArrWrapper] at heq
    · have hnp := hnotPrun (hno fi F (Nat.le_of_not_lt hsrc) hwrap hF)
      exact liveArrSfFn_of_not_prunable hnp

def GoodArrSfState (l : Layout) (p : Lir.Program) (s : Lir.State) : Prop :=
  ∀ fr ∈ s.stack, LiveArrSfFn l p fr.fn

private theorem enter_eq_of_get_eq' {p q : Lir.Program} {g : Nat} {vals : List Lir.Word}
    (h : q.funcs[g]? = p.funcs[g]?) : Lir.enter q g vals = Lir.enter p g vals := by
  simp [Lir.enter, h]

private theorem enter_fn' {p : Lir.Program} {g : Nat} {vals : List Lir.Word} {fr : Lir.Frame}
    (h : Lir.enter p g vals = some fr) : fr.fn = g := by
  simp only [Lir.enter, bind, Option.bind] at h
  cases hF : p.funcs[g]? with
  | none => rw [hF] at h; cases h
  | some F =>
    rw [hF] at h; dsimp only at h
    cases hbp : Lir.bindParams {} F.params vals with
    | none => rw [hbp] at h; cases h
    | some ρ => rw [hbp] at h; cases h; rfl

private theorem takeEdge_goodArrSf {l : Layout} {p : Lir.Program} {F : Lir.Func}
    {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame} {rest : List Lir.Frame}
    {ρ : Lir.Env} {e : Lir.Edge} {s' : Lir.State} {chg : Bool}
    (hgood : GoodArrSfState l p { mem, ctx, stack := fr :: rest })
    (h : Lir.takeEdge F { mem, ctx, stack := fr :: rest } fr rest ρ e = .next s' chg) :
    GoodArrSfState l p s' := by
  unfold Lir.takeEdge at h
  cases hTB : F.blocks[e.target]? with
  | none => simp [hTB] at h
  | some TB =>
    simp only [hTB] at h
    cases hev : Lir.evalArgs ρ e.args with
    | none => simp [hev] at h
    | some vals =>
      simp only [hev] at h
      cases hbp : Lir.bindParams ρ TB.params vals with
      | none => simp [hbp] at h
      | some ρ' =>
        simp only [hbp, Lir.Step.next.injEq] at h
        obtain ⟨rfl, _⟩ := h
        intro fr' hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hgood fr (List.mem_cons_self ..)
        · exact hgood fr' (List.mem_cons_of_mem fr hrest)

theorem pruneDeadArrStaticFree_step {l : Layout} {p : Lir.Program}
    (hno : NoArrStaticFreeCalls l p) (hw : ArrWrapperOnlyCallsFreeDeepArr l p) {s : Lir.State}
    (hgood : GoodArrSfState l p s) :
    Lir.step (pruneDeadArrStaticFree l p) s = Lir.step p s ∧
    (∀ s' chg, Lir.step p s = .next s' chg → GoodArrSfState l p s') := by
  let pruned := pruneDeadArrStaticFree l p
  change Lir.step pruned s = Lir.step p s ∧
    (∀ s' chg, Lir.step p s = .next s' chg → GoodArrSfState l p s')
  cases hstack : s.stack with
  | nil => exact ⟨by simp [Lir.step, hstack], fun _ _ h => by simp [Lir.step, hstack] at h⟩
  | cons fr rest =>
    have hfrLive : LiveArrSfFn l p fr.fn := hgood fr (by rw [hstack]; exact List.mem_cons_self ..)
    have hfr : pruned.funcs[fr.fn]? = p.funcs[fr.fn]? := liveArrSfFn_get hfrLive
    have hgood' : GoodArrSfState l p { s with stack := fr :: rest } :=
      fun x hx => hgood x (by rw [hstack]; exact hx)
    cases hF : p.funcs[fr.fn]? with
    | none => exact ⟨by simp [Lir.step, hstack, hfr, hF], fun _ _ h => by simp [Lir.step, hstack, hF] at h⟩
    | some F =>
      cases hb : F.blocks[fr.label]? with
      | none => exact ⟨by simp [Lir.step, hstack, hfr, hF, hb], fun _ _ h => by simp [Lir.step, hstack, hF, hb] at h⟩
      | some b =>
        have hbMem : b ∈ F.blocks.toList := by rw [← Array.getElem?_toList] at hb; exact List.mem_of_getElem? hb
        by_cases hpos : fr.pos < b.body.size
        · have hsMem : b.body[fr.pos] ∈ b.body.toList := Array.getElem_mem_toList hpos
          cases hstmt : b.body[fr.pos] with
          | call rs g as =>
            have hgLive : LiveArrSfFn l p g :=
              liveArrSfFn_callee hno hw hfrLive hF
                (fun m => foldl_blockCallees_mem_call' F.blocks.toList m hbMem (hstmt ▸ hsMem))
                (fun h => (h b hbMem).1 rs g as (hstmt ▸ hsMem))
                (fun h => (h b hbMem).1 rs g as (hstmt ▸ hsMem))
            have hgEq : pruned.funcs[g]? = p.funcs[g]? := liveArrSfFn_get hgLive
            have hbind : (Lir.evalArgs fr.env as >>= Lir.enter pruned g) =
                (Lir.evalArgs fr.env as >>= Lir.enter p g) := by
              cases Lir.evalArgs fr.env as with | none => rfl | some vals => exact enter_eq_of_get_eq' hgEq
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hstmt, hbind]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hstmt] at hstep
              cases hev : Lir.evalArgs fr.env as with
              | none => simp [hev] at hstep
              | some vals =>
                simp only [hev, bind, Option.bind] at hstep
                cases hent : Lir.enter p g vals with
                | none => simp [hent] at hstep
                | some callee =>
                  simp only [hent, Lir.Step.next.injEq] at hstep
                  obtain ⟨rfl, _⟩ := hstep
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · rw [enter_fn' hent]; exact hgLive
                  · rcases List.mem_cons.mp hx1 with rfl | hx2
                    · exact hfrLive
                    · exact hgood' x (List.mem_cons_of_mem fr hx2)
          | assign _ _ | limb _ _ _ | store _ _ _ =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hstmt]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hstmt] at hstep
              cases hex : (b.body[fr.pos]'hpos).exec fr.env s.mem s.ctx with
              | none => rw [hstmt] at hex; simp [hex] at hstep
              | some pm =>
                rw [hstmt] at hex; simp only [hex, Lir.Step.next.injEq] at hstep
                obtain ⟨rfl, _⟩ := hstep
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hrest
                · exact hfrLive
                · exact hgood' y (List.mem_cons_of_mem fr hrest)
        · cases hterm : b.term with
          | jump e =>
            exact ⟨by simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm],
              fun _ _ hstep => by
                simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
                exact takeEdge_goodArrSf hgood' hstep⟩
          | br c w a b' t e =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases ha : a.eval fr.env with
              | none => simp [ha] at hstep
              | some va =>
                cases hb' : b'.eval fr.env with
                | none => simp [ha, hb'] at hstep
                | some vb => simp only [ha, hb'] at hstep; exact takeEdge_goodArrSf hgood' hstep
          | brOvf o x a b' ok ovf =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases ha : a.eval fr.env with
              | none => simp [ha] at hstep
              | some va =>
                cases hb' : b'.eval fr.env with
                | none => simp [ha, hb'] at hstep
                | some vb => simp only [ha, hb'] at hstep; exact takeEdge_goodArrSf hgood' hstep
          | ret as =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases hev : Lir.evalArgs fr.env as with
              | none => simp [hev] at hstep
              | some vals =>
                simp only [hev] at hstep
                cases rest with
                | nil => cases hstep
                | cons caller rest' =>
                  cases hbp : Lir.bindParams caller.env caller.dsts vals with
                  | none => simp [hbp] at hstep
                  | some ρ =>
                    simp only [hbp, Lir.Step.next.injEq] at hstep
                    obtain ⟨rfl, _⟩ := hstep
                    intro y hy
                    rcases List.mem_cons.mp hy with rfl | hrest
                    · exact hgood' caller (List.mem_cons_of_mem fr (List.mem_cons_self ..))
                    · exact hgood' y (List.mem_cons_of_mem fr (List.mem_cons_of_mem caller hrest))
          | tail g as =>
            have hgLive : LiveArrSfFn l p g :=
              liveArrSfFn_callee hno hw hfrLive hF
                (fun m => foldl_blockCallees_mem_tail' F.blocks.toList m hbMem hterm)
                (fun h => (h b hbMem).2 g as hterm)
                (fun h => (h b hbMem).2 g as hterm)
            have hgEq : pruned.funcs[g]? = p.funcs[g]? := liveArrSfFn_get hgLive
            have hbind : (Lir.evalArgs fr.env as >>= Lir.enter pruned g) =
                (Lir.evalArgs fr.env as >>= Lir.enter p g) := by
              cases Lir.evalArgs fr.env as with | none => rfl | some vals => exact enter_eq_of_get_eq' hgEq
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm, hbind]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases hev : Lir.evalArgs fr.env as with
              | none => simp [hev] at hstep
              | some vals =>
                simp only [hev, bind, Option.bind] at hstep
                cases hent : Lir.enter p g vals with
                | none => simp [hent] at hstep
                | some callee =>
                  simp only [hent, Lir.Step.next.injEq] at hstep
                  obtain ⟨rfl, _⟩ := hstep
                  intro y hy
                  rcases List.mem_cons.mp hy with rfl | hrest
                  · rw [enter_fn' hent]; exact hgLive
                  · exact hgood' y (List.mem_cons_of_mem fr hrest)
          | fail _ | trap =>
            exact ⟨by simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm],
              fun _ _ hstep => by simp [Lir.step, hstack, hF, hb, hpos, hterm] at hstep⟩

theorem pruneDeadArrStaticFree_reaches {l : Layout} {p : Lir.Program}
    (hno : NoArrStaticFreeCalls l p) (hw : ArrWrapperOnlyCallsFreeDeepArr l p)
    {s : Lir.State} {k : Nat} {r : Sem.Result (List Lir.Word × X86.Memory)}
    (hreach : Sem.Reaches (Lir.semStep p) s k r) (hgood : GoodArrSfState l p s) :
    Sem.Reaches (Lir.semStep (pruneDeadArrStaticFree l p)) s k r := by
  induction hreach with
  | @final s0 _ _ hf =>
    obtain ⟨hstepEq, _⟩ := pruneDeadArrStaticFree_step hno hw hgood
    exact .final (by simp [Lir.semStep, hstepEq]; exact hf)
  | @free s0 _ _ _ hs _ ih =>
    obtain ⟨hstepEq, hnext⟩ := pruneDeadArrStaticFree_step hno hw hgood
    have hsem : Lir.semStep (pruneDeadArrStaticFree l p) s0 = Lir.semStep p s0 := by simp [Lir.semStep, hstepEq]
    exact .free (hsem.trans hs) (ih (hnext _ false (Lir.semStep_next.mp hs)))
  | @charge s0 _ _ _ hs _ ih =>
    obtain ⟨hstepEq, hnext⟩ := pruneDeadArrStaticFree_step hno hw hgood
    have hsem : Lir.semStep (pruneDeadArrStaticFree l p) s0 = Lir.semStep p s0 := by simp [Lir.semStep, hstepEq]
    exact .charge (hsem.trans hs) (ih (hnext _ true (Lir.semStep_next.mp hs)))
  | @timeout s0 _ hs =>
    obtain ⟨hstepEq, _⟩ := pruneDeadArrStaticFree_step hno hw hgood
    have hsem : Lir.semStep (pruneDeadArrStaticFree l p) s0 = Lir.semStep p s0 := by simp [Lir.semStep, hstepEq]
    exact .timeout (hsem.trans hs)

theorem pruneDeadArrStaticFree_eval_eq {l : Layout} {p : Lir.Program}
    (hno : NoArrStaticFreeCalls l p) (hw : ArrWrapperOnlyCallsFreeDeepArr l p)
    (hmain : LiveArrSfFn l p p.main)
    (k : Nat) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval (pruneDeadArrStaticFree l p) k args mem ctx = Lir.eval p k args mem ctx := by
  let pruned := pruneDeadArrStaticFree l p
  change Lir.eval pruned k args mem ctx = Lir.eval p k args mem ctx
  have hmainGet : pruned.funcs[p.main]? = p.funcs[p.main]? := liveArrSfFn_get hmain
  cases hent : Lir.enter p p.main args with
  | none =>
    have hent' : Lir.enter pruned pruned.main args = none := by
      rw [pruneDeadArrStaticFree_main, enter_eq_of_get_eq' hmainGet, hent]
    simp [Lir.eval, Lir.State.initial, hent, hent']
  | some fr =>
    have hent' : Lir.enter pruned pruned.main args = some fr := by
      rw [pruneDeadArrStaticFree_main, enter_eq_of_get_eq' hmainGet, hent]
    let s : Lir.State := { mem, ctx, stack := [fr] }
    have hinit : Lir.State.initial p args mem ctx = some s := by simp [Lir.State.initial, hent, s]
    have hinit' : Lir.State.initial pruned args mem ctx = some s := by simp [Lir.State.initial, hent', s]
    have hgood : GoodArrSfState l p s := fun x hx => by
      simp only [s, List.mem_singleton] at hx; subst hx; rw [enter_fn' hent]; exact hmain
    have hreach := pruneDeadArrStaticFree_reaches hno hw (Lir.runs_eval hinit k) hgood
    exact (Lir.runs_eval hinit').eq hreach

end IxCC.Cfg.Rc.StaticFree

import IxCC.Xv.Select.SinkJump
import IxCC.Xv.Select.Proof.XvSteps
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Correctness of Sole-Predecessor Straight-Line Block Sinking (`Xv.Select.Proof.SinkJump`)

Proves `optFunc_spec`, `optProgram_eval_eq`, and `optProgram_sim` (`Sem.Sim Eq id`)
for `IxCC.Xv.Select.SinkJump.optProgram`.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof.SinkJump

open IxCC.X86 (Memory)
open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.Xv
open IxCC.Xv.Select.SinkJump

/-! ## 1. Auxiliary list relation and `execXmmSeq` -/

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {xs ys}, ListRel R xs ys → ListRel S xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => .cons (h _ _ hab) (hrest.imp h)

private def execXmmSeq (ext : ExternSpec.ExternEnv) (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word) :
    List (Inst VReg) → Option (Env × X86.Xmms × Memory)
  | [] => some (ρ, xmms, mem)
  | i :: is => do
      let (ρ', xmms', mem') ← Inst.execXmm ρ xmms mem ctx i ext
      execXmmSeq ext ρ' xmms' mem' ctx is

private theorem execXmmSeq_append {ext : ExternSpec.ExternEnv} {ρ ρ' : Env} {xmms xmms' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} :
    ∀ {is js : List (Inst VReg)},
      execXmmSeq ext ρ xmms mem ctx is = some (ρ', xmms', mem') →
      execXmmSeq ext ρ xmms mem ctx (is ++ js) = execXmmSeq ext ρ' xmms' mem' ctx js
  | [], _, h => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | i :: is, js, h => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := h
      simp only [List.cons_append, execXmmSeq, bind, h1, Option.bind_some]
      exact execXmmSeq_append hrest

private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem step_noncall_eq {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size)
    (hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match Inst.execXmm fr.env xmms mem ctx (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
      | some (ρ, xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases hi : blk.body[fr.pos]'hlt with
  | call g vs rs => exact absurd hi (hnc g vs rs)
  | _ => rfl

private theorem execXmmSeq_star {q : VProgram} {xf : Func VReg} {xb : Block VReg}
    {fr : Frame} {rest : List Frame} {ctx : Word}
    (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb) :
    ∀ (is A B : List (Inst VReg)) (fr₀ : Frame) (xmms₀ xmms' : X86.Xmms)
      (mem₀ mem' : Memory) (σ' : Env),
      fr₀.fn = fr.fn → fr₀.label = fr.label →
      xb.body.toList = A ++ is ++ B →
      (∀ i ∈ is, ∀ g vs rs, i ≠ .call g vs rs) →
      fr₀.pos = A.length →
      execXmmSeq (ExternSpec.defaultEnv q.externs) fr₀.env xmms₀ mem₀ ctx is = some (σ', xmms', mem') →
      Sem.Star (Xv.step q)
        { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr₀ with pos := A.length + is.length, env := σ' } :: rest }
  | [], A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', _, _, _, _, hpos, hx => by
      simp only [execXmmSeq, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨fn₀, l₀, p₀, e₀, d₀⟩ := fr₀
      simp only at hpos ⊢; subst hpos
      exact .refl _
  | i :: is, A, B, fr₀, xmms₀, xmms', mem₀, mem', σ', hfn, hl, hbody, hnc, hpos, hx => by
      simp only [execXmmSeq, bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨ρ1, xm1, m1⟩, h1, hrest⟩ := hx
      have hlt : fr₀.pos < xb.body.size := by
        have := congrArg List.length hbody
        simp only [Array.length_toList, List.length_append, List.length_cons] at this
        omega
      have hget : xb.body[fr₀.pos]'hlt = i := by
        have h1' : xb.body.toList[fr₀.pos]? = some i := by rw [hbody, hpos]; simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1'
        exact Option.some.inj h1'
      have hnc0 : ∀ g vs rs, xb.body[fr₀.pos]'hlt ≠ .call g vs rs := by
        rw [hget]; exact hnc i (.head _)
      have hstep : Xv.step q { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } =
          .next { mem := m1, ctx, xmms := xm1, stack := { fr₀ with pos := fr₀.pos + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (by rw [hfn]; exact hf) (by rw [hl]; exact hb) hlt hnc0, hget, h1]
      have htail := execXmmSeq_star (rest := rest) hf hb is (A ++ [i]) B
        { fr₀ with pos := fr₀.pos + 1, env := ρ1 } xm1 xmms' m1 mem' σ' hfn hl
        (by rw [hbody]; simp) (fun j hj => hnc j (.tail _ hj)) (by simp [hpos]) hrest
      have hfrEq : ({ { fr₀ with pos := fr₀.pos + 1, env := ρ1 } with pos := (A ++ [i]).length + is.length, env := σ' } : Frame) =
          { fr₀ with pos := A.length + (i :: is).length, env := σ' } := by
        simp; omega
      rw [hfrEq] at htail
      exact Sem.Star.free hstep htail

private theorem step_lt_ne_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {blk : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some blk)
    (hlt : fr.pos < blk.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .done v) ∧
    (∀ r, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .fail r) ∧
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .trap := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  split
  · split <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩
  · split <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩

private theorem takeEdge_ne_final {f : Func VReg} {s : Xv.State} {fr : Frame} {rest : List Frame} {ρ : Env} {e : Edge VReg} :
    (∀ v, Xv.takeEdge f s fr rest ρ e ≠ .done v) ∧
    (∀ r, Xv.takeEdge f s fr rest ρ e ≠ .fail r) ∧
    Xv.takeEdge f s fr rest ρ e ≠ .trap := by
  unfold Xv.takeEdge
  split
  · split <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩

/-! ## 2. Function specification for `optFunc` -/

private structure PairSpec (f f' : Func VReg) (src dst : Label) (bSrc bDst : Block VReg) : Prop where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv
  size : f'.blocks.size = f.blocks.size
  ne : src ≠ dst
  dstNeZero : dst ≠ 0
  getSrc : f.blocks[src]? = some bSrc
  getDst : f.blocks[dst]? = some bDst
  noCall : ∀ i ∈ bSrc.body.toList, ∀ g vs rs, i ≠ .call g vs rs
  srcTerm : bSrc.term = .jmp { target := dst, args := [] }
  dstParams : bDst.params = []
  uniqPred : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → ∀ e ∈ b.term.edges, e.target = dst → l = src
  getSrc' : f'.blocks[src]? = some { bSrc with body := #[] }
  getDst' : f'.blocks[dst]? = some { bDst with body := bSrc.body ++ bDst.body }
  getOther : ∀ l, l ≠ src → l ≠ dst → f'.blocks[l]? = f.blocks[l]?

private inductive FuncOpt (f f' : Func VReg) : Prop
  | same (h : f' = f) : FuncOpt f f'
  | sunk (src dst : Label) (bSrc bDst : Block VReg) (h : PairSpec f f' src dst bSrc bDst) : FuncOpt f f'

private theorem FuncOpt.params {f f' : Func VReg} (hf : FuncOpt f f') : f'.params = f.params := by
  cases hf with | same h => rw [h] | sunk _ _ _ _ h => exact h.params

private theorem PairSpec.getParams {f f' : Func VReg} {src dst : Label} {bSrc bDst : Block VReg}
    (h : PairSpec f f' src dst bSrc bDst) (l : Label) (b : Block VReg) (hb : f.blocks[l]? = some b) :
    ∃ b', f'.blocks[l]? = some b' ∧ b'.params = b.params := by
  by_cases hs : l = src
  · subst hs; rw [h.getSrc] at hb; cases hb; exact ⟨_, h.getSrc', rfl⟩
  · by_cases hd : l = dst
    · subst hd; rw [h.getDst] at hb; cases hb; exact ⟨_, h.getDst', rfl⟩
    · exact ⟨b, by rw [h.getOther l hs hd, hb], rfl⟩

private theorem funcOpt_of_optFunc (f : Func VReg) : FuncOpt f (optFunc f) := by
  unfold optFunc
  cases hf : findPair? f with
  | none => exact .same rfl
  | some pair =>
      rcases pair with ⟨src, dst⟩
      by_cases hv : validPair f src dst = true
      · simp only [hv, ↓reduceIte]
        unfold validPair at hv
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨hne, hdst0⟩, hsrcLt⟩, hdstLt⟩, hrest⟩ := hv
        cases hSrc : f.blocks[src]? with
        | none => simp [hSrc] at hrest
        | some bSrc =>
            cases hDst : f.blocks[dst]? with
            | none => simp [hSrc, hDst] at hrest
            | some bDst =>
                simp only [hSrc, hDst, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hrest
                obtain ⟨⟨⟨⟨_, hnoCall⟩, hterm⟩, hparams⟩, huniq⟩ := hrest
                have hnoCall' : ∀ i ∈ bSrc.body.toList, ∀ g vs rs, i ≠ .call g vs rs := by
                  intro i hi g vs rs hc; subst hc
                  have := hnoCall (.call g vs rs) hi; simp [instIsCall] at this
                have huniq' : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b →
                    ∀ e ∈ b.term.edges, e.target = dst → l = src := by
                  intro l b hb e he ht
                  have hlt : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
                  unfold uniquePred at huniq
                  have h1 := List.all_eq_true.1 huniq l (List.mem_range.2 hlt)
                  simp only [hb, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
                  rcases h1 e he with hne' | heq
                  · exact absurd ht hne'
                  · exact heq
                have happ : applyPair f src dst =
                    { f with blocks := (f.blocks.toList.zipIdx.map fun (b, l) =>
                        if l == src then { bSrc with body := #[] }
                        else if l == dst then { bDst with body := bSrc.body ++ bDst.body }
                        else b).toArray } := by
                  unfold applyPair; simp [hSrc, hDst]
                refine .sunk src dst bSrc bDst
                  { params := by rw [happ]
                    results := by rw [happ]
                    conv := by rw [happ]
                    size := by rw [happ]; simp
                    ne := hne
                    dstNeZero := hdst0
                    getSrc := hSrc
                    getDst := hDst
                    noCall := hnoCall'
                    srcTerm := hterm
                    dstParams := hparams
                    uniqPred := huniq'
                    getSrc' := by
                      rw [happ, ← Array.getElem?_toList]
                      have hbl : f.blocks.toList[src]? = some bSrc := by simpa using hSrc
                      simp [List.getElem?_map, List.getElem?_zipIdx, hbl]
                    getDst' := by
                      rw [happ, ← Array.getElem?_toList]
                      have hbl : f.blocks.toList[dst]? = some bDst := by simpa using hDst
                      simp [List.getElem?_map, List.getElem?_zipIdx, hbl, Ne.symm hne]
                    getOther := fun l hls hld => by
                      rw [happ, ← Array.getElem?_toList]
                      cases hbl : f.blocks[l]? with
                      | none =>
                          have hlt : ¬ l < f.blocks.size := by
                            intro h; rw [Array.getElem?_eq_getElem h] at hbl; cases hbl
                          simp [hlt]
                      | some b =>
                          have hbl' : f.blocks.toList[l]? = some b := by simpa using hbl
                          simp [List.getElem?_map, List.getElem?_zipIdx, hbl', hls, hld] }
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]; exact .same rfl

/-! ## 3. Simulation relation and lock-step proof -/

private def FrameRel (q : VProgram) (isTop : Bool) (mem₁ mem₂ : Memory)
    (xmms₁ xmms₂ : X86.Xmms) (ctx : Word) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgram q).funcs[fr'.fn]? = some f' ∧
    ((f' = f ∧ fr' = fr ∧ (isTop = true → mem₁ = mem₂ ∧ xmms₁ = xmms₂)) ∨
     (∃ src dst bSrc bDst, PairSpec f f' src dst bSrc bDst ∧
       ((fr.label ≠ src ∧ fr.label ≠ dst ∧ fr' = fr ∧
         (isTop = true → mem₁ = mem₂ ∧ xmms₁ = xmms₂)) ∨
        (isTop = true ∧ fr.label = src ∧ fr.pos ≤ bSrc.body.size ∧ fr'.pos = 0 ∧
         execXmmSeq (ExternSpec.defaultEnv q.externs) fr'.env xmms₂ mem₂ ctx (bSrc.body.toList.take fr.pos) = some (fr.env, xmms₁, mem₁)) ∨
        (fr.label = dst ∧ fr'.pos = bSrc.body.size + fr.pos ∧ fr'.env = fr.env ∧
         (isTop = true → mem₁ = mem₂ ∧ xmms₁ = xmms₂)))))

private def StackRel (q : VProgram) (mem₁ mem₂ : Memory) (xmms₁ xmms₂ : X86.Xmms)
    (ctx : Word) : List Frame → List Frame → Prop
  | [], [] => True
  | fr :: rest, fr' :: rest' =>
      FrameRel q true mem₁ mem₂ xmms₁ xmms₂ ctx fr fr' ∧
      ListRel (FrameRel q false mem₁ mem₂ xmms₁ xmms₂ ctx) rest rest'
  | _, _ => False

private def StateRel (q : VProgram) (s₁ s₂ : Xv.State) : Prop :=
  s₂.ctx = s₁.ctx ∧
  (s₁.stack = [] → s₂.stack = [] ∧ s₁.mem = s₂.mem ∧ s₁.xmms = s₂.xmms) ∧
  StackRel q s₁.mem s₂.mem s₁.xmms s₂.xmms s₁.ctx s₁.stack s₂.stack

private theorem frameRel_false_irrel {q : VProgram} {m1 m2 m1' m2' : Memory}
    {x1 x2 x1' x2' : X86.Xmms} {ctx : Word} {fr fr' : Frame}
    (h : FrameRel q false m1 m2 x1 x2 ctx fr fr') :
    FrameRel q false m1' m2' x1' x2' ctx fr fr' := by
  obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcases⟩ := h
  refine ⟨hfn, hl, hd, f, f', hfq, hfq', ?_⟩
  rcases hcases with ⟨hfe, hfr, _⟩ | ⟨src, dst, bSrc, bDst, hps, hpos⟩
  · exact .inl ⟨hfe, hfr, (fun hc => nomatch hc)⟩
  · refine .inr ⟨src, dst, bSrc, bDst, hps, ?_⟩
    rcases hpos with ⟨h1, h2, h3, _⟩ | ⟨ht, _⟩ | ⟨h1, h2, h3, _⟩
    · exact .inl ⟨h1, h2, h3, (fun hc => nomatch hc)⟩
    · cases ht
    · exact .inr (.inr ⟨h1, h2, h3, (fun hc => nomatch hc)⟩)

private theorem stackRel_false_irrel {q : VProgram} {m1 m2 m1' m2' : Memory}
    {x1 x2 x1' x2' : X86.Xmms} {ctx : Word} {rest rest' : List Frame}
    (h : ListRel (FrameRel q false m1 m2 x1 x2 ctx) rest rest') :
    ListRel (FrameRel q false m1' m2' x1' x2' ctx) rest rest' :=
  h.imp fun _ _ hfr => frameRel_false_irrel hfr

private theorem enter_rel {q : VProgram} {g : FunId} {vals : List Word} {callee : Frame}
    (mem : Memory) (xmms : X86.Xmms) (ctx : Word) (he : Xv.enter q g vals = some callee) :
    Xv.enter (optProgram q) g vals = some callee ∧
    FrameRel q true mem mem xmms xmms ctx callee callee := by
  unfold Xv.enter at he ⊢
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨f, hfg, ρ, hbp, rfl⟩ := he
  have hfg' : (optProgram q).funcs[g]? = some (optFunc f) := by
    simp [optProgram, Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.1 hfg).1,
      show f = q.funcs[g]'(Array.getElem?_eq_some_iff.1 hfg).1 from
        (Array.getElem?_eq_some_iff.1 hfg).2.symm]
  have hf := funcOpt_of_optFunc f
  refine ⟨by simp [hfg', hf.params, hbp], rfl, rfl, rfl, f, optFunc f, hfg, hfg', ?_⟩
  cases hf with
  | same h => exact .inl ⟨h, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | sunk src dst bSrc bDst hps =>
      refine .inr ⟨src, dst, bSrc, bDst, hps, ?_⟩
      by_cases h0 : (0 : Label) = src
      · refine .inr (.inl ⟨rfl, h0, Nat.zero_le _, rfl, by simp [execXmmSeq]⟩)
      · exact .inl ⟨h0, hps.dstNeZero.symm, rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem resume_caller_rel {q : VProgram} {m0 m0' mem : Memory}
    {x0 x0' xmms : X86.Xmms} {ctx : Word} {c c' : Frame} {vals : List Word} {ρ : Env}
    (hc : FrameRel q false m0 m0' x0 x0' ctx c c')
    (hbp : Lir.bindParams c.env c.dsts vals = some ρ) :
    Lir.bindParams c'.env c'.dsts vals = some ρ ∧
    FrameRel q true mem mem xmms xmms ctx { c with env := ρ, dsts := [] } { c' with env := ρ, dsts := [] } := by
  obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcases⟩ := hc
  rcases hcases with ⟨hfeq, hfreq, _⟩ | ⟨src, dst, bSrc, bDst, hps, hpos⟩
  · rcases hfreq.symm with rfl
    exact ⟨hbp, rfl, rfl, rfl, f, f', hfq, hfq', .inl ⟨hfeq, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rcases hpos with ⟨h1, h2, hfreq, _⟩ | ⟨ht, _⟩ | ⟨h1, h2, henv, _⟩
    · rcases hfreq.symm with rfl
      exact ⟨hbp, rfl, rfl, rfl, f, f', hfq, hfq',
        .inr ⟨src, dst, bSrc, bDst, hps, .inl ⟨h1, h2, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩⟩
    · cases ht
    · rw [henv, hd]
      exact ⟨hbp, hfn, hl, rfl, f, f', hfq, hfq',
        .inr ⟨src, dst, bSrc, bDst, hps, .inr (.inr ⟨h1, h2, rfl, fun _ => ⟨rfl, rfl⟩⟩)⟩⟩

private theorem takeEdge_nonSrc {q : VProgram} {f f' : Func VReg} {src dst : Label} {bSrc bDst : Block VReg}
    (hps : PairSpec f f' src dst bSrc bDst)
    {s₁ s₂ : Xv.State} {fr fr' : Frame} {rest rest' : List Frame} {ρ : Env} {e : Edge VReg}
    {s₁' : Xv.State} {tk : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem) (hxm : s₁.xmms = s₂.xmms)
    (hnotDst : e.target ≠ dst)
    (hrest : ListRel (FrameRel q false s₁.mem s₂.mem s₁.xmms s₂.xmms s₁.ctx) rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' tk) :
    ∃ s₂', Xv.takeEdge f' s₂ fr' rest' ρ e = .next s₂' tk ∧ StateRel q s₁' s₂' := by
  unfold Xv.takeEdge at hs ⊢
  cases hra : readAll ρ e.args with
  | none => simp [hra] at hs
  | some vals =>
      rw [hra] at hs
      cases htb : f.blocks[e.target]? with
      | none => simp [htb] at hs
      | some tb =>
          rw [htb] at hs
          obtain ⟨tb', htb', hparams⟩ := hps.getParams e.target tb htb
          rw [htb']; simp only [hparams]
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hs
          | some ρ₁ =>
              simp only [hbp, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              refine ⟨{ s₂ with stack := { fr' with label := e.target, pos := 0, env := ρ₁ } :: rest' },
                by simp [hl], hctx, (by simp), ?_, stackRel_false_irrel hrest⟩
              refine ⟨hfn, rfl, hd, f, f', hfq, hfq', .inr ⟨src, dst, bSrc, bDst, hps, ?_⟩⟩
              by_cases hts : e.target = src
              · refine .inr (.inl ⟨rfl, hts, Nat.zero_le _, rfl, by simp [hmem, hxm, execXmmSeq]⟩)
              · refine .inl ⟨hts, hnotDst, ?_, fun _ => ⟨hmem, hxm⟩⟩
                cases fr; cases fr'; simp_all

private theorem step_term_sunk {q : VProgram} {f f' : Func VReg} {src dst : Label} {bSrc bDst : Block VReg}
    (hps : PairSpec f f' src dst bSrc bDst)
    {b b' : Block VReg} {fr fr' : Frame} {rest rest' : List Frame}
    {ctx₁ : Word} {xmms₁ : X86.Xmms} {mem₁ : Memory} {s₁' : Xv.State} {tk : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (henv : fr'.env = fr.env) (hnotSrc : fr.label ≠ src)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hterm : b'.term = b.term)
    (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
    (hrest : ListRel (FrameRel q false mem₁ mem₁ xmms₁ xmms₁ ctx₁) rest rest')
    (hs : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s₁' tk) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr' :: rest' } tk.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  unfold Xv.step at hs
  simp only [hfq, hb, hnotLt, ↓reduceDIte] at hs
  cases ht : b.term with
  | jmp e =>
      simp only [ht] at hs
      have hneDst : e.target ≠ dst := fun h => hnotSrc (hps.uniqPred fr.label b hb e (by simp [ht, Term.edges]) h)
      obtain ⟨s₂', hte', hrel'⟩ :=
        takeEdge_nonSrc hps (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
          (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr' :: rest' })
          hfn hl hd hfq hfq' rfl rfl rfl hneDst hrest hs
      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
      unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, henv]; exact hte'
  | jcc p pargs defs c t e =>
      simp only [ht] at hs
      cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
      | none => simp [hj] at hs
      | some res =>
          rcases res with ⟨ρ₁, mem₁', taken⟩
          simp only [hj] at hs
          have hneDst : (if taken then t else e).target ≠ dst := fun h =>
            hnotSrc (hps.uniqPred fr.label b hb (if taken then t else e)
              (by simp only [ht, Term.edges]; cases taken <;> simp) h)
          obtain ⟨s₂', hte', hrel'⟩ :=
            takeEdge_nonSrc hps (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
              (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr' :: rest' })
              hfn hl hd hfq hfq' rfl rfl rfl hneDst (stackRel_false_irrel hrest) hs
          refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
          unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, henv, hj]; exact hte'
  | ret vs =>
      simp only [ht] at hs
      cases hr : readAll fr.env vs with
      | none => simp [hr] at hs
      | some vals =>
          simp only [hr] at hs
          cases rest with
          | nil => simp at hs
          | cons caller rest1 =>
              cases rest' with
              | nil => cases hrest
              | cons caller' rest1' =>
                  cases hrest with
                  | cons hc hrest1 =>
                      cases hbp : Lir.bindParams caller.env caller.dsts vals with
                      | none => simp [hbp] at hs
                      | some ρc =>
                          simp only [hbp, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨hbp', hrelC⟩ := resume_caller_rel (mem := mem₁) (xmms := X86.Xmms.empty) hc hbp
                          refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                    stack := { caller' with env := ρc, dsts := [] } :: rest1' },
                            Sem.Star.single ?_, rfl, (by simp), hrelC, stackRel_false_irrel hrest1⟩
                          unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, henv, hr, hbp']
  | tail g args =>
      simp only [ht] at hs
      cases hr : readAll fr.env args with
      | none => simp [hr] at hs
      | some vals =>
          simp only [hr, bind, Option.bind_some] at hs
          cases he : Xv.enter q g vals with
          | none => simp [he] at hs
          | some callee =>
              simp only [he, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨he', hcal⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ he
              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                Sem.Star.single ?_, rfl, (fun hc => nomatch hc), hcal, stackRel_false_irrel hrest⟩
              unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, henv, hr, he']
  | fail _ => simp [ht] at hs
  | trap => simp [ht] at hs

private theorem optProgram_lockstep_next (q : VProgram) :
    ∀ {s₁ s₁' s₂ tk}, StateRel q s₁ s₂ → Xv.step q s₁ = .next s₁' tk →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ tk.toNat s₂' ∧ StateRel q s₁' s₂' := by
  intro s₁ s₁' s₂ tk hrel hs
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, _, hstk⟩ := hrel
  simp only at hctx hstk; subst ctx₂
  cases stack₁ with
  | nil => simp [Xv.step] at hs
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcase⟩ := hfr
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨src, dst, bSrc, bDst, hps, hposCase⟩
          · -- Unchanged function
            obtain ⟨rfl, rfl⟩ := hmeq rfl
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · by_cases hcall : ∃ g vs rs, blk.body[fr.pos]'hlt = .call g vs rs
                  · obtain ⟨g, vs, rs, hi⟩ := hcall
                    unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte, hi] at hs
                    cases hr : readAll fr.env vs with
                    | none => simp [hr] at hs
                    | some vals =>
                        simp only [hr, bind, Option.bind_some] at hs
                        cases he : Xv.enter q g vals with
                        | none => simp [he] at hs
                        | some callee =>
                            simp only [he, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨he', hcal⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ he
                            refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                      stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest' },
                              Sem.Star.single ?_, rfl, (fun hc => nomatch hc), hcal,
                              ListRel.cons ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, (fun hc => nomatch hc)⟩⟩
                                (stackRel_false_irrel hrest)⟩
                            unfold Xv.step; simp [hfq', hbl, hlt, hi, hr, he']
                  · have hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                    rw [step_noncall_eq hfq hbl hlt hnc] at hs
                    cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                    | none => simp [hx] at hs
                    | some res =>
                        rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                        simp only [hx, Sem.Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁',
                                  stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                          Sem.Star.single ?_, rfl, (fun hc => nomatch hc),
                          ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩,
                          stackRel_false_irrel hrest⟩
                        rw [step_noncall_eq hfq' hbl hlt hnc, optProgram_externs, hx]
                · unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte] at hs
                  cases ht : blk.term with
                  | jmp e =>
                      simp only [ht] at hs
                      unfold Xv.takeEdge at hs
                      cases hra : readAll fr.env e.args with
                      | none => simp [hra] at hs
                      | some vals =>
                          rw [hra] at hs
                          cases htb : f.blocks[e.target]? with
                          | none => simp [htb] at hs
                          | some tb =>
                              rw [htb] at hs
                              cases hbp : Lir.bindParams fr.env tb.params vals with
                              | none => simp [hbp] at hs
                              | some ρ₁ =>
                                  simp only [hbp, Sem.Step.next.injEq] at hs
                                  obtain ⟨rfl, rfl⟩ := hs
                                  refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := xmms₁,
                                            stack := { fr with label := e.target, pos := 0, env := ρ₁ } :: rest' },
                                    Sem.Star.single ?_, rfl, (fun hc => nomatch hc),
                                    ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩,
                                    stackRel_false_irrel hrest⟩
                                  unfold Xv.step; simp [hfq', hbl, hlt, ht, Xv.takeEdge, hra, htb, hbp]
                  | jcc p pargs defs c t e =>
                      simp only [ht] at hs
                      cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
                      | none => simp [hj] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, mem₁', taken⟩
                          simp only [hj] at hs
                          unfold Xv.takeEdge at hs
                          cases hra : readAll ρ₁ (if taken then t else e).args with
                          | none => simp [hra] at hs
                          | some vals =>
                              rw [hra] at hs
                              cases htb : f.blocks[(if taken then t else e).target]? with
                              | none => simp [htb] at hs
                              | some tb =>
                                  rw [htb] at hs
                                  cases hbp : Lir.bindParams ρ₁ tb.params vals with
                                  | none => simp [hbp] at hs
                                  | some ρ₂ =>
                                      simp only [hbp, Sem.Step.next.injEq] at hs
                                      obtain ⟨rfl, rfl⟩ := hs
                                      refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁,
                                                stack := { fr with label := (if taken then t else e).target, pos := 0, env := ρ₂ } :: rest' },
                                        Sem.Star.single ?_, rfl, (fun hc => nomatch hc),
                                        ⟨rfl, rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩,
                                        stackRel_false_irrel hrest⟩
                                      unfold Xv.step; simp [hfq', hbl, hlt, ht, hj, Xv.takeEdge, hra, htb, hbp]
                  | ret vs =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr] at hs
                          cases rest with
                          | nil => simp at hs
                          | cons caller rest1 =>
                              cases rest' with
                              | nil => cases hrest
                              | cons caller' rest1' =>
                                  cases hrest with
                                  | cons hc hrest1 =>
                                      cases hbp : Lir.bindParams caller.env caller.dsts vals with
                                      | none => simp [hbp] at hs
                                      | some ρc =>
                                          simp only [hbp, Sem.Step.next.injEq] at hs
                                          obtain ⟨rfl, rfl⟩ := hs
                                          obtain ⟨hbp', hrelC⟩ := resume_caller_rel (mem := mem₁) (xmms := X86.Xmms.empty) hc hbp
                                          refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                                    stack := { caller' with env := ρc, dsts := [] } :: rest1' },
                                            Sem.Star.single ?_, rfl, (by simp), hrelC, stackRel_false_irrel hrest1⟩
                                          unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, hbp']
                  | tail g args =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env args with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                                Sem.Star.single ?_, rfl, (fun hc => nomatch hc), hcal, stackRel_false_irrel hrest⟩
                              unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, he']
                  | fail _ => simp [ht] at hs
                  | trap => simp [ht] at hs
          · -- Sunk function `(src, dst)`
            rcases hposCase with ⟨hns, hnd, hfreq, hmeq⟩ | ⟨_, hls, hle, hpos0, hseq⟩ | ⟨hld, hposD, henvD, hmeq⟩
            · -- Case 1: block `l ≠ src, l ≠ dst`
              obtain ⟨rfl, rfl⟩ := hmeq rfl
              rcases hfreq.symm with rfl
              cases hbl : f.blocks[fr.label]? with
              | none => unfold Xv.step at hs; simp [hfq, hbl] at hs
              | some blk =>
                  have hbl' : f'.blocks[fr.label]? = some blk := by rw [hps.getOther fr.label hns hnd, hbl]
                  by_cases hlt : fr.pos < blk.body.size
                  · by_cases hcall : ∃ g vs rs, blk.body[fr.pos]'hlt = .call g vs rs
                    · obtain ⟨g, vs, rs, hi⟩ := hcall
                      unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte, hi] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                        stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest' },
                                Sem.Star.single ?_, rfl, (fun hc => nomatch hc), hcal,
                                ListRel.cons ⟨rfl, rfl, rfl, f, f', hfq, hfq',
                                  .inr ⟨src, dst, bSrc, bDst, hps, .inl ⟨hns, hnd, rfl, (fun hc => nomatch hc)⟩⟩⟩
                                  (stackRel_false_irrel hrest)⟩
                              unfold Xv.step; simp [hfq', hbl', hlt, hi, hr, he']
                    · have hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                      rw [step_noncall_eq hfq hbl hlt hnc] at hs
                      cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (blk.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                      | none => simp [hx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁',
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, (fun hc => nomatch hc),
                            ⟨rfl, rfl, rfl, f, f', hfq, hfq',
                              .inr ⟨src, dst, bSrc, bDst, hps, .inl ⟨hns, hnd, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩⟩,
                            stackRel_false_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl' hlt hnc, optProgram_externs, hx]
                  · exact step_term_sunk hps rfl rfl rfl rfl hns hfq hfq' hbl hbl' rfl hlt hlt hrest hs
            · -- Case 2: inside `src`
              have hbSrc : f.blocks[fr.label]? = some bSrc := by rw [hls]; exact hps.getSrc
              have hbSrc' : f'.blocks[fr'.label]? = some { bSrc with body := #[] } := by rw [hl, hls]; exact hps.getSrc'
              by_cases hlt : fr.pos < bSrc.body.size
              · -- Stutter on `src.body[fr.pos]` (0 ticks)
                have hnc : ∀ g vs rs, bSrc.body[fr.pos]'hlt ≠ .call g vs rs :=
                  hps.noCall _ (Array.getElem_mem_toList hlt)
                rw [step_noncall_eq hfq hbSrc hlt hnc] at hs
                cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (bSrc.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    have htake : bSrc.body.toList.take (fr.pos + 1) =
                        bSrc.body.toList.take fr.pos ++ [bSrc.body[fr.pos]'hlt] := by
                      rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hlt]; simp
                    have hseq1 : execXmmSeq (ExternSpec.defaultEnv q.externs) fr'.env xmms₂ mem₂ ctx₁ (bSrc.body.toList.take (fr.pos + 1)) =
                        some (ρ₁, xmms₁', mem₁') := by
                      rw [htake, execXmmSeq_append hseq]; simp [execXmmSeq, hx]
                    refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                      Sem.Star.refl _, rfl, (fun hc => nomatch hc),
                      ⟨hfn, hl, hd, f, f', hfq, hfq',
                        .inr ⟨src, dst, bSrc, bDst, hps, .inr (.inl ⟨rfl, hls, by simp; omega, hpos0, hseq1⟩)⟩⟩,
                      stackRel_false_irrel hrest⟩
              · -- At `src.term = .jmp dst()`: jump (same tick!) then run `bSrc.body` in 0 ticks!
                have hposEq : fr.pos = bSrc.body.size := by omega
                have hfull : bSrc.body.toList.take fr.pos = bSrc.body.toList :=
                  List.take_of_length_le (by simp [hposEq])
                rw [hfull] at hseq
                unfold Xv.step at hs
                simp only [hfq, hbSrc, hlt, ↓reduceDIte, hps.srcTerm, Xv.takeEdge, readAll,
                  List.mapM_nil, pure, hps.getDst, hps.dstParams, Lir.bindParams, Sem.Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                have hstepJmp : Xv.step (optProgram q) { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                    .next { mem := mem₂, ctx := ctx₁, xmms := xmms₂,
                            stack := { fr' with label := dst, pos := 0 } :: rest' } (decide (dst ≤ fr.label)) := by
                  unfold Xv.step
                  simp only [hfq', hbSrc', hpos0, Array.size_empty, Nat.not_lt_zero, ↓reduceDIte,
                    hps.srcTerm, Xv.takeEdge, readAll, List.mapM_nil, pure, hps.getDst',
                    hps.dstParams, Lir.bindParams]
                  rw [hl]
                have hstar := execXmmSeq_star (q := optProgram q)
                  (fr := { fr' with label := dst, pos := 0 }) (rest := rest') (ctx := ctx₁)
                  hfq' hps.getDst' bSrc.body.toList [] bDst.body.toList
                  { fr' with label := dst, pos := 0 } xmms₂ xmms₁ mem₂ mem₁ fr.env rfl rfl
                  (by simp) hps.noCall rfl hseq
                have hcomb : Sem.Star (Xv.step (optProgram q))
                    { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' }
                    (decide (dst ≤ fr.label)).toNat
                    { mem := mem₁, ctx := ctx₁, xmms := xmms₁,
                      stack := { fr' with label := dst, pos := bSrc.body.size, env := fr.env } :: rest' } := by
                  have := Sem.Star.trans (Sem.Star.single hstepJmp) hstar
                  simpa using this
                refine ⟨_, hcomb, rfl, (by simp),
                  ⟨hfn, rfl, hd, f, f', hfq, hfq',
                    .inr ⟨src, dst, bSrc, bDst, hps, .inr (.inr ⟨rfl, by simp, rfl, fun _ => ⟨rfl, rfl⟩⟩)⟩⟩,
                  stackRel_false_irrel hrest⟩
            · -- Case 3: inside `dst` (`fr'.pos = bSrc.body.size + fr.pos`)
              obtain ⟨rfl, rfl⟩ := hmeq rfl
              have hbDst : f.blocks[fr.label]? = some bDst := by rw [hld]; exact hps.getDst
              have hbDst' : f'.blocks[fr'.label]? = some { bDst with body := bSrc.body ++ bDst.body } := by
                rw [hl, hld]; exact hps.getDst'
              by_cases hlt : fr.pos < bDst.body.size
              · have hlt' : fr'.pos < (bSrc.body ++ bDst.body).size := by simp [hposD]; omega
                have hgetEq : (bSrc.body ++ bDst.body)[fr'.pos]'hlt' = bDst.body[fr.pos]'hlt := by
                  have h1 : (bSrc.body ++ bDst.body).toList[fr'.pos]? = bDst.body.toList[fr.pos]? := by
                    rw [Array.toList_append, hposD, List.getElem?_append_right (by simp),
                      Array.length_toList, Nat.add_sub_cancel_left]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt',
                      Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1
                  exact Option.some.inj h1
                by_cases hcall : ∃ g vs rs, bDst.body[fr.pos]'hlt = .call g vs rs
                · obtain ⟨g, vs, rs, hi⟩ := hcall
                  unfold Xv.step at hs; simp only [hfq, hbDst, hlt, ↓reduceDIte, hi] at hs
                  cases hr : readAll fr.env vs with
                  | none => simp [hr] at hs
                  | some vals =>
                      simp only [hr, bind, Option.bind_some] at hs
                      cases he : Xv.enter q g vals with
                      | none => simp [he] at hs
                      | some callee =>
                          simp only [he, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨he', hcal⟩ := enter_rel mem₁ X86.Xmms.empty ctx₁ he
                          refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                    stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rs } :: rest' },
                            Sem.Star.single ?_, rfl, (by simp), hcal,
                            ListRel.cons ⟨hfn, hl, rfl, f, f', hfq, hfq',
                              .inr ⟨src, dst, bSrc, bDst, hps,
                                .inr (.inr ⟨hld, by simp [hposD]; omega, henvD, (fun hc => nomatch hc)⟩)⟩⟩
                              (stackRel_false_irrel hrest)⟩
                          unfold Xv.step; simp only [hfq', hbDst', hlt', ↓reduceDIte, hgetEq, hi, henvD, hr, bind, Option.bind_some, he']
                · have hnc : ∀ g vs rs, bDst.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                  have hnc' : ∀ g vs rs, (bSrc.body ++ bDst.body)[fr'.pos]'hlt' ≠ .call g vs rs := by
                    rw [hgetEq]; exact hnc
                  rw [step_noncall_eq hfq hbDst hlt hnc] at hs
                  cases hx : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ (bDst.body[fr.pos]'hlt) (ExternSpec.defaultEnv q.externs) with
                  | none => simp [hx] at hs
                  | some res =>
                      rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                      simp only [hx, Sem.Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁',
                                stack := { fr' with pos := fr'.pos + 1, env := ρ₁ } :: rest' },
                        Sem.Star.single ?_, rfl, (fun hc => nomatch hc),
                        ⟨hfn, hl, hd, f, f', hfq, hfq',
                          .inr ⟨src, dst, bSrc, bDst, hps,
                            .inr (.inr ⟨hld, by simp [hposD]; omega, rfl, fun _ => ⟨rfl, rfl⟩⟩)⟩⟩,
                        stackRel_false_irrel hrest⟩
                      rw [step_noncall_eq hfq' hbDst' hlt' hnc', optProgram_externs, hgetEq, henvD, hx]
              · have hnotLt' : ¬ fr'.pos < (bSrc.body ++ bDst.body).size := by simp [hposD]; omega
                exact step_term_sunk hps hfn hl hd henvD (by rw [hld]; exact hps.ne.symm)
                  hfq hfq' hbDst hbDst' rfl hlt hnotLt' hrest hs

private theorem optProgram_lockstep_final (q : VProgram) :
    ∀ {s₁ s₂ r}, StateRel q s₁ s₂ → Sem.Final (Xv.step q s₁) r → r ≠ .stuck →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ 0 s₂' ∧ Sem.Final (Xv.step (optProgram q) s₂') r := by
  intro s₁ s₂ r hrel hf hr
  generalize hs : Xv.step q s₁ = st at hf
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, _, hstk⟩ := hrel
  simp only at hctx hstk; subst ctx₂
  have hnotStuck : st ≠ .stuck := by
    cases hf with | stuck => exact absurd rfl hr | done => simp | fail => simp | trap => simp
  cases stack₁ with
  | nil => simp [Xv.step] at hs; exact absurd hs.symm hnotStuck
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hcase⟩ := hfr
          have hltImp : ∀ (b : Block VReg), f.blocks[fr.label]? = some b → fr.pos < b.body.size → False := by
            intro b hb hlt
            have hne := step_lt_ne_final (rest := rest) (ctx := ctx₁) (xmms := xmms₁) (mem := mem₁) hfq hb hlt
            cases hf with
            | stuck => exact absurd rfl hr
            | done => exact hne.1 _ hs
            | fail => exact hne.2.1 _ hs
            | trap => exact hne.2.2 hs
          have htermEq : ∀ (b b' : Block VReg),
              f.blocks[fr.label]? = some b → f'.blocks[fr'.label]? = some b' →
              ¬ fr.pos < b.body.size → ¬ fr'.pos < b'.body.size →
              b'.term = b.term → fr'.env = fr.env → mem₁ = mem₂ → xmms₁ = xmms₂ →
              ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0 s₂' ∧
                Sem.Final (Xv.step (optProgram q) s₂') r := by
            intro b b' hb hb' hnl hnl' hteq henv hmeq hxmeq
            subst hmeq hxmeq
            have hstepEq : ∀ (st0 : _), Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = st0 →
                (st0 = .done (match st0 with | .done v => v | _ => ([], mem₁)) ∨
                 st0 = .fail (match st0 with | .fail c => c | _ => .heap) ∨ st0 = .trap) →
                Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr' :: rest' } = st0 := by
              intro st0 hst0 hfin
              unfold Xv.step at hst0 ⊢
              simp only [hfq, hb, hnl, ↓reduceDIte] at hst0
              simp only [hfq', hb', hnl', ↓reduceDIte, hteq, henv]
              cases ht : b.term with
              | jmp e =>
                  simp only [ht] at hst0
                  rcases hfin with h | h | h
                  · rw [h] at hst0; exact absurd hst0 (takeEdge_ne_final.1 _)
                  · rw [h] at hst0; exact absurd hst0 (takeEdge_ne_final.2.1 _)
                  · rw [h] at hst0; exact absurd hst0 takeEdge_ne_final.2.2
              | jcc p pargs defs c t e =>
                  simp only [ht] at hst0
                  cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
                  | none => simp [hj] at hst0; rcases hfin with h | h | h <;> rw [h] at hst0 <;> cases hst0
                  | some res =>
                      simp only [hj] at hst0
                      rcases hfin with h | h | h
                      · rw [h] at hst0; exact absurd hst0 (takeEdge_ne_final.1 _)
                      · rw [h] at hst0; exact absurd hst0 (takeEdge_ne_final.2.1 _)
                      · rw [h] at hst0; exact absurd hst0 takeEdge_ne_final.2.2
              | ret vs =>
                  simp only [ht] at hst0 ⊢
                  cases hr0 : readAll fr.env vs with
                  | none => simp [hr0] at hst0; rcases hfin with h | h | h <;> rw [h] at hst0 <;> cases hst0
                  | some vals =>
                      simp only [hr0] at hst0 ⊢
                      cases rest with
                      | nil => cases hrest; exact hst0
                      | cons caller rest1 =>
                          simp only at hst0
                          cases hbp : Lir.bindParams caller.env caller.dsts vals <;> simp [hbp] at hst0 <;>
                            (rcases hfin with h | h | h <;> rw [h] at hst0 <;> cases hst0)
              | tail g args =>
                  simp only [ht] at hst0
                  cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hst0 <;>
                    (rcases hfin with h | h | h <;> rw [h] at hst0 <;> cases hst0)
              | fail _ => simp only [ht] at hst0 ⊢; exact hst0
              | trap => simp only [ht] at hst0 ⊢; exact hst0
            cases hf with
            | stuck => exact absurd rfl hr
            | done => exact ⟨_, .refl _, (hstepEq _ hs (.inl rfl)) ▸ .done⟩
            | fail => exact ⟨_, .refl _, (hstepEq _ hs (.inr (.inl rfl))) ▸ .fail⟩
            | trap => exact ⟨_, .refl _, (hstepEq _ hs (.inr (.inr rfl))) ▸ .trap⟩
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨src, dst, bSrc, bDst, hps, hposCase⟩
          · obtain ⟨hm, hx⟩ := hmeq rfl
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs; exact absurd hs.symm hnotStuck
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · exact False.elim (hltImp blk hbl hlt)
                · exact htermEq blk blk hbl hbl hlt hlt rfl rfl hm hx
          · rcases hposCase with ⟨hns, hnd, hfreq, hmeq⟩ | ⟨_, hls, hle, _, _⟩ | ⟨hld, hposD, henvD, hmeq⟩
            · obtain ⟨hm, hx⟩ := hmeq rfl
              rcases hfreq.symm with rfl
              cases hbl : f.blocks[fr.label]? with
              | none => unfold Xv.step at hs; simp [hfq, hbl] at hs; exact absurd hs.symm hnotStuck
              | some blk =>
                  have hbl' : f'.blocks[fr.label]? = some blk := by rw [hps.getOther fr.label hns hnd, hbl]
                  by_cases hlt : fr.pos < blk.body.size
                  · exact False.elim (hltImp blk hbl hlt)
                  · exact htermEq blk blk hbl hbl' hlt hlt rfl rfl hm hx
            · have hbSrc : f.blocks[fr.label]? = some bSrc := by rw [hls]; exact hps.getSrc
              by_cases hlt : fr.pos < bSrc.body.size
              · exact False.elim (hltImp bSrc hbSrc hlt)
              · unfold Xv.step at hs; simp only [hfq, hbSrc, hlt, ↓reduceDIte, hps.srcTerm] at hs
                cases hf with
                | stuck => exact absurd rfl hr
                | done => exact absurd hs (takeEdge_ne_final.1 _)
                | fail => exact absurd hs (takeEdge_ne_final.2.1 _)
                | trap => exact absurd hs takeEdge_ne_final.2.2
            · obtain ⟨hm, hx⟩ := hmeq rfl
              have hbDst : f.blocks[fr.label]? = some bDst := by rw [hld]; exact hps.getDst
              have hbDst' : f'.blocks[fr'.label]? = some { bDst with body := bSrc.body ++ bDst.body } := by
                rw [hl, hld]; exact hps.getDst'
              by_cases hlt : fr.pos < bDst.body.size
              · exact False.elim (hltImp bDst hbDst hlt)
              · exact htermEq bDst _ hbDst hbDst' hlt (by simp [hposD]; omega) rfl henvD hm hx

private theorem optProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := optProgram_lockstep_next q
  final := optProgram_lockstep_final q

/-! ## 4. Public capstone theorems -/

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  cases funcOpt_of_optFunc f with
  | same h => rw [h]; exact ⟨rfl, rfl, rfl⟩
  | sunk _ _ _ _ h => exact ⟨h.params, h.results, h.conv⟩

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem X86.Xmms.empty ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, (fun hc => nomatch hc), hrel, .nil⟩
      exact (optProgram_lockstep q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem X86.Xmms.empty ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, (fun hc => nomatch hc), hrel, .nil⟩
      exact (optProgram_lockstep q).sim hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi')

end IxCC.Xv.Select.Proof.SinkJump

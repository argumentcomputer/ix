import IxCC.Xv.Select.Proof.Program

/-!
# Xv steps through selected code

The steps `Xv.step` takes through a selected block: a run of instructions
other than calls (`xv_star_seq`), a call, and each terminator. A selected
block's body is its statements' segments followed by the terminator's
prefix; `off segs i` is the Xv position of Lir position `i`.
-/

namespace IxCC.Xv.Select.Proof

open IxCC.Lir (VReg Word Env Frame State)
open IxCC.Xv.Select

variable {q : VProgram} {mem : X86.Memory} {ctx : Word} {fr : Frame} {rest : List Frame} {xf : Func VReg}
  {xb : Block VReg}

theorem xv_step_inst {i : Inst VReg} {xmms : X86.Xmms} {σ' : Env} {mem' : X86.Memory}
    (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb) (hi : xb.body.toList[fr.pos]? = some i)
    (hx : i.exec fr.env mem ctx = some (σ', mem')) :
    ∃ xmms', Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      .next { mem := mem', ctx, xmms := xmms',
              stack := { fr with pos := fr.pos + 1, env := σ' } :: rest } false := by
  have hlt : fr.pos < xb.body.size := by
    have := (List.getElem?_eq_some_iff.1 hi).1; simpa using this
  have hi' : xb.body[fr.pos] = i := by
    have := (List.getElem?_eq_some_iff.1 hi).2; simpa using this
  cases i with
  | call => simp [Inst.exec] at hx
  | vec => simp [Inst.exec] at hx
  | externCall k args rets => simp [Inst.exec, ExternSpec.ExternEnv.empty] at hx
  | op o defs args =>
    have hxm : Inst.execXmm fr.env xmms mem ctx (.op o defs args) (ExternSpec.defaultEnv q.externs) =
        some (σ', xmms, mem') := Inst.execXmm_of_exec (xmms := xmms) hx
    exact ⟨xmms, by unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi', hxm]⟩
  | fused p pargs c defs cargs =>
    have hxm : Inst.execXmm fr.env xmms mem ctx (.fused p pargs c defs cargs) (ExternSpec.defaultEnv q.externs) =
        some (σ', xmms, mem') := Inst.execXmm_of_exec (xmms := xmms) hx
    exact ⟨xmms, by unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi', hxm]⟩
  | chain parts =>
    have hxm : Inst.execXmm fr.env xmms mem ctx (.chain parts) (ExternSpec.defaultEnv q.externs) =
        some (σ', xmms, mem') := Inst.execXmm_of_exec (xmms := xmms) hx
    exact ⟨xmms, by unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi', hxm]⟩
  | move dst src =>
    have hxm : Inst.execXmm fr.env xmms mem ctx (.move dst src) (ExternSpec.defaultEnv q.externs) =
        some (σ', xmms, mem') := Inst.execXmm_of_exec (xmms := xmms) hx
    exact ⟨xmms, by unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi', hxm]⟩
  | zero x =>
    have hxm : Inst.execXmm fr.env xmms mem ctx (.zero x) (ExternSpec.defaultEnv q.externs) =
        some (σ', xmms, mem') := Inst.execXmm_of_exec (xmms := xmms) hx
    exact ⟨xmms, by unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi', hxm]⟩
  | vec16 op dst s1 s2 =>
    have hxm : Inst.execXmm fr.env xmms mem ctx (.vec16 op dst s1 s2) (ExternSpec.defaultEnv q.externs) =
        some (σ', (xmms.clear .xmm0).clear .xmm1, mem') := Inst.execXmm_of_exec (xmms := xmms) hx
    exact ⟨(xmms.clear .xmm0).clear .xmm1, by unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi', hxm]⟩

/-- Instructions other than calls, laid out from the frame's position, run
as free steps. -/
theorem xv_star_seq (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb) :
    ∀ (is A B : List (Inst VReg)) (fr₀ : Frame) (xmms₀ : X86.Xmms) (mem₀ mem' : X86.Memory) (σ' : Env),
      fr₀.fn = fr.fn → fr₀.label = fr.label → xb.body.toList = A ++ is ++ B → fr₀.pos = A.length →
      execSeq fr₀.env mem₀ ctx is = some (σ', mem') →
      ∃ xmms', Sem.Star (Xv.step q) { mem := mem₀, ctx, xmms := xmms₀, stack := fr₀ :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr₀ with pos := A.length + is.length, env := σ' } :: rest }
  | [], A, B, fr₀, xmms₀, mem₀, mem', σ', _, _, _, hpos, hx => by
      simp only [execSeq_nil, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨fn₀, l₀, p₀, e₀, d₀⟩ := fr₀
      simp only at hpos ⊢
      subst hpos
      try simp only [Nat.add_zero]
      exact ⟨xmms₀, .refl _⟩
  | i :: is, A, B, fr₀, xmms₀, mem₀, mem', σ', hfn, hl, hbody, hpos, hx => by
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨⟨σ₁, mem₁⟩, h₁, hx⟩ := hx
      have hi : xb.body.toList[fr₀.pos]? = some i := by
        rw [hbody, hpos]; simp
      obtain ⟨xmms₁, hstep⟩ := xv_step_inst (rest := rest) (fr := fr₀) (xmms := xmms₀) (by rw [hfn]; exact hf) (by rw [hl]; exact hb) hi h₁
      obtain ⟨xmms', hrest⟩ := xv_star_seq hf hb is (A ++ [i]) B { fr₀ with pos := fr₀.pos + 1, env := σ₁ }
        xmms₁ mem₁ mem' σ' hfn hl (by rw [hbody]; simp) (by simp [hpos]) hx
      have := Sem.Star.free hstep hrest
      have he : ({ { fr₀ with pos := fr₀.pos + 1, env := σ₁ } with pos := (A ++ [i]).length + is.length, env := σ' } :
          Frame) = { fr₀ with pos := A.length + (i :: is).length, env := σ' } := by
        simp; omega
      rw [he] at this
      exact ⟨xmms', this⟩

theorem xv_step_call {g : Lir.FunId} {vs : List VReg} {rs : List VReg} {vals : List Word} {callee : Frame}
    {xmms : X86.Xmms}
    (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb)
    (hi : xb.body.toList[fr.pos]? = some (.call g vs rs)) (hv : readAll fr.env vs = some vals)
    (he : Xv.enter q g vals = some callee) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      .next { mem, ctx, xmms := X86.Xmms.empty, stack := callee :: { fr with pos := fr.pos + 1, dsts := rs } :: rest } true := by
  have hlt : fr.pos < xb.body.size := by
    have := (List.getElem?_eq_some_iff.1 hi).1; simpa using this
  have hi' : xb.body[fr.pos] = .call g vs rs := by
    have := (List.getElem?_eq_some_iff.1 hi).2; simpa using this
  unfold Xv.step
  simp [hf, hb, hlt, hi', hv, he]

theorem xv_step_term {xmms : X86.Xmms} (hf : q.funcs[fr.fn]? = some xf) (hb : xf.blocks[fr.label]? = some xb)
    (hpos : fr.pos = xb.body.size) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match xb.term with
      | .jmp e => takeEdge xf { mem, ctx, xmms, stack := fr :: rest } fr rest fr.env e
      | .jcc p' pargs defs c t e =>
          match execJcc p' pargs defs c fr.env mem ctx with
          | some (ρ, mem', taken) => takeEdge xf { mem := mem', ctx, xmms, stack := fr :: rest } fr rest ρ (if taken then t else e)
          | none => .stuck
      | .ret vs =>
          match readAll fr.env vs with
          | none => .stuck
          | some vals =>
              match rest with
              | [] => .done (vals, mem)
              | caller :: rest' =>
                  match Lir.bindParams caller.env caller.dsts vals with
                  | some ρ => .next { mem, ctx, xmms := X86.Xmms.empty, stack := { caller with env := ρ, dsts := [] } :: rest' } false
                  | none => .stuck
      | .tail g args =>
          match readAll fr.env args >>= Xv.enter q g with
          | some callee => .next { mem, ctx, xmms := X86.Xmms.empty, stack := callee :: rest } true
          | none => .stuck
      | .fail r => .fail r
      | .trap => .trap := by
  have hlt : ¬ fr.pos < xb.body.size := by omega
  unfold Xv.step
  simp only [hf, hb, hlt, ↓reduceDIte]
  rfl

end IxCC.Xv.Select.Proof

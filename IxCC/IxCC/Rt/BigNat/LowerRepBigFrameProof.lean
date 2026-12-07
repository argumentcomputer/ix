import IxCC.Rt.BigNat.LowerRepBigBlockProof
import IxCC.Rt.Proof.Program
import IxCC.Rt.Proof.Correct

/-! # Frame-Level State Relation, Entry & Return Proofs for `lowerRepBig` (`IxCC.Rt.BigNat.LowerRepBigFrameProof`)

Defines the program-level state relation (`RelRepBig`, `ResRepBig`, `TargetRepBig`,
`RunAtRepBig`, `SuspAtRepBig`, `StackRelRepBig`), zero-`natOverflow` forward diagrams
(`ForwardNoOvf`), runtime contract transport across stage programs
(`ProcSpec.transport_above`, `BigNatRuntimeEnv.transport_above`), certificate/state
well-formedness predicates (`CertProgOk`, `StateRepOk`), and proves frame entry and
return simulation (`entry_rel_repBig`, `step_enter_repBig`, `step_return_repBig`,
`final_return_repBig`).

Strictly standard axioms `[propext, Classical.choice, Quot.sound]`; zero `sorry`. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Label Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Src (NatMap)
open IxCC.X86 (Memory)

/-! ## Section 1: Zero-`natOverflow` Forward Diagrams & Runtime Contract Transport -/

/-- A forward simulation diagram whose target failures strictly satisfy `FailsNoOvf`
(excluding `.resource .natOverflow`). -/
structure ForwardNoOvf {σ₁ α : Type} (step₁ : σ₁ → Sem.Step σ₁ α) (lp : Lir.Program)
    (R : α → List Word × Memory → Prop) (M : σ₁ → Lir.State → Prop) : Prop where
  next : ∀ {s₁ s₁' : σ₁} {s₂ : Lir.State} {b : Bool}, M s₁ s₂ → step₁ s₁ = .next s₁' b →
    (∃ c s₂', Sem.Star (Lir.semStep lp) s₂ c s₂' ∧ b.toNat ≤ c ∧ M s₁' s₂') ∨ FailsNoOvf lp s₂
  final : ∀ {s₁ : σ₁} {s₂ : Lir.State} {r : Sem.Result α}, M s₁ s₂ → Sem.Final (step₁ s₁) r → r ≠ .stuck →
    (∃ c s₂' r₂, Sem.Star (Lir.semStep lp) s₂ c s₂' ∧ Sem.Final (Lir.semStep lp s₂') r₂ ∧
      Sem.Result.Refines R r r₂) ∨ FailsNoOvf lp s₂

namespace ForwardNoOvf

/-- Every `ForwardNoOvf` diagram induces a standard `Sem.Forward` diagram. -/
theorem toForward {σ₁ α : Type} {step₁ : σ₁ → Sem.Step σ₁ α} {lp : Lir.Program}
    {R : α → List Word × Memory → Prop} {M : σ₁ → Lir.State → Prop}
    (hd : ForwardNoOvf step₁ lp R M) : Sem.Forward step₁ (Lir.semStep lp) R M where
  next hm hs := (hd.next hm hs).imp id FailsNoOvf.toSemFails
  final hm hf hr := (hd.final hm hf hr).imp id FailsNoOvf.toSemFails

end ForwardNoOvf

/-- Every `.call` and `.tail` target inside function `F` is at least `base`. -/
def FuncClosedAbove (base : FunId) (F : Lir.Func) : Prop :=
  (∀ b ∈ F.blocks.toList, ∀ s ∈ b.body.toList,
    match s with | .call _ g _ => base ≤ g | _ => True) ∧
  (∀ b ∈ F.blocks.toList,
    match b.term with | .tail g _ => base ≤ g | _ => True)

/-- Every function at index `≥ base` in `p` only calls/tail-calls functions at indices `≥ base`. -/
def FuncsClosedAbove (base : FunId) (p : Lir.Program) : Prop :=
  ∀ f F, base ≤ f → p.funcs[f]? = some F → FuncClosedAbove base F

private theorem lir_enter_eq_of_agree {p₁ p₂ : Lir.Program} {base g : FunId} {args : List Word}
    (hagree : ∀ f, base ≤ f → p₁.funcs[f]? = p₂.funcs[f]?) (hg : base ≤ g) :
    Lir.enter p₁ g args = Lir.enter p₂ g args := by
  simp only [Lir.enter, hagree g hg]

private theorem bindParams_singleton_eq {ρ : Lir.Env} {x : VReg} {vals : List Word} {ρ' : Lir.Env}
    (h : Lir.bindParams ρ [x] vals = some ρ') :
    ∃ w, vals = [w] ∧ ρ' = ρ.insert x w := by
  cases vals with
  | nil => simp [Lir.bindParams] at h
  | cons w ws =>
    cases ws with
    | nil => simp only [Lir.bindParams, Option.some.injEq] at h; exact ⟨w, rfl, h.symm⟩
    | cons _ _ => simp [Lir.bindParams] at h

/-- Single-step correspondence for an active call stack above `base`, replacing a sentinel
dummy caller `(dummyCaller :: [])` with any real caller tail `(caller :: rest)` sharing `dsts = [x]`. -/
private theorem lir_step_transport_tail {p₁ p₂ : Lir.Program} {base : FunId}
    (hagree : ∀ f, base ≤ f → p₁.funcs[f]? = p₂.funcs[f]?)
    (hclosed : FuncsClosedAbove base p₂)
    {x : VReg} {dummyCaller caller : Lir.Frame} {rest : List Lir.Frame}
    (hdummyD : dummyCaller.dsts = [x]) (hcallerD : caller.dsts = [x])
    {mem : Memory} {ctx : Word} {fr : Lir.Frame} {active : List Lir.Frame}
    (hfr : base ≤ fr.fn) (hall : ∀ a ∈ active, base ≤ a.fn) :
    (∀ s₂' ch, Lir.step p₂ { mem, ctx, stack := fr :: active ++ [dummyCaller] } = .next s₂' ch →
      (∃ active', s₂'.stack = active' ++ [dummyCaller] ∧ (∀ a ∈ active', base ≤ a.fn) ∧
        Lir.step p₁ { mem, ctx, stack := fr :: active ++ caller :: rest } =
          .next { s₂' with stack := active' ++ caller :: rest } ch) ∨
      (∃ w, s₂'.stack = [{ dummyCaller with env := dummyCaller.env.insert x w, dsts := [] }] ∧
        Lir.step p₁ { mem, ctx, stack := fr :: active ++ caller :: rest } =
          .next { s₂' with stack := { caller with env := caller.env.insert x w, dsts := [] } :: rest } ch)) ∧
    (∀ r, Lir.step p₂ { mem, ctx, stack := fr :: active ++ [dummyCaller] } = .fail r →
      Lir.step p₁ { mem, ctx, stack := fr :: active ++ caller :: rest } = .fail r) := by
  simp only [Lir.step, List.cons_append, hagree fr.fn hfr]
  cases hf : p₂.funcs[fr.fn]? with
  | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | some F =>
    dsimp only
    have hcl := hclosed fr.fn F hfr hf
    cases hb : F.blocks[fr.label]? with
    | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | some b =>
      dsimp only
      have hbMem : b ∈ F.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
      by_cases hpos : fr.pos < b.body.size
      · simp only [hpos, ↓reduceDIte]
        have hsMem : b.body[fr.pos] ∈ b.body.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? (Array.getElem?_eq_getElem hpos))
        cases hs : b.body[fr.pos] with
        | call dsts g as =>
          dsimp only
          have hg : base ≤ g := by
            have := hcl.1 b hbMem _ hsMem; simpa [hs] using this
          cases hev : Lir.evalArgs fr.env as with
          | none =>
            simp only [Bind.bind, Option.bind]
            exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
          | some vals =>
            simp only [Bind.bind, Option.bind, lir_enter_eq_of_agree hagree hg]
            cases hent : Lir.enter p₂ g vals with
            | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
            | some callee =>
              dsimp only
              have hcfn : callee.fn = g := by
                unfold Lir.enter at hent
                cases hgf : p₂.funcs[g]? with
                | none => simp [hgf] at hent
                | some G =>
                  simp only [hgf] at hent
                  cases hbp : Lir.bindParams {} G.params vals <;> simp [hbp] at hent
                  rw [← hent]
              refine ⟨fun s₂' ch hn => ?_, fun _ h => (by cases h)⟩
              cases hn
              left
              refine ⟨callee :: { fr with pos := fr.pos + 1, dsts } :: active, rfl, fun a ha => ?_, rfl⟩
              simp only [List.mem_cons] at ha
              rcases ha with rfl | rfl | ha'
              · rw [hcfn]; exact hg
              · exact hfr
              · exact hall a ha'
        | assign r e =>
          dsimp only
          cases hst : Lir.Stmt.exec fr.env mem ctx (.assign r e) with
          | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
          | some p =>
            dsimp only
            refine ⟨fun s₂' ch hn => ?_, fun _ h => (by cases h)⟩
            cases hn
            left
            refine ⟨{ fr with pos := fr.pos + 1, env := p.1 } :: active, rfl, fun a ha => ?_, rfl⟩
            simp only [List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact hfr
            · exact hall a ha'
        | store w a e =>
          dsimp only
          cases hst : Lir.Stmt.exec fr.env mem ctx (.store w a e) with
          | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
          | some p =>
            dsimp only
            refine ⟨fun s₂' ch hn => ?_, fun _ h => (by cases h)⟩
            cases hn
            left
            refine ⟨{ fr with pos := fr.pos + 1, env := p.1 } :: active, rfl, fun a ha => ?_, rfl⟩
            simp only [List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact hfr
            · exact hall a ha'
        | limb r1 r2 op =>
          dsimp only
          cases hst : Lir.Stmt.exec fr.env mem ctx (.limb r1 r2 op) with
          | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
          | some p =>
            dsimp only
            refine ⟨fun s₂' ch hn => ?_, fun _ h => (by cases h)⟩
            cases hn
            left
            refine ⟨{ fr with pos := fr.pos + 1, env := p.1 } :: active, rfl, fun a ha => ?_, rfl⟩
            simp only [List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact hfr
            · exact hall a ha'
      · simp only [hpos, ↓reduceDIte]
        cases ht : b.term with
        | jump e =>
          dsimp only
          refine ⟨fun s₂' ch hn => ?_, fun _ h => (by unfold Lir.takeEdge at h; split at h <;> (try split at h) <;> cases h)⟩
          unfold Lir.takeEdge at hn ⊢
          cases h1 : Lir.evalArgs fr.env e.args with | none => simp [h1] at hn | some vals =>
          simp only [h1] at hn ⊢
          cases h2 : F.blocks[e.target]? with | none => simp [h2] at hn | some tb =>
          simp only [h2] at hn ⊢
          cases h3 : Lir.bindParams fr.env tb.params vals with | none => simp [h3] at hn | some ρ' =>
          simp only [h3, Lir.Step.next.injEq] at hn
          obtain ⟨rfl, rfl⟩ := hn
          left
          refine ⟨{ fr with label := e.target, pos := 0, env := ρ' } :: active, rfl, fun a ha => ?_, by simp⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'; exact hfr; exact hall a ha'
        | br c w a b' t e =>
          dsimp only
          refine ⟨fun s₂' ch hn => ?_, fun _ h => (by
            cases h1 : a.eval fr.env <;> simp [h1] at h
            cases h2 : b'.eval fr.env <;> simp [h2] at h
            unfold Lir.takeEdge at h; split at h <;> (try split at h) <;> cases h)⟩
          cases h1 : a.eval fr.env with | none => simp [h1] at hn | some va =>
          cases h2 : b'.eval fr.env with | none => simp [h1, h2] at hn | some vb =>
          simp only [h1, h2] at hn ⊢
          let ed := if c.holds w va vb then t else e
          change Lir.takeEdge F _ _ _ fr.env ed = _ at hn
          unfold Lir.takeEdge at hn
          cases h3 : Lir.evalArgs fr.env ed.args with | none => simp [h3] at hn | some vals =>
          simp only [h3] at hn
          cases h4 : F.blocks[ed.target]? with | none => simp [h4] at hn | some tb =>
          simp only [h4] at hn
          cases h5 : Lir.bindParams fr.env tb.params vals with | none => simp [h5] at hn | some ρ' =>
          simp only [h5, Lir.Step.next.injEq] at hn
          obtain ⟨rfl, rfl⟩ := hn
          left
          refine ⟨{ fr with label := ed.target, pos := 0, env := ρ' } :: active, rfl, fun a ha => ?_, ?_⟩
          · simp only [List.mem_cons] at ha
            rcases ha with rfl | ha'; exact hfr; exact hall a ha'
          · simp [Lir.takeEdge, ed, h3, h4, h5]
        | brOvf o dst a b' ok ovf =>
          dsimp only
          refine ⟨fun s₂' ch hn => ?_, fun _ h => (by
            cases h1 : a.eval fr.env <;> simp [h1] at h
            cases h2 : b'.eval fr.env <;> simp [h2] at h
            unfold Lir.takeEdge at h; split at h <;> (try split at h) <;> cases h)⟩
          cases h1 : a.eval fr.env with | none => simp [h1] at hn | some va =>
          cases h2 : b'.eval fr.env with | none => simp [h1, h2] at hn | some vb =>
          simp only [h1, h2] at hn ⊢
          let r := o.eval va vb
          let ed := if r.2 then ovf else ok
          let env' := fr.env.insert dst r.1
          change Lir.takeEdge F _ _ _ env' ed = _ at hn
          unfold Lir.takeEdge at hn
          cases h3 : Lir.evalArgs env' ed.args with | none => simp [h3] at hn | some vals =>
          simp only [h3] at hn
          cases h4 : F.blocks[ed.target]? with | none => simp [h4] at hn | some tb =>
          simp only [h4] at hn
          cases h5 : Lir.bindParams env' tb.params vals with | none => simp [h5] at hn | some ρ' =>
          simp only [h5, Lir.Step.next.injEq] at hn
          obtain ⟨rfl, rfl⟩ := hn
          left
          refine ⟨{ fr with label := ed.target, pos := 0, env := ρ' } :: active, rfl, fun a ha => ?_, ?_⟩
          · simp only [List.mem_cons] at ha
            rcases ha with rfl | ha'; exact hfr; exact hall a ha'
          · simp [Lir.takeEdge, r, ed, env', h3, h4, h5]
        | ret as =>
          dsimp only
          refine ⟨fun s₂' ch hn => ?_, fun _ h => (by
            cases h1 : Lir.evalArgs fr.env as <;> simp [h1] at h
            cases active with
            | nil => dsimp only [List.nil_append] at h; split at h <;> cases h
            | cons _ _ => dsimp only [List.cons_append] at h; split at h <;> cases h)⟩
          cases h1 : Lir.evalArgs fr.env as with | none => simp [h1] at hn | some vals =>
          simp only [h1] at hn ⊢
          cases active with
          | nil =>
            simp only [List.nil_append, hdummyD, hcallerD] at hn ⊢
            cases hbp : Lir.bindParams dummyCaller.env [x] vals with
            | none => simp [hbp] at hn
            | some ρ' =>
              obtain ⟨w, rfl, rfl⟩ := bindParams_singleton_eq hbp
              simp only [hbp, Lir.Step.next.injEq] at hn
              obtain ⟨rfl, rfl⟩ := hn
              right
              exact ⟨w, rfl, by simp [Lir.bindParams]⟩
          | cons cfr active' =>
            simp only [List.cons_append] at hn ⊢
            cases hbp : Lir.bindParams cfr.env cfr.dsts vals with
            | none => simp [hbp] at hn
            | some ρ' =>
              simp only [hbp, Lir.Step.next.injEq] at hn
              obtain ⟨rfl, rfl⟩ := hn
              left
              refine ⟨{ cfr with env := ρ', dsts := [] } :: active', rfl, fun a ha => ?_, by simp⟩
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact hall cfr (by simp)
              · exact hall a (by simp [ha'])
        | tail g as =>
          dsimp only
          have hg : base ≤ g := by
            have := hcl.2 b hbMem; simpa [ht] using this
          cases hev : Lir.evalArgs fr.env as with
          | none =>
            simp only [Bind.bind, Option.bind]
            exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
          | some vals =>
            simp only [Bind.bind, Option.bind, lir_enter_eq_of_agree hagree hg]
            cases hent : Lir.enter p₂ g vals with
            | none => dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
            | some callee =>
              dsimp only
              have hcfn : callee.fn = g := by
                unfold Lir.enter at hent
                cases hgf : p₂.funcs[g]? with
                | none => simp [hgf] at hent
                | some G =>
                  simp only [hgf] at hent
                  cases hbp : Lir.bindParams {} G.params vals <;> simp [hbp] at hent
                  rw [← hent]
              refine ⟨fun s₂' ch hn => ?_, fun _ h => (by cases h)⟩
              cases hn
              left
              refine ⟨callee :: active, rfl, fun a ha => ?_, rfl⟩
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha'
              · rw [hcfn]; exact hg
              · exact hall a ha'
        | fail r =>
          dsimp only; exact ⟨fun _ _ h => (by cases h), fun r' h => (by cases h; rfl)⟩
        | trap =>
          dsimp only; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem dummy_stuck {p₂ : Lir.Program} {mem : Memory} {ctx : Word} {env : Lir.Env} :
    Lir.step p₂ { mem, ctx, stack := [{ fn := p₂.funcs.size, label := 0, pos := 0, env, dsts := [] }] } = .stuck := by
  simp [Lir.step]

private theorem star_transport_to_ret {p₁ p₂ : Lir.Program} {base : FunId}
    (hagree : ∀ f, base ≤ f → p₁.funcs[f]? = p₂.funcs[f]?)
    (hclosed : FuncsClosedAbove base p₂)
    {x : VReg} {caller : Lir.Frame} {rest : List Lir.Frame} (hcallerD : caller.dsts = [x])
    {c : Nat} {s sFin : Lir.State} {mem' : Memory} {ctx : Word} {w : Word}
    (hst : Sem.Star (Lir.semStep p₂) s c sFin)
    (hfin : sFin = { mem := mem', ctx, stack := [{ fn := p₂.funcs.size, label := 0, pos := 0, env := ({} : Lir.Env).insert x w, dsts := [] }] })
    {active : List Lir.Frame}
    (hstk : s.stack = active ++ [{ fn := p₂.funcs.size, label := 0, pos := 0, env := {}, dsts := [x] }])
    (hall : ∀ a ∈ active, base ≤ a.fn) :
    Sem.Star (Lir.semStep p₁) { s with stack := active ++ caller :: rest } c
      { mem := mem', ctx, stack := { caller with env := caller.env.insert x w, dsts := [] } :: rest } := by
  let dummy : Lir.Frame := { fn := p₂.funcs.size, label := 0, pos := 0, env := {}, dsts := [x] }
  induction hst generalizing active with
  | refl =>
    rw [hfin] at hstk
    cases active with
    | nil => simp at hstk
    | cons _ _ =>
      have hlen := congrArg List.length hstk
      simp at hlen
  | @free a b c_rem z hstep hrest ih =>
    cases active with
    | nil =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only [List.nil_append] at hstk
      subst hstk
      have : Lir.step p₂ { mem := ma, ctx := ca, stack := [dummy] } = .stuck := by
        simp [Lir.step, dummy]
      have h' := Lir.semStep_next.1 hstep
      rw [this] at h'; cases h'
    | cons fr active' =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only at hstk
      subst hstk
      have hstep' := Lir.semStep_next.1 hstep
      rcases (lir_step_transport_tail hagree hclosed (dummyCaller := dummy) (caller := caller) (rest := rest)
          rfl hcallerD (hall fr (by simp)) (fun y hy => hall y (by simp [hy]))).1 b false hstep' with
        ⟨active'', hbStk, hall'', hstep1⟩ | ⟨w', hbStk, hstep1⟩
      · have ih' := ih hfin hbStk hall''
        exact .free (Lir.semStep_next.2 hstep1) ih'
      · cases hrest with
        | refl =>
          rw [hfin] at hbStk
          simp only [List.cons.injEq, and_true] at hbStk
          have hctxEq : b.ctx = ctx := by rw [hfin]
          have hmemEq : b.mem = mem' := by rw [hfin]
          have henvEq : dummy.env.insert x w' = ({} : Lir.Env).insert x w := by
            have := congrArg Lir.Frame.env hbStk.symm; simpa [dummy] using this
          have hwEq : w' = w := by
            have h1 := congrArg (fun (e : Lir.Env) => e[x]?) henvEq
            simpa [dummy] using h1
          subst hwEq
          have hstFin : { b with stack := { caller with env := caller.env.insert x w', dsts := [] } :: rest } =
              { mem := mem', ctx, stack := { caller with env := caller.env.insert x w', dsts := [] } :: rest } := by
            cases b; simp only at hctxEq hmemEq; subst hctxEq hmemEq; rfl
          rw [hstFin] at hstep1
          exact .free (Lir.semStep_next.2 hstep1) (.refl _)
        | free hbad _ | charge hbad _ =>
          obtain ⟨mb, cb, sb⟩ := b
          simp only at hbStk; subst hbStk
          have hbad' := Lir.semStep_next.1 hbad
          rw [dummy_stuck] at hbad'; cases hbad'
  | @charge a b c_rem z hstep hrest ih =>
    cases active with
    | nil =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only [List.nil_append] at hstk; subst hstk
      have : Lir.step p₂ { mem := ma, ctx := ca, stack := [dummy] } = .stuck := by
        simp [Lir.step, dummy]
      have h' := Lir.semStep_next.1 hstep
      rw [this] at h'; cases h'
    | cons fr active' =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only at hstk; subst hstk
      have hstep' := Lir.semStep_next.1 hstep
      rcases (lir_step_transport_tail hagree hclosed (dummyCaller := dummy) (caller := caller) (rest := rest)
          rfl hcallerD (hall fr (by simp)) (fun y hy => hall y (by simp [hy]))).1 b true hstep' with
        ⟨active'', hbStk, hall'', hstep1⟩ | ⟨w', hbStk, hstep1⟩
      · have ih' := ih hfin hbStk hall''
        exact .charge (Lir.semStep_next.2 hstep1) ih'
      · cases hrest with
        | refl =>
          rw [hfin] at hbStk
          simp only [List.cons.injEq, and_true] at hbStk
          have hctxEq : b.ctx = ctx := by rw [hfin]
          have hmemEq : b.mem = mem' := by rw [hfin]
          have henvEq : dummy.env.insert x w' = ({} : Lir.Env).insert x w := by
            have := congrArg Lir.Frame.env hbStk.symm; simpa [dummy] using this
          have hwEq : w' = w := by
            have h1 := congrArg (fun (e : Lir.Env) => e[x]?) henvEq
            simpa [dummy] using h1
          subst hwEq
          have hstFin : { b with stack := { caller with env := caller.env.insert x w', dsts := [] } :: rest } =
              { mem := mem', ctx, stack := { caller with env := caller.env.insert x w', dsts := [] } :: rest } := by
            cases b; simp only at hctxEq hmemEq; subst hctxEq hmemEq; rfl
          rw [hstFin] at hstep1
          exact .charge (Lir.semStep_next.2 hstep1) (.refl _)
        | free hbad _ | charge hbad _ =>
          obtain ⟨mb, cb, sb⟩ := b
          simp only at hbStk; subst hbStk
          have hbad' := Lir.semStep_next.1 hbad
          rw [dummy_stuck] at hbad'; cases hbad'

private theorem star_transport_to_fail {p₁ p₂ : Lir.Program} {base : FunId}
    (hagree : ∀ f, base ≤ f → p₁.funcs[f]? = p₂.funcs[f]?)
    (hclosed : FuncsClosedAbove base p₂)
    {x : VReg} {caller : Lir.Frame} {rest : List Lir.Frame} (hcallerD : caller.dsts = [x])
    {c : Nat} {s s' : Lir.State} {r : Sem.Resource}
    (hst : Sem.Star (Lir.semStep p₂) s c s')
    (hfail : Lir.semStep p₂ s' = .fail r) (hne : r ≠ .natOverflow)
    {active : List Lir.Frame}
    (hstk : s.stack = active ++ [{ fn := p₂.funcs.size, label := 0, pos := 0, env := {}, dsts := [x] }])
    (hall : ∀ a ∈ active, base ≤ a.fn) :
    FailsNoOvf p₁ { s with stack := active ++ caller :: rest } := by
  let dummy : Lir.Frame := { fn := p₂.funcs.size, label := 0, pos := 0, env := {}, dsts := [x] }
  induction hst generalizing active with
  | @refl s =>
    cases active with
    | nil =>
      obtain ⟨ma, ca, sa⟩ := s
      simp only [List.nil_append] at hstk; subst hstk
      have : Lir.step p₂ { mem := ma, ctx := ca, stack := [dummy] } = .stuck := by
        simp [Lir.step, dummy]
      have h' := Lir.semStep_fail.1 hfail
      rw [this] at h'; cases h'
    | cons fr active' =>
      obtain ⟨ma, ca, sa⟩ := s
      simp only at hstk; subst hstk
      have hf1 := (lir_step_transport_tail hagree hclosed (dummyCaller := dummy) (caller := caller) (rest := rest)
        rfl hcallerD (hall fr (by simp)) (fun y hy => hall y (by simp [hy]))).2 r (Lir.semStep_fail.1 hfail)
      exact ⟨0, _, r, .refl _, Lir.semStep_fail.2 hf1, hne⟩
  | @free a b c_rem z hstep hrest ih =>
    cases active with
    | nil =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only [List.nil_append] at hstk; subst hstk
      have : Lir.step p₂ { mem := ma, ctx := ca, stack := [dummy] } = .stuck := by
        simp [Lir.step, dummy]
      have h' := Lir.semStep_next.1 hstep
      rw [this] at h'; cases h'
    | cons fr active' =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only at hstk; subst hstk
      have hstep' := Lir.semStep_next.1 hstep
      rcases (lir_step_transport_tail hagree hclosed (dummyCaller := dummy) (caller := caller) (rest := rest)
          rfl hcallerD (hall fr (by simp)) (fun y hy => hall y (by simp [hy]))).1 b false hstep' with
        ⟨active'', hbStk, hall'', hstep1⟩ | ⟨w', hbStk, _⟩
      · exact (ih hfail hbStk hall'').prepend (Lir.star_of_step hstep1)
      · cases hrest with
        | refl =>
          obtain ⟨mb, cb, sb⟩ := b; simp only at hbStk; subst hbStk
          have h' := Lir.semStep_fail.1 hfail
          rw [dummy_stuck] at h'; cases h'
        | free hbad _ | charge hbad _ =>
          obtain ⟨mb, cb, sb⟩ := b; simp only at hbStk; subst hbStk
          have h' := Lir.semStep_next.1 hbad
          rw [dummy_stuck] at h'; cases h'
  | @charge a b c_rem z hstep hrest ih =>
    cases active with
    | nil =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only [List.nil_append] at hstk; subst hstk
      have : Lir.step p₂ { mem := ma, ctx := ca, stack := [dummy] } = .stuck := by
        simp [Lir.step, dummy]
      have h' := Lir.semStep_next.1 hstep
      rw [this] at h'; cases h'
    | cons fr active' =>
      obtain ⟨ma, ca, sa⟩ := a
      simp only at hstk; subst hstk
      have hstep' := Lir.semStep_next.1 hstep
      rcases (lir_step_transport_tail hagree hclosed (dummyCaller := dummy) (caller := caller) (rest := rest)
          rfl hcallerD (hall fr (by simp)) (fun y hy => hall y (by simp [hy]))).1 b true hstep' with
        ⟨active'', hbStk, hall'', hstep1⟩ | ⟨w', hbStk, _⟩
      · exact (ih hfail hbStk hall'').prepend (Lir.star_of_step hstep1)
      · cases hrest with
        | refl =>
          obtain ⟨mb, cb, sb⟩ := b; simp only at hbStk; subst hbStk
          have h' := Lir.semStep_fail.1 hfail
          rw [dummy_stuck] at h'; cases h'
        | free hbad _ | charge hbad _ =>
          obtain ⟨mb, cb, sb⟩ := b; simp only at hbStk; subst hbStk
          have h' := Lir.semStep_next.1 hbad
          rw [dummy_stuck] at h'; cases h'

/-- Transport a `ProcSpec` from `p₂` to `p₁` whenever `p₁` and `p₂` have identical functions
at all indices `≥ base`, all functions `≥ base` in `p₂` only call/tail-call functions `≥ base`,
and the target procedure `g` satisfies `base ≤ g`. -/
theorem ProcSpec.transport_above {p₁ p₂ : Lir.Program} {base g : FunId} {ctx : Word}
    {args : List Word} {mem : Memory} {Post : Memory → Word → Prop}
    (hagree : ∀ f, base ≤ f → p₁.funcs[f]? = p₂.funcs[f]?)
    (hclosed : FuncsClosedAbove base p₂)
    (hg : base ≤ g)
    (hspec : ProcSpec p₂ g ctx args mem Post) :
    ProcSpec p₁ g ctx args mem Post := by
  obtain ⟨callee, hent, hrun⟩ := hspec
  have hcfn : callee.fn = g := by
    unfold Lir.enter at hent
    cases hgf : p₂.funcs[g]? with
    | none => simp [hgf] at hent
    | some G =>
      simp only [hgf] at hent
      cases hbp : Lir.bindParams {} G.params args <;> simp [hbp] at hent
      rw [← hent]
  refine ⟨callee, by rw [lir_enter_eq_of_agree hagree hg]; exact hent, fun x caller rest hdst => ?_⟩
  let dummy : Lir.Frame := { fn := p₂.funcs.size, label := 0, pos := 0, env := {}, dsts := [x] }
  rcases hrun x dummy [] rfl with ⟨c, mem', w, hst, hpost⟩ | ⟨c, s', r, hst, hfail, hne⟩
  · left
    refine ⟨c, mem', w, ?_, hpost⟩
    exact star_transport_to_ret hagree hclosed hdst hst rfl (active := [callee]) rfl
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rw [hcfn]; exact hg)
  · right
    exact star_transport_to_fail hagree hclosed hdst hst hfail hne (active := [callee]) rfl
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rw [hcfn]; exact hg)

/-- All runtime procedures referenced by `(procs, sc, bc)` reside at indices `≥ base`. -/
structure RuntimeAbove (base : FunId) (procs : BigNatProcs) (sc : StrCtx) (bc : BigNatLitCtx) : Prop where
  add : base ≤ procs.add
  sub : base ≤ procs.sub
  pred : base ≤ procs.pred
  mul : base ≤ procs.mul
  div : base ≤ procs.div
  mod : base ≤ procs.mod
  pow : base ≤ procs.pow
  gcd : base ≤ procs.gcd
  beq : base ≤ procs.beq
  ble : base ≤ procs.ble
  blt : base ≤ procs.blt
  land : base ≤ procs.land
  lor : base ≤ procs.lor
  xor : base ≤ procs.xor
  shl : base ≤ procs.shl
  shr : base ≤ procs.shr
  litNat : ∀ n fn, bc.litFns.lookup n = some fn → base ≤ fn
  litStr : ∀ s fn, sc.strFns.lookup s = some fn → base ≤ fn

/-- Transport an entire `BigNatRuntimeEnv` from the final lowered program `p₂` to any
stage program `p₁` sharing all runtime functions at indices `≥ base`. -/
theorem BigNatRuntimeEnv.transport_above {p₁ p₂ : Lir.Program} {base : FunId} {ctx : Word}
    {procs : BigNatProcs} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    (hagree : ∀ f, base ≤ f → p₁.funcs[f]? = p₂.funcs[f]?)
    (hclosed : FuncsClosedAbove base p₂)
    (hab : RuntimeAbove base procs sc bc)
    (henv : BigNatRuntimeEnv p₂ ctx procs sc bc tWord fWord) :
    BigNatRuntimeEnv p₁ ctx procs sc bc tWord fWord where
  add m b l p q wa wb hb ha hb' := (henv.add m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.add
  sub m b l p q wa wb hb ha hb' := (henv.sub m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.sub
  pred m b l p wa hb ha := (henv.pred m b l p wa hb ha).transport_above hagree hclosed hab.pred
  mul m b l p q wa wb hb ha hb' := (henv.mul m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.mul
  div m b l p q wa wb hb ha hb' := (henv.div m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.div
  mod m b l p q wa wb hb ha hb' := (henv.mod m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.mod
  pow m b l p q wa wb hb ha hb' := (henv.pow m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.pow
  gcd m b l p q wa wb hb ha hb' := (henv.gcd m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.gcd
  beq m b l p q wa wb hb ha hb' := (henv.beq m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.beq
  ble m b l p q wa wb hb ha hb' := (henv.ble m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.ble
  blt m b l p q wa wb hb ha hb' := (henv.blt m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.blt
  land m b l p q wa wb hb ha hb' := (henv.land m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.land
  lor m b l p q wa wb hb ha hb' := (henv.lor m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.lor
  xor m b l p q wa wb hb ha hb' := (henv.xor m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.xor
  shl m b l p q wa wb hb ha hb' := (henv.shl m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.shl
  shr m b l p q wa wb hb ha hb' := (henv.shr m b l p q wa wb hb ha hb').transport_above hagree hclosed hab.shr
  rodataNat_ok := henv.rodataNat_ok
  litNatFn_ok m b l n fn hb hlu hge := (henv.litNatFn_ok m b l n fn hb hlu hge).transport_above hagree hclosed (hab.litNat n fn hlu)
  rodataStr_ok := henv.rodataStr_ok
  litStrFn_ok m b l s fn hb hlu := (henv.litStrFn_ok m b l s fn hb hlu).transport_above hagree hclosed (hab.litStr s fn hlu)

/-! ## Section 2: Program-Level State Relation (`RelRepBig`) -/

/-- Return representation compatibility: any value valid at `src` is valid at `dst` without coercion. -/
def RetCompat (src dst : Fir.Rep) : Prop :=
  src = dst ∨ dst = .erased ∨ (src = .tobj ∧ dst = .obj)

theorem RetCompat.refl (r : Fir.Rep) : RetCompat r r := Or.inl rfl

theorem RetCompat.trans {r₁ r₂ r₃ : Fir.Rep} (h₁ : RetCompat r₁ r₂) (h₂ : RetCompat r₂ r₃) :
    RetCompat r₁ r₃ := by
  rcases h₁ with rfl | rfl | ⟨rfl, rfl⟩
  · exact h₂
  · rcases h₂ with rfl | rfl | ⟨h, _⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · cases h
  · rcases h₂ with rfl | rfl | ⟨h, _⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · cases h

theorem RetCompat.repVal {T : Tables} {Pw : List Word} {ctx b lim : Word} {mem : Memory}
    {src dst : Fir.Rep} {v : Own.RVal} {w : Word}
    (hc : RetCompat src dst) (hv : RepValBig T Pw ctx b lim mem src v w) :
    RepValBig T Pw ctx b lim mem dst v w := by
  rcases hc with rfl | rfl | ⟨rfl, rfl⟩
  · exact hv
  · exact trivial
  · cases v with
    | lit l =>
      cases l with
      | nat n => exact Or.inl hv
      | str s => exact hv
    | ctor0 _ => exact hv
    | loc _ => exact hv
    | erased => exact hv

/-- Call destination compatibility: either no post-call coercion is needed (`RetCompat`),
or a raw 64-bit `.word` return is coerced via `box64` (`.obj`) or `promoteRaw64ToNatVal` (`.tobj`). -/
def CallRetCompat (calleeRet dstRep : Fir.Rep) : Prop :=
  RetCompat calleeRet dstRep ∨ (calleeRet = .word ∧ (dstRep = .obj ∨ dstRep = .tobj))

/-- Target stage invariants for `lowerRepBig` (unpruned stage with `rc.enabled = false`). -/
structure TargetRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (tWord fWord : Word)
    (lp : Lir.Program) (ctx : Word) : Prop where
  noOvf : LirProgramNoOvf lp
  rcOff : rc.enabled = false
  ctorCert : CtorCertOk (tables P) cert
  bools : BoolsOk (tables P)
  boolWords : (tables P).bools = some (tWord, fWord)
  noRodata : bc.rodataAddrs = []
  env : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord
  fn : ∀ {f : Nat} {fd : Cfg.Fun}, P.fun? f = some fd →
    ∃ F starts, lp.funcs[f]? = some F ∧ LoweredRepBig (tables P) procs cert sc bc rc f fd F starts

/-- Where the code for the rest of Cfg frame `fr` starts in Lir frame `lfr`. -/
def PosAtRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (lp : Lir.Program)
    (fr : Cfg.Frame) (lfr : Lir.Frame) (fd : Cfg.Fun) (b : Cfg.Block) : Prop :=
  ∃ (F : Lir.Func) (starts : NatMap Nat) (off : Nat) (C : List PBlock) (st stF : St),
    P.fun? fr.fn = some fd ∧ fd.blocks[fr.blk]? = some b ∧ lp.funcs[fr.fn]? = some F ∧
    LoweredRepBig (tables P) procs cert sc bc rc fr.fn fd F starts ∧
    starts.get? fr.blk = some off ∧ Holds fr.fn F off starts C ∧
    (restActRepBig fr.fn (tables P) procs cert (cert.funCert fr.fn)
      (blockRepsOf (cert.funCert fr.fn) fd) (useCounts fd) fr.blk b sc bc rc fr.rest).run st = .ok ((), stF) ∧
    Ext C stF ∧ Labels st ∧ Open st ∧ supOf fd ≤ st.fresh ∧
    (∃ pre, pre ++ fr.rest = b.body) ∧
    lfr.fn = fr.fn ∧ lfr.label = off + st.cur ∧ lfr.pos = st.acc.length

/-- In a fused strict-64 block past its comparison: Cfg's comparison operands and result are known. -/
def FusedDoneRepBig (T : Tables) (fc : Fir.Rep.FunCert) (fd : Cfg.Fun) (b : Cfg.Block) (fr : Cfg.Frame) : Prop :=
  ∀ init c a a', fusableRepBig T fc (useCounts fd) b = some (init, c, a, a') → fr.rest = [] →
    ∃ x op va vb v, b.body = init ++ [.bind x (.fir (.prim op [a, a']))] ∧
      Own.evalArgs fr.env [a, a'] = some [va, vb] ∧ Own.primResult (ownTables T) op [va, vb] = .ok v ∧
      fr.env.get? x = some v

/-- A running frame: either in normal lock-step position at `fr.rest`, or mid-way through a
fused `matchLimbPair` (Cfg has stepped over `i1` into `i2 :: is'`, while Lir remains at
`i1 :: i2 :: is'` and will execute `emitLimbPairBig` when Cfg steps over `i2`). -/
def RunAtRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (lp : Lir.Program)
    (Pw : List Word) (ctx b lim : Word) (mem : Memory) (H : Own.Heap)
    (fr : Cfg.Frame) (lfr : Lir.Frame) : Prop :=
  lfr.dsts = [] ∧ ∃ fd blk,
    (PosAtRepBig P procs cert sc bc rc lp fr lfr fd blk ∧
      RepEnvRel (tables P) (cert.funCert fr.fn) Pw (FusedRepBig (tables P) (cert.funCert fr.fn) fd)
        (supOf fd) ctx b lim mem fr.env lfr.env ∧
      FusedDoneRepBig (tables P) (cert.funCert fr.fn) fd blk fr) ∨
    (∃ i1 i2 is' kind r1 r2 as x1 rhs1 ρOld v1,
      fr.rest = i2 :: is' ∧
      i1 = .bind x1 rhs1 ∧
      matchLimbPair i1 i2 = some (kind, r1, r2, as) ∧
      fr.env = ρOld.insert x1 v1 ∧
      Own.evalRhs .immortal (ownTables (tables P)) ρOld H rhs1 = .ok (v1, H) ∧
      (∀ a ∈ as, ∀ y, a = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y ∧
        (cert.funCert fr.fn).varRep y ≠ .erased) ∧
      PosAtRepBig P procs cert sc bc rc lp { fr with rest := i1 :: i2 :: is', env := ρOld } lfr fd blk ∧
      RepEnvRel (tables P) (cert.funCert fr.fn) Pw (FusedRepBig (tables P) (cert.funCert fr.fn) fd)
        (supOf fd) ctx b lim mem ρOld lfr.env)

/-- Post-call action waiting in a suspended caller frame `lfr` after a call returning at `calleeRet`. -/
inductive CallPostRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (lp : Lir.Program)
    (fr : Cfg.Frame) (x : Nat) (fd : Cfg.Fun) (blk : Cfg.Block)
    (lfr : Lir.Frame) : Fir.Rep → Prop where
  | direct {calleeRet : Fir.Rep}
      (hdst : lfr.dsts = [x])
      (hcompat : RetCompat calleeRet ((cert.funCert fr.fn).varRep x))
      (hpos : PosAtRepBig P procs cert sc bc rc lp fr lfr fd blk) :
      CallPostRepBig P procs cert sc bc rc lp fr x fd blk lfr calleeRet
  | coerceBox64 {tmp : VReg}
      {F : Lir.Func} {starts : NatMap Nat} {off : Nat} {C : List PBlock} {st2 st3 stF : St}
      (hdst : lfr.dsts = [tmp])
      (hrx : (cert.funCert fr.fn).varRep x = .obj)
      (hfd : P.fun? fr.fn = some fd) (hblk : fd.blocks[fr.blk]? = some blk)
      (hF : lp.funcs[fr.fn]? = some F)
      (hL : LoweredRepBig (tables P) procs cert sc bc rc fr.fn fd F starts)
      (hoff : starts.get? fr.blk = some off) (hH : Holds fr.fn F off starts C)
      (hbox : (box64 x (.v tmp)).run st2 = .ok ((), st3))
      (hrest : (restActRepBig fr.fn (tables P) procs cert (cert.funCert fr.fn)
        (blockRepsOf (cert.funCert fr.fn) fd) (useCounts fd) fr.blk blk sc bc rc fr.rest).run st3 = .ok ((), stF))
      (hC : Ext C stF) (hl2 : Labels st2) (ho2 : Open st2)
      (hsup : supOf fd ≤ st2.fresh) (htmpLt : tmp < st2.fresh) (hsupLeTmp : supOf fd ≤ tmp)
      (hpre : ∃ pre, pre ++ fr.rest = blk.body)
      (hfn : lfr.fn = fr.fn) (hlab : lfr.label = off + st2.cur) (hposn : lfr.pos = st2.acc.length) :
      CallPostRepBig P procs cert sc bc rc lp fr x fd blk lfr .word
  | coercePromote {tmp : VReg}
      {F : Lir.Func} {starts : NatMap Nat} {off : Nat} {C : List PBlock} {st2 st3 stF : St}
      (hdst : lfr.dsts = [tmp])
      (hrx : (cert.funCert fr.fn).varRep x = .tobj)
      (hfd : P.fun? fr.fn = some fd) (hblk : fd.blocks[fr.blk]? = some blk)
      (hF : lp.funcs[fr.fn]? = some F)
      (hL : LoweredRepBig (tables P) procs cert sc bc rc fr.fn fd F starts)
      (hoff : starts.get? fr.blk = some off) (hH : Holds fr.fn F off starts C)
      (hprom : (promoteRaw64ToNatVal x (.v tmp)).run st2 = .ok ((), st3))
      (hrest : (restActRepBig fr.fn (tables P) procs cert (cert.funCert fr.fn)
        (blockRepsOf (cert.funCert fr.fn) fd) (useCounts fd) fr.blk blk sc bc rc fr.rest).run st3 = .ok ((), stF))
      (hC : Ext C stF) (hl2 : Labels st2) (ho2 : Open st2)
      (hsup : supOf fd ≤ st2.fresh) (htmpLt : tmp < st2.fresh) (hsupLeTmp : supOf fd ≤ tmp)
      (hpre : ∃ pre, pre ++ fr.rest = blk.body)
      (hfn : lfr.fn = fr.fn) (hlab : lfr.label = off + st2.cur) (hposn : lfr.pos = st2.acc.length) :
      CallPostRepBig P procs cert sc bc rc lp fr x fd blk lfr .word

/-- A suspended caller waiting for a return value at representation `calleeRet`. -/
def SuspAtRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (lp : Lir.Program)
    (Pw : List Word) (ctx b lim : Word) (mem : Memory)
    (calleeRet : Fir.Rep) (p : Cfg.Frame × Nat) (lfr : Lir.Frame) : Prop :=
  ∃ fd blk,
    CallPostRepBig P procs cert sc bc rc lp p.1 p.2 fd blk lfr calleeRet ∧
    RepEnvRel (tables P) (cert.funCert p.1.fn) Pw (FusedRepBig (tables P) (cert.funCert p.1.fn) fd)
      (supOf fd) ctx b lim mem p.1.env lfr.env ∧
    p.2 < supOf fd ∧
    ((fusableRepBig (tables P) (cert.funCert p.1.fn) (useCounts fd) blk).isNone = true ∨ p.1.rest ≠ [])

theorem SuspAtRepBig.mono {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {lp : Lir.Program}
    {Pw Pw' : List Word} {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {calleeRet : Fir.Rep}
    {p : Cfg.Frame × Nat} {lfr : Lir.Frame}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat) (hP : Pw <+: Pw')
    (h : SuspAtRepBig P procs cert sc bc rc lp Pw ctx b₁ lim m₁ calleeRet p lfr) :
    SuspAtRepBig P procs cert sc bc rc lp Pw' ctx b₂ lim m₂ calleeRet p lfr := by
  obtain ⟨fd, blk, hpost, hρ, hx, hf⟩ := h
  exact ⟨fd, blk, hpost, hρ.mono hb₁ hb₂ hext hle hP, hx, hf⟩

/-- Call-stack relation tracking expected return representations across calls and tail calls. -/
inductive StackRelRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (lp : Lir.Program)
    (Pw : List Word) (ctx b lim : Word) (mem : Memory) (rootRet : Fir.Rep) :
    Fir.Rep → List (Cfg.Frame × Nat) → List Lir.Frame → Prop where
  | nil {curRet : Fir.Rep} (hret : RetCompat curRet rootRet) :
      StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet curRet [] []
  | cons {curRet callerRet : Fir.Rep} {fr : Cfg.Frame} {x : Nat} {stk : List (Cfg.Frame × Nat)}
      {lfr : Lir.Frame} {lrest : List Lir.Frame}
      (hret : RetCompat curRet callerRet)
      (hsusp : SuspAtRepBig P procs cert sc bc rc lp Pw ctx b lim mem callerRet (fr, x) lfr)
      (htail : StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet
        (cert.funCert fr.fn).ret stk lrest) :
      StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet curRet ((fr, x) :: stk) (lfr :: lrest)

theorem StackRelRepBig.weaken {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {lp : Lir.Program}
    {Pw : List Word} {ctx b lim : Word} {mem : Memory} {rootRet r₁ r₂ : Fir.Rep}
    {stk : List (Cfg.Frame × Nat)} {lrest : List Lir.Frame}
    (hc : RetCompat r₁ r₂)
    (h : StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet r₂ stk lrest) :
    StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet r₁ stk lrest := by
  cases h with
  | nil hret => exact .nil (hc.trans hret)
  | cons hret hsusp htail => exact .cons (hc.trans hret) hsusp htail

theorem StackRelRepBig.mono {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {lp : Lir.Program}
    {Pw Pw' : List Word} {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {rootRet curRet : Fir.Rep}
    {stk : List (Cfg.Frame × Nat)} {lrest : List Lir.Frame}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat) (hP : Pw <+: Pw')
    (h : StackRelRepBig P procs cert sc bc rc lp Pw ctx b₁ lim m₁ rootRet curRet stk lrest) :
    StackRelRepBig P procs cert sc bc rc lp Pw' ctx b₂ lim m₂ rootRet curRet stk lrest := by
  induction h with
  | nil hret => exact .nil hret
  | cons hret hsusp _ ih => exact .cons hret (hsusp.mono hb₁ hb₂ hext hle hP) ih

/-- **Program-level state relation** for `lowerRepBig` (between Cfg and the unpruned Lir stage). -/
def RelRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (lp : Lir.Program)
    (rootRet : Fir.Rep) (ctx lim : Word) (s₁ : Cfg.State) (s₂ : Lir.State) : Prop :=
  s₂.ctx = ctx ∧ ∃ Pw b, BigHeapAt (tables P) cert Pw (heapOf s₁) ctx s₂.mem b lim ∧
    match s₁ with
    | .run fr stk H => ∃ lfr lrest, s₂.stack = lfr :: lrest ∧
        RunAtRepBig P procs cert sc bc rc lp Pw ctx b lim s₂.mem H fr lfr ∧
        StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim s₂.mem rootRet
          (cert.funCert fr.fn).ret stk lrest
    | .call g vs stk _ => ∃ ws lrest,
        ws.length = vs.length ∧
        (∀ i v w, vs[i]? = some v → ws[i]? = some w →
          RepValBig (tables P) Pw ctx b lim s₂.mem ((cert.funCert g).params.getD i .tobj) v w) ∧
        StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim s₂.mem rootRet
          (cert.funCert g).ret stk lrest ∧
        ∀ callee, Lir.enter lp g ws = some callee →
          Lir.step lp s₂ = .next { s₂ with stack := callee :: lrest } true
    | .ret v stk _ => ∃ lfr lrest curRet w, s₂.stack = lfr :: lrest ∧
        RepValBig (tables P) Pw ctx b lim s₂.mem curRet v w ∧
        RetAt lp lfr w ∧
        StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim s₂.mem rootRet curRet stk lrest

/-- **Related final results** for `lowerRepBig`: one word related at `rootRet` under `BigHeapAt`. -/
def ResRepBig (T : Tables) (cert : Fir.Rep.Cert) (rootRet : Fir.Rep) (ctx lim : Word)
    (r₁ : Own.RVal × Own.Heap) (r₂ : List Word × Memory) : Prop :=
  ∃ Pw b w, r₂.1 = [w] ∧
    RepValBig T Pw ctx b lim r₂.2 rootRet r₁.1 w ∧
    BigHeapAt T cert Pw r₁.2 ctx r₂.2 b lim

/-! ## Section 3: Certificate & State Representation Obligations -/

/-- Argument-list representation compatibility for `operandsAtRepsBig` (calls, tail calls, edges). -/
def ArgsRepOk (fc : Fir.Rep.FunCert) (expectedReps : List Fir.Rep) (ρ : Own.Env)
    (as : List Fir.Arg) : Prop :=
  (∀ i a, as[i]? = some a → ArgCompatRep fc a (expectedReps.getD i .tobj)) ∧
  (∀ i a va, as[i]? = some a → Own.evalArg ρ a = some va →
    expectedReps.getD i .tobj = .word →
    (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
    (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) ∧
  (∀ i a va, as[i]? = some a → Own.evalArg ρ a = some va →
    (expectedReps.getD i .tobj = .tobj ∨ expectedReps.getD i .tobj = .obj) →
    ∀ y, a = .var y → fc.varRep y = .word → ∃ n, va = .lit (.nat n))

/-- Single-argument representation compatibility for `operandAtRepBig` (returns). -/
def ArgRepOk (fc : Fir.Rep.FunCert) (expected : Fir.Rep) (ρ : Own.Env) (a : Fir.Arg) : Prop :=
  ArgCompatRep fc a expected ∧
  (∀ va, Own.evalArg ρ a = some va → expected = .word →
    (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
    (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) ∧
  (∀ va, Own.evalArg ρ a = some va → (expected = .tobj ∨ expected = .obj) →
    ∀ y, a = .var y → fc.varRep y = .word → ∃ n, va = .lit (.nat n))

/-- Static program-level representation certificate invariants. -/
structure CertProgOk (P : Cfg.Program) (cert : Fir.Rep.Cert) (tWord fWord : Word) : Prop where
  ctorCert : CtorCertOk (tables P) cert
  bools : BoolsOk (tables P)
  boolWords : (tables P).bools = some (tWord, fWord)
  noArrays : cert.hasArrays = false
  fnParams : ∀ {f : Nat} {fd : Cfg.Fun} {b0 : Cfg.Block},
    P.fun? f = some fd → fd.blocks[0]? = some b0 →
    (cert.funCert f).params = b0.params.map (fun p => (cert.funCert f).varRep p.1)

/-- Per-state representation and switch-dispatch obligations at a Cfg state `s`. -/
def StateRepOk (P : Cfg.Program) (cert : Fir.Rep.Cert) : Cfg.State → Prop
  | .run fr _ H =>
    ∀ fd b, P.fun? fr.fn = some fd → fd.blocks[fr.blk]? = some b →
      let fc := cert.funCert fr.fn
      let D := FusedRepBig (tables P) fc fd
      match fr.rest with
      | [] =>
        match b.term with
        | .jump e =>
          ∀ tb, fd.blocks[e.target]? = some tb →
            ArgsRepOk fc (tb.params.map (fun p => fc.varRep p.1)) fr.env e.args
        | .switch x alts _ =>
          (match fusableRepBig (tables P) fc (useCounts fd) b with
           | some (_, _, a, a') => ∀ arg ∈ [a, a'], ∀ y, arg = .var y → fc.varRep y ≠ .erased
           | none => (fc.varRep x = .tobj ∨ fc.varRep x = .obj) ∧
               ∀ v, fr.env.get? x = some v → DispatchesBig (tables P) H v alts) ∧
          (∀ e tb, e ∈ b.term.edges → fd.blocks[e.target]? = some tb →
            ArgsRepOk fc (tb.params.map (fun p => fc.varRep p.1)) fr.env e.args)
        | .ret a => ArgRepOk fc fc.ret fr.env a
        | .tcall g as =>
          ArgsRepOk fc (cert.funCert g).params fr.env as ∧
          RetCompat (cert.funCert g).ret fc.ret
        | .trap => True
      | i :: is =>
        (match is with
         | i2 :: _ =>
           match matchLimbPair i i2 with
           | some (_, _, _, as) => ∀ a ∈ as, ∀ y, a = .var y → fc.varRep y ≠ .erased
           | none => True
         | [] => True) ∧
        (match i with
         | .bind x (.fir (.call g as)) =>
           ArgsRepOk fc (cert.funCert g).params fr.env as ∧
           CallRetCompat (cert.funCert g).ret (fc.varRep x)
         | .bind x r =>
           ∀ v H', Own.evalRhs .immortal (ownTables (tables P)) fr.env H r = .ok (v, H') →
             InstrRepOk (tables P) cert fc D fr.env v (.bind x r))
  | .ret v ((fr, x) :: _) _ =>
    let fc := cert.funCert fr.fn
    (fc.varRep x = .obj ∨ fc.varRep x = .tobj) → v ≠ .erased
  | _ => True

/-! ## Section 4: Entry, Return, and Final States -/

theorem repEnvRel_leaf (T : Tables) (fc : Fir.Rep.FunCert) (Pw : List Word)
    (D : Nat → Prop) (sup : Nat) (ctx b lim : Word) (mem : Memory) (ρl : Lir.Env) :
    RepEnvRel T fc Pw D sup ctx b lim mem .leaf ρl where
  dom h := by simp [NatMap.get?] at h
  val h := by simp [NatMap.get?] at h

theorem RepEnvRel.insert2_frame {T : Tables} {fc : Fir.Rep.FunCert} {Pw : List Word}
    {D : Nat → Prop} {sup : Nat} {ctx bump limit : Word} {m : Memory}
    {ρ : Own.Env} {ρl ρl' : Lir.Env} {x1 x2 : Nat} {v1 v2 : Own.RVal} {w1 w2 : Word}
    (h : RepEnvRel T fc Pw D sup ctx bump limit m ρ ρl)
    (hx1 : x1 < sup) (hx2 : x2 < sup) (hne : x1 ≠ x2)
    (hr1 : ρl'[x1]? = some w1) (hr2 : ρl'[x2]? = some w2)
    (hv1 : RepValBig T Pw ctx bump limit m (fc.varRep x1) v1 w1)
    (hv2 : RepValBig T Pw ctx bump limit m (fc.varRep x2) v2 w2)
    (hfr : ∀ z, z < sup → z ≠ x1 → z ≠ x2 → ρl'[z]? = ρl[z]?) :
    RepEnvRel T fc Pw D sup ctx bump limit m ((ρ.insert x1 v1).insert x2 v2) ρl' where
  dom hy := by
    rw [NatMap.get?_insert] at hy
    split at hy
    · omega
    · rw [NatMap.get?_insert] at hy
      split at hy
      · omega
      · exact h.dom hy
  val hy hD := by
    rw [NatMap.get?_insert] at hy
    split at hy
    · rename_i hy2; subst hy2; cases hy; exact ⟨w2, hr2, hv2⟩
    · rename_i hy2
      rw [NatMap.get?_insert] at hy
      split at hy
      · rename_i hy1; subst hy1; cases hy; exact ⟨w1, hr1, hv1⟩
      · rename_i hy1
        obtain ⟨w, hw, hv⟩ := h.val hy hD
        exact ⟨w, (hfr _ (h.dom hy) hy1 hy2).trans hw, hv⟩

theorem runAt_head_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {lp : Lir.Program}
    (hrc : rc.enabled = false)
    {Pw : List Word} {ctx b lim : Word} {mem : Memory} {H : Own.Heap}
    {f : Nat} {fd : Cfg.Fun} {F : Lir.Func} {starts : NatMap Nat}
    (hfd : P.fun? f = some fd) (hF : lp.funcs[f]? = some F)
    (hL : LoweredRepBig (tables P) procs cert sc bc rc f fd F starts)
    {i : Nat} {blk : Cfg.Block} (hb : fd.blocks[i]? = some blk)
    {o : Nat} (ho : starts.get? i = some o) {env : Own.Env} {ρl : Lir.Env}
    (hρ : RepEnvRel (tables P) (cert.funCert f) Pw (FusedRepBig (tables P) (cert.funCert f) fd)
      (supOf fd) ctx b lim mem env ρl) :
    RunAtRepBig P procs cert sc bc rc lp Pw ctx b lim mem H
      { fn := f, blk := i, rest := blk.body, env } { fn := f, label := o, pos := 0, env := ρl } := by
  obtain ⟨off, C, fr, stF, hoff, hH, hsup, hrun, hC, -⟩ := hL.chunk hb
  rw [ho] at hoff; cases hoff
  refine ⟨rfl, fd, blk, Or.inl ⟨⟨F, starts, o, C, openSt fr (headParams fd i blk), stF,
    hfd, hb, hF, hL, ho, hH, ?_, hC, labels_openSt _ _, open_openSt _ _, hsup, ⟨[], rfl⟩,
    rfl, by simp [openSt], by simp [openSt]⟩, hρ, ?_⟩⟩
  · rw [restActRepBig_body hrc]; exact hrun
  · intro init c a a' hf hr
    exact absurd hr (fusable_body_ne (fusableRepBig_some hf).1)

/-- **Function entry on related arguments**: Lir enters function `g` and reaches block 0's chunk
with zero charges and all entry parameters bound to related words. -/
theorem entry_rel_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    (hfp : ∀ {f : Nat} {fd : Cfg.Fun} {b0 : Cfg.Block}, P.fun? f = some fd → fd.blocks[0]? = some b0 →
      (cert.funCert f).params = b0.params.map (fun p => (cert.funCert f).varRep p.1))
    {g : Nat} {fd : Cfg.Fun} {b0 : Cfg.Block}
    (hfd : P.fun? g = some fd) (hb0 : fd.blocks[0]? = some b0)
    {vs : List Own.RVal} {ws : List Word} {Pw : List Word} {b : Word}
    {H : Own.Heap} {mem : Memory}
    (hlen : vs.length = b0.params.length) (hwlen : ws.length = vs.length)
    (hws : ∀ i v w, vs[i]? = some v → ws[i]? = some w →
      RepValBig (tables P) Pw ctx b lim mem ((cert.funCert g).params.getD i .tobj) v w)
    (hheap : BigHeapAt (tables P) cert Pw H ctx mem b lim)
    {stk : List (Cfg.Frame × Nat)} {lrest : List Lir.Frame}
    (hstk : StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet (cert.funCert g).ret stk lrest) :
    ∃ callee, Lir.enter lp g ws = some callee ∧
      ∃ s₂', Sem.Star (Lir.semStep lp) { mem, ctx, stack := callee :: lrest } 0 s₂' ∧
        RelRepBig P procs cert sc bc rc lp rootRet ctx lim
          (.run { fn := g, blk := 0, rest := b0.body, env := Own.bindAll .leaf (b0.params.map (·.1)) vs } stk H)
          s₂' := by
  obtain ⟨F, starts, hF, hL⟩ := ht.fn hfd
  obtain ⟨o0, ho0, hentry⟩ := hL.entry hb0
  have hparams : (cert.funCert g).params = (b0.params.map (·.1)).map (cert.funCert g).varRep := by
    rw [hfp hfd hb0, List.map_map]; rfl
  rw [hparams] at hws
  have hwlen' : ws.length = b0.params.length := hwlen.trans hlen
  have hρ0 := repEnvRel_leaf (tables P) (cert.funCert g) Pw
    (FusedRepBig (tables P) (cert.funCert g) fd) (supOf fd) ctx b lim mem {}
  rcases hentry with ⟨hm, rfl, hps⟩ | ⟨hm, hF0, hpos, hnd, -, hplen⟩
  · obtain ⟨ρ0, hbind⟩ := bindParams_some {} (ps := F.params) (ws := ws) (by rw [hps]; simpa using hwlen'.symm)
    have henter : Lir.enter lp g ws = some { fn := g, label := 0, pos := 0, env := ρ0 } := by
      simp [Lir.enter, hF, hbind]
    obtain ⟨ρ0', hb', hρ⟩ := bind_rel_repBig hρ0 (by simp [hlen]) hwlen hws (params_lt_sup hb0)
    rw [hps] at hbind; rw [hbind] at hb'; cases hb'
    refine ⟨_, henter, _, .refl _, rfl, Pw, b, hheap, _, lrest, rfl, ?_, hstk⟩
    have := runAt_head_repBig (Pw := Pw) (b := b) (lim := lim) (H := H) ht.rcOff hfd hF hL hb0 ho0 hρ
    simpa [headParams, hm] using this
  · obtain ⟨ρ0, hbind⟩ := bindParams_some {} (ps := F.params) (ws := ws) (by rw [hplen, hwlen'])
    have henter : Lir.enter lp g ws = some { fn := g, label := 0, pos := 0, env := ρ0 } := by
      simp [Lir.enter, hF, hbind]
    obtain ⟨tb, htb, htp⟩ := hL.head hb0 ho0
    have htp' : tb.params = b0.params.map (·.1) := by rw [htp]; simp [headParams, hm]
    obtain ⟨ρ1, hb1, hρ⟩ := bind_rel_repBig
      (repEnvRel_leaf (tables P) (cert.funCert g) Pw (FusedRepBig (tables P) (cert.funCert g) fd)
        (supOf fd) ctx b lim mem ρ0)
      (by simp [hlen]) hwlen hws (params_lt_sup hb0)
    have h2 := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := lrest) (pos := 0) (ρ := ρ0)
      (e := { target := o0, args := F.params.map .v }) (vals := ws) (ρ' := ρ1) hF hF0 rfl rfl
      (evalArgs_bindParams hnd hbind) htb (by rw [htp']; exact hb1)
    have hc : decide (o0 ≤ 0) = false := by simp; omega
    rw [hc] at h2
    exact ⟨_, henter, _, Lir.star_of_step h2, rfl, Pw, b, hheap, _, lrest, rfl,
      runAt_head_repBig ht.rcOff hfd hF hL hb0 ho0 hρ, hstk⟩

/-- **Cfg's entry of a function is Lir's.** -/
theorem step_enter_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    (hfp : ∀ {f : Nat} {fd : Cfg.Fun} {b0 : Cfg.Block}, P.fun? f = some fd → fd.blocks[0]? = some b0 →
      (cert.funCert f).params = b0.params.map (fun p => (cert.funCert f).varRep p.1))
    {g : Nat} {vs : List Own.RVal} {stk : List (Cfg.Frame × Nat)} {H : Own.Heap} {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.call g vs stk H) s₂)
    {s₁' : Cfg.State} (hs : Cfg.step .immortal P (.call g vs stk H) = .next s₁' true) :
    ∃ c s₂', Sem.Star (Lir.semStep lp) s₂ c s₂' ∧ 1 ≤ c ∧
      RelRepBig P procs cert sc bc rc lp rootRet ctx lim s₁' s₂' := by
  obtain ⟨hctx, Pw, b, hheap, ws, lrest, hwlen, hws, hstk, hstep⟩ := hrel
  simp only [Cfg.step] at hs
  cases hfd : P.fun? g with
  | none => simp [hfd] at hs
  | some fd =>
    simp only [hfd, Cfg.Fun.block?] at hs
    cases hb0 : fd.blocks[0]? with
    | none => simp [hb0] at hs
    | some b0 =>
      simp only [hb0] at hs
      split at hs
      · rename_i hlen
        simp only [Sem.Step.next.injEq, and_true] at hs
        subst hs
        obtain ⟨callee, he, s₂', hst, hrel'⟩ :=
          entry_rel_repBig (ctx := ctx) ht hfp hfd hb0 hlen hwlen hws hheap hstk
        have h1 := hstep _ he
        refine ⟨1 + 0, s₂', (Lir.star_of_step h1).trans ?_, by omega, hrel'⟩
        rw [hctx]; exact hst
      · cases hs

/-- **Cfg's return to a suspended caller**: runs `Lir.step_ret_caller` followed by any
post-call coercion (`box64` or `promoteRaw64ToNatVal`), or fails without `.natOverflow`. -/
theorem step_return_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    {v : Own.RVal} {fr : Cfg.Frame} {x : Nat} {stk : List (Cfg.Frame × Nat)} {H : Own.Heap}
    {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.ret v ((fr, x) :: stk) H) s₂)
    (hneErased : ((cert.funCert fr.fn).varRep x = .obj ∨ (cert.funCert fr.fn).varRep x = .tobj) → v ≠ .erased) :
    (∃ c s₂', Sem.Star (Lir.semStep lp) s₂ c s₂' ∧
      RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.run { fr with env := fr.env.insert x v } stk H) s₂') ∨
    FailsNoOvf lp s₂ := by
  obtain ⟨hctx, Pw, b, hheap, lfr, lrest, curRet, w, hst, hv, hretAt, hstk⟩ := hrel
  cases hstk with
  | @cons _ callerRet _ _ _ clfr lrest' hrc hsusp htail =>
    obtain ⟨fd, blk, hpost, hρ, hx, hfus⟩ := hsusp
    obtain ⟨hd, F, lb, la, hF, hlb, hpos, hterm, hla⟩ := hretAt
    have hfv := hrc.repVal hv
    have hfzDone : FusedDoneRepBig (tables P) (cert.funCert fr.fn) fd blk { fr with env := fr.env.insert x v } := by
      intro init c a a' hf hnil
      rcases hfus with hnone | hne
      · simp [hf] at hnone
      · exact absurd hnil hne
    cases hpost with
    | direct hdst hcompat hposC =>
      have hstep := Lir.step_ret_caller (p := lp) (mem := s₂.mem) (ctx := s₂.ctx) (fr := lfr)
        (caller := clfr) (rest' := lrest') (ρ := clfr.env.insert x w) (vals := [w])
        hF hlb hpos hterm (by simp [Lir.evalArgs_cons, Lir.evalArgs_nil, hla]) (by rw [hdst]; simp [Lir.bindParams])
      have hsEq : s₂ = { mem := s₂.mem, ctx := s₂.ctx, stack := lfr :: clfr :: lrest' } := by
        cases s₂; simp_all
      have hρ' := hρ.insert_frame hx (Lir.env_insert_self _ _ _) (hcompat.repVal hfv)
        (fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx))
      left
      refine ⟨0, { mem := s₂.mem, ctx := s₂.ctx, stack := { clfr with env := clfr.env.insert x w, dsts := [] } :: lrest' },
        by rw [hsEq]; exact Lir.star_of_step hstep, hctx, Pw, b, hheap, _, lrest', rfl,
        ⟨rfl, fd, blk, Or.inl ⟨?_, hρ', hfzDone⟩⟩, htail⟩
      obtain ⟨F', starts', off', C', st', stF', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hposC
      exact ⟨F', starts', off', C', st', stF', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    | @coerceBox64 tmp F' starts' off' C' st2 st3 stF hdst hrx hfd hblk hF' hL hoff hH hbox hrestC
        hC hl2 ho2 hsup htmpLt hsupLeTmp hpre hfn hlab hposn =>
      have hstep := Lir.step_ret_caller (p := lp) (mem := s₂.mem) (ctx := s₂.ctx) (fr := lfr)
        (caller := clfr) (rest' := lrest') (ρ := clfr.env.insert tmp w) (vals := [w])
        hF hlb hpos hterm (by simp [Lir.evalArgs_cons, Lir.evalArgs_nil, hla]) (by rw [hdst]; simp [Lir.bindParams])
      have hsEq : s₂ = { mem := s₂.mem, ctx := s₂.ctx, stack := lfr :: clfr :: lrest' } := by
        cases s₂; simp_all
      have h1 : Sem.Star (Lir.semStep lp) s₂ 0
          (Lir.atState s₂.mem ctx fr.fn (off' + st2.cur) st2.acc.length (clfr.env.insert tmp w) lrest') := by
        rw [hsEq, ← hctx]
        have hst' := Lir.star_of_step hstep
        simpa [Lir.atState, hfn, hlab, hposn] using hst'
      have hneE : v ≠ .erased := hneErased (Or.inl hrx)
      have hvNat : ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64 ∧ w.toNat = n := by
        cases v with
        | lit l =>
          cases l with
          | nat n => exact ⟨n, rfl, hfv.1, by rw [hfv.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfv.1]⟩
          | str _ => cases hfv
        | ctor0 _ | loc _ => cases hfv
        | erased => exact absurd rfl hneE
      obtain ⟨n, rfl, hnLt, hwTo⟩ := hvNat
      obtain ⟨hgB, hl3, ho3⟩ := SafeM.box64_safe x (.v tmp) hbox hl2 ho2
      have hg3F : Grows st3 stF := restActRepBig_grows ht.rcOff hrestC hl3 ho3
      have hC3 : Ext C' st3 := hg3F.ext hC
      rcases box64_full_sim (sup := st2.fresh) (w := w) hF' hH hbox hC3 hl2 ho2 (Nat.le_refl _)
          (Nat.lt_of_lt_of_le hx hsup) (fun y hy => by cases hy; exact htmpLt)
          (clfr.env.insert tmp w) s₂.mem lrest' hheap.bumpAt (by simp [Lir.Arg.eval]) with
        ⟨cB, ρl', mem', b', hstarB, hextB, hb', hbleB, hboxW, hrxW, hfrB⟩ | hfailB
      · obtain ⟨b'', hheap', -⟩ := hheap.of_ext hextB
        have hbeq : b'' = b' := hheap'.bumpAt.unique_bump hb'; subst hbeq
        have hrepW : RepValBig (tables P) Pw ctx b'' lim mem' ((cert.funCert fr.fn).varRep x) (.lit (.nat n)) b := by
          rw [hrx]; exact Or.inr (by simpa [hwTo] using hboxW)
        have hρMono := hρ.mono hheap.bumpAt hb' hextB hbleB (List.prefix_refl Pw)
        have hρ' := hρMono.insert_frame hx hrxW hrepW (fun z hz hzx => by
          rw [hfrB z (Nat.lt_of_lt_of_le hz hsup) hzx]
          exact Lir.env_insert_ne _ _ (by omega))
        left
        refine ⟨0 + cB, _, h1.trans hstarB, rfl, Pw, b'', hheap', _, lrest', rfl,
          ⟨rfl, fd, blk, Or.inl ⟨⟨F', starts', off', C', st3, stF, hfd, hblk, hF', hL, hoff, hH,
            hrestC, hC, hl3, ho3, Nat.le_trans hsup hgB.fresh, hpre, rfl, rfl, rfl⟩, hρ', hfzDone⟩⟩,
          htail.mono hheap.bumpAt hb' hextB hbleB (List.prefix_refl Pw)⟩
      · exact Or.inr (hfailB.prepend h1)
    | @coercePromote tmp F' starts' off' C' st2 st3 stF hdst hrx hfd hblk hF' hL hoff hH hprom hrestC
        hC hl2 ho2 hsup htmpLt hsupLeTmp hpre hfn hlab hposn =>
      have hstep := Lir.step_ret_caller (p := lp) (mem := s₂.mem) (ctx := s₂.ctx) (fr := lfr)
        (caller := clfr) (rest' := lrest') (ρ := clfr.env.insert tmp w) (vals := [w])
        hF hlb hpos hterm (by simp [Lir.evalArgs_cons, Lir.evalArgs_nil, hla]) (by rw [hdst]; simp [Lir.bindParams])
      have hsEq : s₂ = { mem := s₂.mem, ctx := s₂.ctx, stack := lfr :: clfr :: lrest' } := by
        cases s₂; simp_all
      have h1 : Sem.Star (Lir.semStep lp) s₂ 0
          (Lir.atState s₂.mem ctx fr.fn (off' + st2.cur) st2.acc.length (clfr.env.insert tmp w) lrest') := by
        rw [hsEq, ← hctx]
        have hst' := Lir.star_of_step hstep
        simpa [Lir.atState, hfn, hlab, hposn] using hst'
      have hneE : v ≠ .erased := hneErased (Or.inr hrx)
      have hvNat : ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64 ∧ w.toNat = n := by
        cases v with
        | lit l =>
          cases l with
          | nat n => exact ⟨n, rfl, hfv.1, by rw [hfv.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfv.1]⟩
          | str _ => cases hfv
        | ctor0 _ | loc _ => cases hfv
        | erased => exact absurd rfl hneE
      obtain ⟨n, rfl, hnLt, hwTo⟩ := hvNat
      obtain ⟨hgP, hl3, ho3⟩ := SafeM.promoteRaw64ToNatVal_safe x (.v tmp) hprom hl2 ho2
      have hg3F : Grows st3 stF := restActRepBig_grows ht.rcOff hrestC hl3 ho3
      have hC3 : Ext C' st3 := hg3F.ext hC
      rcases promoteRaw64ToNatVal_full_sim (sup := st2.fresh) (w := w) hF' hH hprom hC3 hl2 (Nat.le_refl _)
          (fun y hy => by cases hy; exact htmpLt) (clfr.env.insert tmp w) s₂.mem lrest'
          hheap.bumpAt (by simp [Lir.Arg.eval]) with
        ⟨cP, ρl', mem', b', w', hstarP, hextP, hb', hbleP, hsnvW, hrxW, hfrP⟩ | hfailP
      · obtain ⟨b'', hheap', -⟩ := hheap.of_ext hextP
        have hbeq : b'' = b' := hheap'.bumpAt.unique_bump hb'; subst hbeq
        have hrepW : RepValBig (tables P) Pw ctx b'' lim mem' ((cert.funCert fr.fn).varRep x) (.lit (.nat n)) w' := by
          rw [hrx]; show SafeNatVal ctx b'' lim mem' n w'; simpa [hwTo] using hsnvW
        have hρMono := hρ.mono hheap.bumpAt hb' hextP hbleP (List.prefix_refl Pw)
        have hρ' := hρMono.insert_frame hx hrxW hrepW (fun z hz hzx => by
          rw [hfrP z (Nat.lt_of_lt_of_le hz hsup) hzx]
          exact Lir.env_insert_ne _ _ (by omega))
        left
        refine ⟨0 + cP, _, h1.trans hstarP, rfl, Pw, b'', hheap', _, lrest', rfl,
          ⟨rfl, fd, blk, Or.inl ⟨⟨F', starts', off', C', st3, stF, hfd, hblk, hF', hL, hoff, hH,
            hrestC, hC, hl3, ho3, Nat.le_trans hsup hgP.fresh, hpre, rfl, rfl, rfl⟩, hρ', hfzDone⟩⟩,
          htail.mono hheap.bumpAt hb' hextP hbleP (List.prefix_refl Pw)⟩
      · exact Or.inr (hfailP.prepend h1)

/-- **The outermost return is Lir's.** -/
theorem final_return_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {lp : Lir.Program}
    {rootRet : Fir.Rep} {ctx lim : Word} {v : Own.RVal} {H : Own.Heap} {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.ret v [] H) s₂) :
    ∃ w, Lir.step lp s₂ = .done [w] s₂.mem ∧
      ResRepBig (tables P) cert rootRet ctx lim (v, H) ([w], s₂.mem) := by
  obtain ⟨hctx, Pw, b, hheap, lfr, lrest, curRet, w, hst, hv, ⟨hd, F, lb, la, hF, hlb, hpos, hterm, hla⟩, hstk⟩ := hrel
  cases hstk with
  | nil hret =>
    have hstep := Lir.step_ret_done (p := lp) (mem := s₂.mem) (ctx := s₂.ctx) (fr := lfr) (vals := [w])
      hF hlb hpos hterm (by simp [Lir.evalArgs_cons, Lir.evalArgs_nil, hla])
    have hsEq : s₂ = { mem := s₂.mem, ctx := s₂.ctx, stack := [lfr] } := by
      cases s₂; simp_all
    exact ⟨w, hsEq ▸ hstep, Pw, b, w, rfl, hret.repVal hv, hheap⟩

end IxCC.Rt.BigNat

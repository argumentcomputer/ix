import IxCCGrounding.BigNatRoot
import IxCCCorrect.TrapTiers

/-!
# The Tier1 interface of a grounding (`IxCCCorrect.GroundArray`)

`GroundOkS`: **what the Tier1 composition reads of a grounding** (root, key, parameters, the
`same` property at every arity-length input, the result part), with `GroundOkR.toS`, and the Tier1
lemmas over it: `tier1Clauses_of_outcomeS` (from `PlainExeOutcome`), `tier1Clauses_of_outcomeST`
(from `PlainExeOutcomeT`, sources that may trap), `tier12_shippedTS`, `Rc.tier12_shippedTS`
(`Tier1OnFile ∧ Tier2` on a shipped file from `GroundOkS`, canonical results and `NeverStuck`).
Their proofs are `VerifySound`'s and `TrapTiers`' over the interface. The array grounding
(`GroundOkRAL`, `IxCCCorrect.GroundArrayL`) reaches them through `GroundOkS`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Result)
open IxCC.Grounding
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert
open IxCC.Exe.Plain (PlainExeOutcomeT TrapReported SourceTraps SourceStuck)

universe u

/-! ## What the Tier1 composition reads of a grounding -/

/-- **The grounding interface of the Tier1 composition**: the root at the claim's target, its key,
the parameters, the result part, and the root theorem at a canonical result at every input of the
root's arity (at universe `v`). -/
def GroundOkS.{v} (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (target : Ixon.Address) (abi : Abi) : Prop :=
  ∃ (κ : CId → KKey) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    abi.params = List.replicate (arityOf src root) ArgTy.nat ∧
    (∀ ns : List Nat, arityOf src root = ns.length →
      ∀ (V : Type v) [Ix.Kernel.SetTheory V] (M : Model V r.kenv) {k : Nat} {val : Value},
        IxCC.Src.run src k root (ns.map Value.lit) = .ok val → CanonAt src res val →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
          Denotes M.cval r.kenv φ ρ
            (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
          Denotes M.cval r.kenv φ ρ (canonTerm κ val) X) ∧
    ResultOk src I view r.keyAt κ res abi.result

theorem GroundOkR.toS {r : EnvReading} {src : Program} {I : Lam.Erase.Input} {view : View}
    {target : Ixon.Address} {abi : Abi} (h : GroundOkR r src I view target abi) :
    GroundOkS.{u} r src I view target abi := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, hres, hkey, hparams, hG, hRes⟩ := h
  refine ⟨κ, root, res, hroot, hres, hkey, hparams, ?_, hRes⟩
  intro ns harity V _ M k val hrun hcan φ ρ
  rw [harity] at hG
  exact hG.same M hrun hcan φ ρ

theorem GroundOkS.result_not_word {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {target : Ixon.Address} {abi : Abi} (h : GroundOkS.{u} r src I view target abi)
    (bits : Nat) (a : Ixon.Address) : abi.result ≠ ResTy.word bits a := by
  obtain ⟨κ, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem GroundOkS.result_not_data {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {target : Ixon.Address} {abi : Abi} (h : GroundOkS.{u} r src I view target abi)
    (ty : DataTy) : abi.result ≠ ResTy.data ty := by
  obtain ⟨κ, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw; cases hw

/-- `agrees_of_srcPlainEvalR` over the interface. -/
theorem agrees_of_srcPlainEvalS {claim : Claim} {r : EnvReading} {src : Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkS.{u} r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target
      claim.abi)
    (hnat : ViewNat (view 0)) {ns : List Nat} (hlen : ns.length = claim.abi.arity)
    (hcanon : ReturnsCanon src ns) {o : Obs}
    (h : IxCC.Exe.Plain.srcPlainEval src checked view ns (some o)) :
    ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim r ns answer := by
  obtain ⟨κ, root, res, hroot, hres, hkey, hparams, hS, hRes⟩ := hok
  obtain ⟨k, val, hrun, hview⟩ := h
  obtain ⟨v, hsrc, rfl⟩ := srcRun_ok hroot hrun
  have hview' : view 0 (obsOf (Lam.Erase.Input.ofProgram src checked) v) = some (some o) := hview
  obtain ⟨res', hres', hcan⟩ := hcanon _ root k v hroot hsrc
  rw [hres] at hres'
  cases hres'
  have harity : arityOf src root = ns.length := by
    rw [hlen]
    simp [Abi.arity, hparams]
  have hargT : argTerms claim.abi.params ns = ns.map fun n => (litE n : KExpr) := by
    rw [hparams, harity, argTerms_replicate]
  have hcan0 := hcan
  cases res with
  | nat =>
    obtain ⟨n, rfl⟩ := hcan
    have ho : o = .nat n := hnat n o (by rw [obsOf_lit] at hview'; exact hview')
    have hr : claim.abi.result = ResTy.nat := hRes
    refine ⟨.nat n, by rw [ho]; rfl, ?_⟩
    unfold Agrees
    refine ⟨κ root, litE n, hkey, by simp only [answerTerm, hr], ?_⟩
    rw [hargT]
    intro V _ M φ ρ
    exact hS ns harity V M hsrc hcan0 φ ρ
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, ty, rfl, hdc⟩ := hcan
    obtain ⟨addrs, hr, -, hall⟩ := hRes
    obtain ⟨hl, t, hvt, haddr, hk⟩ := hall c s lv i ty hdc
    have ho : o = .ctor t [] := by
      rw [obsOf_con hl, hvt] at hview'
      cases hview'
      rfl
    refine ⟨.node t [], by rw [ho]; rfl, ?_⟩
    unfold Agrees
    refine ⟨κ root, .const (κ c) [], hkey,
      by simp only [answerTerm, hr, haddr, Option.bind_some, hk, Option.map_some], ?_⟩
    rw [hargT]
    intro V _ M φ ρ
    exact hS ns harity V M hsrc hcan0 φ ρ

theorem answer_lt_of_agreesS {claim : Claim} {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} r src I view claim.target claim.abi) {xs : List Nat} {t : Nat}
    {fs : List Answer} (hag : Agrees.{u} claim r xs (.node t fs)) {cs : List Ixon.Address}
    (hr : claim.abi.result = ResTy.enum cs) : t < 2 ^ 63 := by
  obtain ⟨κ, root, res, -, -, -, -, -, hRes⟩ := hok
  cases res with
  | nat =>
    have h1 : claim.abi.result = ResTy.nat := hRes
    rw [hr] at h1; cases h1
  | enum D =>
    obtain ⟨addrs, hr', hlt, -⟩ := hRes
    rw [hr] at hr'
    have hcs : addrs = cs := by cases hr'; rfl
    rw [hcs] at hlt
    obtain ⟨target, out, -, hterm, -⟩ := hag
    cases fs with
    | cons f fs => simp [answerTerm, hr] at hterm
    | nil =>
      simp only [answerTerm, hr] at hterm
      cases hget : cs[t]? with
      | none => rw [hget] at hterm; cases hterm
      | some a =>
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hget
        omega

theorem render_eq_of_obsS {claim : Claim} {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} r src I view claim.target claim.abi) {xs : List Nat} {answer : Answer}
    (hag : Agrees.{u} claim r xs answer) {result : ResultKind} {v : Nat}
    (hmatch : PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v))
    (hobs : IxCC.Exe.Plain.resultObs result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v ∧ (renderPlain result v).length < 2 ^ 63 := by
  have hag0 := hag
  obtain ⟨target, out, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        have hv : v < 2 ^ 63 := (show _ ∧ v < 2 ^ 63 from hmatch).2
        have hl := (natDecimal_length_le v hv).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr], by simp [renderPlain]; omega⟩
      | enum k => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      have hlt := answer_lt_of_agreesS hok hag0 hr
      cases result with
      | nat => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
      | enum k =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        have hl := (natDecimal_length_le v hlt).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr, renderPlain], by simp [renderPlain]; omega⟩

/-- `tier1Clauses_of_outcomeR` over the interface. -/
theorem tier1Clauses_of_outcomeS {claim : Claim} {r : EnvReading} {src : Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkS.{u} r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target
      claim.abi)
    (hnat : ViewNat (view 0)) {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Plain.PlainExeOutcome (IxCC.Exe.Plain.srcPlainEval src checked view)
      (fun _ => False) arity result D args σ) :
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{u} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{u} claim r xs answer) := by
  constructor
  · rcases stdout_of_outcome h with h0 | ⟨ns, v, ρ, hlen, hparse, hmatch, hsrc, rfl, hprint⟩
    · exact Or.inl h0
    · have hns : ns.length = arity := (parseArgsList_ok_length hparse).trans hlen
      obtain ⟨answer, hobs, hag⟩ :=
        agrees_of_srcPlainEvalS hok hnat (hns.trans harity.symm) (hcanon ns hns) hsrc
      refine Or.inr ⟨ns, answer, abi_parse_of_parseArgsList (hlen.trans harity.symm) hparse, ?_, hag⟩
      have hout : stdout (started D ++ ρ) = stdout ρ := (written_append 1 (started D) ρ).trans rfl
      rw [hout]
      obtain ⟨hre, hl⟩ := render_eq_of_obsS hok hag hmatch hobs
      rw [hre]
      exact stdout_printsResult hprint hl
  · intro hexit
    obtain ⟨ns, v, full, hlen, hparse, hmatch, hsrc, rfl, hw⟩ := exit_of_outcome h hexit
    have hns : ns.length = arity := (parseArgsList_ok_length hparse).trans hlen
    obtain ⟨answer, hobs, hag⟩ :=
      agrees_of_srcPlainEvalS hok hnat (hns.trans harity.symm) (hcanon ns hns) hsrc
    refine ⟨ns, answer, abi_parse_of_parseArgsList (hlen.trans harity.symm) hparse, ?_, hag⟩
    have hout : stdout (started D ++ full) = stdout full := (written_append 1 (started D) full).trans rfl
    rw [hout]
    obtain ⟨hre, hl⟩ := render_eq_of_obsS hok hag hmatch hobs
    rw [hre]
    exact writeSeq_written_full hw hl

/-- `tier1Clauses_of_outcomeRT` over the interface (sources that may trap). -/
theorem tier1Clauses_of_outcomeST {claim : Claim} {r : EnvReading} {src : Src.Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkS.{u} r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target
      claim.abi)
    (hnat : ViewNat (view 0)) {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {traps : List Nat → Prop} {result : ResultKind} {D : Nat} {args : List (List Nat)}
    {σ : List Sys}
    (h : PlainExeOutcomeT (IxCC.Exe.Plain.srcPlainEval src checked view) traps (fun _ => False)
      arity result D args σ) :
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{u} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{u} claim r xs answer) := by
  rcases h with h | ⟨ρ, ns, rfl, -, -, -, hrep⟩
  · exact tier1Clauses_of_outcomeS hok hnat harity hcanon h
  · exact ⟨.inl (stdout_started_report hrep), fun hexit => absurd hexit (exitStatus_started_report hrep)⟩

/-- **`Tier1OnFile ∧ Tier2` for a shipped plain-RC executable whose source may trap, over the
grounding interface** (`Rc.tier12_shippedT` with `GroundOkS`). -/
theorem Rc.tier12_shippedTS {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkS.{u} r rc.front.src (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (rc.front.view 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon rc.front.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck rc.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck rc.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  refine ⟨?_, Rc.tier2_plain_shippedT h hto hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
    (IxCC.Exe.Plain.Rc.plain_exe_trailer_soundT h hto hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeST (view := rc.front.view) hok (viewNat_treeViewOf _ _ 0) harity
    hcanon hout

/-- **`Tier1OnFile ∧ Tier2` for a shipped immortal or zero-RC executable whose source may trap,
over the grounding interface.** -/
theorem tier12_shippedTS {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkS.{u} r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck a.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  refine ⟨?_, tier2_plain_shippedT h hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
    (IxCC.Exe.Plain.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeST (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
    hcanon hout

end IxCC.Correct

/-! ## Axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.GroundOkR.toS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOkR.toS

/-- info: 'IxCC.Correct.agrees_of_srcPlainEvalS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_of_srcPlainEvalS

/-- info: 'IxCC.Correct.tier1Clauses_of_outcomeST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Clauses_of_outcomeST

/-- info: 'IxCC.Correct.Rc.tier12_shippedTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.tier12_shippedTS

/-- info: 'IxCC.Correct.tier12_shippedTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier12_shippedTS


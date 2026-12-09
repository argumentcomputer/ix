import IxCC.Recheck.DefAsserts
import IxCC.Own.Plain.Proof.NoRcEval
import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Recheck.Rc.Proof.UnifiedSound

/-! # Operational Soundness Bridge for `DefAsserts` O1 Written Contracts & O2 Semantic `@[no_rc]`

Connects `Recheck.DefAsserts.checkSemanticNoRcGate`, `Recheck.DefAsserts.check`, and
`Recheck.RcReplay.runUnifiedHonoured` directly to:
* `Own.Plain.checkSemanticNoRc_eval_export_refines_reclaims` (dynamic zero-RC execution,
  semantic refinement, and 100% heap reclamation on every exported `@[no_rc]` entry), and
* `Own.Plain.writtenHonoured_spec` (Theorem T2: every written `@borrowed`/`@unique`
  parameter and `@unique` result mode is honoured by the verified signatures). -/

set_option autoImplicit false

namespace IxCC.Recheck.DefAsserts

open IxCC.Sem (Forall2)
open IxCC.Own (Heap RVal)
open IxCC.Own.Rc (Balance HeapOk dropAll)
open IxCC.Own.Plain

/-- **Zero-RC evaluation, refinement and reclamation for `DefAsserts.checkSemanticNoRcGate`**,
in the Own.Plain evaluator: whenever `checkSemanticNoRcGate` accepts on `rcOwn`, every exported
`@[no_rc]` call (`f ∈ noRcFuns`, `f ∈ rcOwn.fir.exports`) whose Fir evaluation returns `w`
satisfies `NoRcEvalCall` (no RC operation along the Own.Plain evaluation; the predicate is `True`
on branches where that evaluation is stuck or fails), evaluates in `Own.Plain.evalCall` to a
value denoting `w`, and dropping that value frees every cell.

This is a statement about `Own.Plain.evalCall` on `rcOwn`, not about the emitted machine code:
it does not say that the x86 the backend produces for an `@[no_rc]` function contains no RC
operations. -/
theorem checkSemanticNoRcGate_eval_export_refines_reclaims {cfgSize : Nat} {rcOwn : RcOwnCtx}
    {noRcFuns : Src.NatSet} {P : Lir.Program} {fGate : Lir.FunId} {reach : List Lir.FunId}
    (hgate : checkSemanticNoRcGate cfgSize rcOwn noRcFuns P fGate reach = .ok ())
    (k : Nat) {f : Fir.FunId} (hf : f < rcOwn.fir.size) (hexp : f ∈ rcOwn.fir.exports)
    (hnr : noRcFuns.contains f = true) {H : Heap false} {vs : List RVal} {ws : List Fir.Val}
    (hd : Forall2 (Own.Proof.Den H) vs ws) (hb : Balance H (fun _ => 0) vs)
    (hh : HeapOk H) {w : Fir.Val} (hsrc : Fir.evalCall rcOwn.fir k f ws = .ok w) :
    let prog : Own.Plain.Program :=
      { source := rcOwn.fir, bodies := rcOwn.own.bodies,
        borrows := rcOwn.own.borrows, uniqs := rcOwn.own.uniqs }
    NoRcEvalCall prog noRcFuns k f vs H ∧
    ∃ v after released,
      evalCall prog k f vs H = .ok (v, after) ∧
      Own.Proof.Den after v w ∧
      dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  have hsem := (checkSemanticNoRcGate_sound hgate).2.2
  exact checkSemanticNoRc_eval_export_refines_reclaims hsem k hf hexp hnr hd hb hh hsrc

/-- **Theorem T2 bridge for `DefAsserts.check`**: whenever `DefAsserts.check` accepts a
plain-RC `CheckCtx` carrying `rcOwn`, every written `@borrowed` parameter, `@unique`
parameter (on non-exported functions), and `@unique` result mode in `rcOwn.fir` is honoured
by `(rcOwn.own.borrows, rcOwn.own.uniqs)`. -/
theorem check_writtenHonoured_spec {ctx : CheckCtx} {asserts : Src.NatMap _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {rcOwn : RcOwnCtx}
    (h : check ctx asserts witness? = .ok ()) (hown : ctx.rcOwn = some rcOwn)
    {f : Fir.FunId} (hf : f < rcOwn.fir.size) {fd : Fir.Fun} (hfd : rcOwn.fir.fun? f = some fd) :
    (f ∉ rcOwn.fir.exports →
      ∀ i, i < fd.params.length →
        ((fd.contracts.getD i .many).isBorrowed = true →
          (rcOwn.own.borrows.getD f []).getD i false = true) ∧
        ((fd.contracts.getD i .many).isUnique = true →
          (fd.contracts.getD i .many).isBorrowed = false →
          (rcOwn.own.uniqs.getD f ([], false)).1.getD i false = true)) ∧
    (fd.result.isUnique = true → (rcOwn.own.uniqs.getD f ([], false)).2 = true) :=
  writtenHonoured_spec (check_writtenHonoured h hown) hf hfd

/-- **Theorem T2 fail-closed bridge for zero-RC / immortal / BigNat `DefAsserts.check`**:
whenever `DefAsserts.check` accepts a zero-RC/immortal context (`ctx.rcOwn = none`,
`ctx.writtenFir = some fir`), NO internal function carries a written `@borrowed` or
`@unique` parameter contract and NO function carries a written `@unique` result mode. -/
theorem check_writtenHonoured_zeroRc_spec {ctx : CheckCtx}
    {asserts : Src.NatMap _root_.Ixon.DefAsserts} {witness? : Option StackWitness}
    {fir : Fir.Program} (h : check ctx asserts witness? = .ok ())
    (hown : ctx.rcOwn = none) (hwf : ctx.writtenFir = some fir)
    {f : Fir.FunId} (hf : f < fir.size) {fd : Fir.Fun} (hfd : fir.fun? f = some fd) :
    (f ∉ fir.exports →
      ∀ i, i < fd.params.length →
        (fd.contracts.getD i .many).isBorrowed = false ∧
        (fd.contracts.getD i .many).isUnique = false) ∧
    fd.result.isUnique = false := by
  have hsp := writtenHonoured_spec (check_writtenHonoured_zeroRc h hown hwf) hf hfd
  refine ⟨fun hne i hi => ?_, ?_⟩
  · have ⟨hb, hu⟩ := hsp.1 hne i hi
    have hnb : (fd.contracts.getD i .many).isBorrowed = false := by
      cases hcb : (fd.contracts.getD i .many).isBorrowed with
      | false => rfl
      | true =>
        have h1 := hb hcb
        simp [Src.NatMap.getD, Src.NatMap.get?] at h1
    have hnu : (fd.contracts.getD i .many).isUnique = false := by
      cases hcu : (fd.contracts.getD i .many).isUnique with
      | false => rfl
      | true =>
        have h2 := hu hcu hnb
        simp [Src.NatMap.getD, Src.NatMap.get?] at h2
    exact ⟨hnb, hnu⟩
  · cases hr : fd.result.isUnique with
    | false => rfl
    | true =>
      have h3 := hsp.2 hr
      simp [Src.NatMap.getD, Src.NatMap.get?] at h3

/-- **End-to-end soundness + T2 written-contract guarantee for `RcReplay.runUnifiedHonoured`**. -/
theorem runUnifiedHonoured_writtenHonoured_spec {cfg : Config} {P : Src.Program}
    {c : RcReplay.Cert} {ll : Rt.Rc.Array.ListLayout} {art : RcReplay.Artifact}
    (h : RcReplay.runUnifiedHonoured cfg P c ll = .ok art) :
    RcReplay.runUnified cfg P c ll = .ok art ∧
    let F := Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir
    ∀ (f : Fir.FunId) (_hf : f < F.size) (fd : Fir.Fun) (_hfd : F.fun? f = some fd),
      (f ∉ F.exports →
        ∀ i, i < fd.params.length →
          ((fd.contracts.getD i .many).isBorrowed = true →
            (art.front.own.borrows.getD f []).getD i false = true) ∧
          ((fd.contracts.getD i .many).isUnique = true →
            (fd.contracts.getD i .many).isBorrowed = false →
            (art.front.own.uniqs.getD f ([], false)).1.getD i false = true)) ∧
      (fd.result.isUnique = true → (art.front.own.uniqs.getD f ([], false)).2 = true) := by
  obtain ⟨hrun, hwr⟩ := RcReplay.runUnifiedHonoured_ok h
  exact ⟨hrun, fun _ hf _ hfd => writtenHonoured_spec hwr hf hfd⟩

end IxCC.Recheck.DefAsserts

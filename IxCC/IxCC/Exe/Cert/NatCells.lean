import IxCC.Own.Plain.Proof.Certificate
import IxCC.Recheck.Rc.Proof.Replay
import IxCC.Recheck.Rc.Proof.Parts
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Recheck.OptReplay
import IxCC.Exe.Cert.Proof

/-! # The big-`Nat` mode fails closed at every text verifier entry (lane N, R-2b)

The big-`Nat` mode (`natCells`) is recorded in one place a verifier reads: the envelope tag of the
ownership part of a plain-RC certificate (`Own.Plain.Certificate.formatNatCells`, written only when the
mode is on). Until the machine-level theorem at `true` exists, no verifier may accept a program in the
mode. This file proves that every replay of a text certificate refuses the tag:

* `decodeFull_natCells`: the decoder knows only the default tags v1-v3;
* `admit_natCells`, `admitContract_natCells`: admission refuses it (the only reader of the tag);
* `RcReplay.runFront_natCells`, `run_natCells`, `runFrontUnified_natCells`, `runUnified_natCells`,
  `runArrFirFront_natCells`, `runArrFir_natCells`, `OptReplay.runOptRc_natCells`: the plain-RC replays
  (`check-cert`, `compile --cert`) and the `--opt` one refuse a certificate whose ownership part
  carries it;
* `Exe.Cert.verifyCertSinglePass_natCells`: `verify-exe`'s certificate check (`verifyExeBytes` runs it
  on the certificate text in the file's trailer) accepts no plain-RC certificate, plain or `--opt`,
  whose ownership part carries it.

The algebraic certificates (`RcReplay.RcRawCert`: `runRawFull`, `OptReplay.runOptRcRaw`, the grounded
`verifySoundShipped`) have no field for the mode, so they express the default mode only. The runtime
test is `IxCCTests.Recheck.Rc.NatCellsIO`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.Certificate
open Lean (Json)
open IxCC.Recheck.CertJson (getArr)

/-- **The decoder refuses the big-`Nat` mode's envelope**: `decodeFull` knows only the default tags. -/
theorem decodeFull_natCells {F : Fir.Program} {j : Json} (h : isNatCells j = true) :
    ∃ e, decodeFull F j = .error e := by
  unfold isNatCells at h
  unfold decodeFull
  cases hg : getArr j with
  | error e => exact ⟨e, by simp [bind, Except.bind]⟩
  | ok xs =>
    rw [hg] at h
    simp only [bind, Except.bind]
    cases xs with
    | nil => simp at h
    | cons a rest =>
      cases a with
      | str v =>
        have hv : v = formatNatCells := by simpa using h
        subst hv
        rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩ <;>
          simp [formatNatCells, format, formatV2, formatV3, throw, throwThe, MonadExceptOf.throw]
      | _ => simp at h

/-- **Admission refuses the big-`Nat` mode** (until the machine-level theorem at `true` exists). -/
theorem admit_natCells {F : Fir.Program} {j : Json} {budget params : Nat} (h : isNatCells j = true) :
    ∃ e, admit F j budget params = .error e := by
  cases ha : admit F j budget params with
  | error e => exact ⟨e, rfl⟩
  | ok P =>
    obtain ⟨_, _, _, _, hd, _⟩ := admit_ok ha
    obtain ⟨e, he⟩ := decodeFull_natCells (F := F) h
    rw [hd] at he
    cases he

/-- **Contract-aware admission refuses the big-`Nat` mode** too. -/
theorem admitContract_natCells {F : Fir.Program} {j : Json} {budget params : Nat}
    (h : isNatCells j = true) : ∃ e, admitContract F j budget params = .error e := by
  cases ha : admitContract F j budget params with
  | error e => exact ⟨e, rfl⟩
  | ok P =>
    obtain ⟨_, _, _, _, hd, _⟩ := admitContract_ok ha
    obtain ⟨e, he⟩ := decodeFull_natCells (F := F) h
    rw [hd] at he
    cases he

end IxCC.Own.Plain.Certificate

namespace IxCC.Recheck.RcReplay
open IxCC.Own.Plain.Certificate (isNatCells admit_natCells)

/-- The plain-RC front half refuses a certificate in the big-`Nat` mode. -/
theorem runFront_natCells {cfg : Config} {P : Src.Program} {c : Cert}
    (h : isNatCells c.own = true) : ∃ e, runFront cfg P c = .error e := by
  cases hr : runFront cfg P c with
  | error e => exact ⟨e, rfl⟩
  | ok f =>
    obtain ⟨_, _, _, _, ha, _⟩ := runFront_spec hr
    obtain ⟨e, he⟩ := admit_natCells (F := f.fir) (budget := Anf.maxCapturedWork)
      (params := Anf.maxParamTotal) h
    rw [ha] at he
    cases he

/-- The plain-RC replay (`check-cert`, `compile --cert`) refuses a certificate in the big-`Nat` mode. -/
theorem run_natCells {cfg : Config} {P : Src.Program} {c : Cert}
    (h : isNatCells c.own = true) : ∃ e, run cfg P c = .error e := by
  cases hr : run cfg P c with
  | error e => exact ⟨e, rfl⟩
  | ok a =>
    obtain ⟨e, he⟩ := runFront_natCells (cfg := cfg) (P := P) h
    rw [(run_parts hr).1] at he
    cases he

/-- The unified plain-RC front half refuses a certificate in the big-`Nat` mode. -/
theorem runFrontUnified_natCells {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : Rt.Rc.Array.ListLayout} (h : isNatCells c.own = true) :
    ∃ e, runFrontUnified cfg P c ll = .error e := by
  cases hr : runFrontUnified cfg P c ll with
  | error e => exact ⟨e, rfl⟩
  | ok f =>
    obtain ⟨_, _, _, _, ha, _⟩ := runFrontUnified_spec hr
    obtain ⟨e, he⟩ := admit_natCells (F := f.fir) (budget := Anf.maxCapturedWork)
      (params := Anf.maxParamTotal) h
    rw [ha] at he
    cases he

/-- **The unified plain-RC replay refuses a certificate in the big-`Nat` mode** (`verify-exe`'s
`verifyCertSinglePass` runs it on a plain-RC certificate). -/
theorem runUnified_natCells {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : Rt.Rc.Array.ListLayout} (h : isNatCells c.own = true) :
    ∃ e, runUnified cfg P c ll = .error e := by
  cases hr : runUnified cfg P c ll with
  | error e => exact ⟨e, rfl⟩
  | ok a =>
    obtain ⟨e, he⟩ := runFrontUnified_natCells (cfg := cfg) (P := P) (ll := ll) h
    rw [(runUnified_parts hr).1] at he
    cases he

/-- The `Fir`-level replay refuses an ownership certificate in the big-`Nat` mode. -/
theorem runArrFirFront_natCells {cfg : Config} {fir : Fir.Program} {own : Lean.Json}
    {ll : Rt.Rc.Array.ListLayout} (h : isNatCells own = true) :
    ∃ e, runArrFirFront cfg fir own ll = .error e := by
  obtain ⟨e, he⟩ := admit_natCells (F := fir) (budget := Anf.maxCapturedWork)
    (params := Anf.maxParamTotal) h
  unfold runArrFirFront
  simp only [he, Except.mapError, bind, Except.bind]
  exact ⟨_, rfl⟩

theorem runArrFir_natCells {cfg : Config} {fir : Fir.Program} {c : ArrFirCert}
    {ll : Rt.Rc.Array.ListLayout} (h : isNatCells c.own = true) :
    ∃ e, runArrFir cfg fir c ll = .error e := by
  obtain ⟨e, he⟩ := runArrFirFront_natCells (cfg := cfg) (fir := fir) (ll := ll) h
  unfold runArrFir
  simp only [he, bind, Except.bind]
  exact ⟨_, rfl⟩

end IxCC.Recheck.RcReplay

namespace IxCC.Recheck.OptReplay
open IxCC.Own.Plain.Certificate (isNatCells)

/-- **The plain-RC `--opt` replay refuses a certificate in the big-`Nat` mode.** -/
theorem runOptRc_natCells {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    (h : isNatCells cert.rc.own = true) : ∃ e, runOptRc cfg P cert = .error e := by
  cases hr : runOptRc cfg P cert with
  | error e => exact ⟨e, rfl⟩
  | ok a =>
    obtain ⟨e, he⟩ := RcReplay.runFrontUnified_natCells (cfg := cfg) (P := P)
      (ll := {}) h
    rw [(runOptRc_parts hr).1] at he
    cases he

end IxCC.Recheck.OptReplay

namespace IxCC.Exe.Cert
open IxCC.Recheck
open IxCC.Own.Plain.Certificate (isNatCells)

theorem replayArtifact_plainRc_error {cfg : Recheck.Config} {prog : Src.Program} {certText : String}
    {bnt : BigNatTrust} {c : RcReplay.Cert} {e0 : Err}
    (hopt : OptReplay.isRcOptCertText certText = false)
    (hparse : RcReplay.Cert.ofText certText = .ok c)
    (hrun : RcReplay.runUnified cfg prog c = .error e0) :
    ∃ e, replayArtifact cfg prog .plainRc certText bnt = .error e := by
  refine ⟨e0, ?_⟩
  simp only [replayArtifact, hopt, Bool.false_eq_true, ↓reduceIte, hparse, Except.mapError, bind,
    Except.bind, hrun]

theorem replayArtifact_plainRcOpt_error {cfg : Recheck.Config} {prog : Src.Program}
    {certText : String} {bnt : BigNatTrust} {c : OptReplay.RcOptReplayCert} {e0 : Err}
    (hopt : OptReplay.isRcOptCertText certText = true)
    (hparse : OptReplay.RcOptReplayCert.ofText certText = .ok c)
    (hrun : OptReplay.runOptRc cfg prog c = .error e0) :
    ∃ e, replayArtifact cfg prog .plainRc certText bnt = .error e := by
  refine ⟨e0, ?_⟩
  simp only [replayArtifact, hopt, ↓reduceIte, hparse, Except.mapError, bind, Except.bind, hrun]

/-- The reference multi-pass check fails wherever its replay fails. -/
theorem verifyCertMultiPass_of_replay_error {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bnt : BigNatTrust} {e0 : Err}
    (hrep : replayArtifact cfg inp.program claim.policy certText bnt = .error e0)
    (a : Recheck.Artifact) : verifyCertMultiPass cfg inp claim certText limits bnt ≠ .ok a := by
  intro h
  unfold verifyCertMultiPass at h
  cases h1 : (checkCertSeedClosure inp claim.target claim.policy certText limits).mapError
      (fun e => Exe.err "exe.cert.kf4" e) with
  | error e => rw [h1] at h; cases h
  | ok s =>
    rw [h1] at h
    simp only [bind, Except.bind] at h
    cases h2 : requireBool (checkCertCanonicalRelevance cfg inp claim.policy certText)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed") with
    | error e => rw [h2] at h; cases h
    | ok u =>
      rw [h2] at h
      cases h3 : requireBool (checkCertDefAsserts cfg inp claim.policy certText bnt)
          (Exe.err "exe.cert.asserts" "Definition.asserts check failed") with
      | error e => rw [h3] at h; cases h
      | ok u' =>
        rw [h3, hrep] at h
        cases h

/-- **`verify-exe` accepts no plain-RC program in the big-`Nat` mode** (until the machine-level
theorem at `true` exists): its certificate check (`verifyCertSinglePass`, which `verifyExeBytes`
runs on the certificate text in the file's trailer) refuses every plain-RC certificate, plain or
`--opt`, whose ownership part carries the mode's tag. -/
theorem verifyCertSinglePass_natCells {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bnt : BigNatTrust} (hpol : claim.policy = .plainRc)
    (hown : (∃ c, OptReplay.isRcOptCertText certText = false ∧
        RcReplay.Cert.ofText certText = .ok c ∧ isNatCells c.own = true) ∨
      (∃ c, OptReplay.isRcOptCertText certText = true ∧
        OptReplay.RcOptReplayCert.ofText certText = .ok c ∧ isNatCells c.rc.own = true))
    (a : Recheck.Artifact) : verifyCertSinglePass cfg inp claim certText limits bnt ≠ .ok a := by
  intro h
  have hm := verifyCertSinglePass_ok_iff.mp h
  rcases hown with ⟨c, hopt, hparse, hnc⟩ | ⟨c, hopt, hparse, hnc⟩
  · obtain ⟨e0, hrun⟩ := RcReplay.runUnified_natCells (cfg := cfg) (P := inp.program) (ll := {}) hnc
    obtain ⟨e, hrep⟩ := replayArtifact_plainRc_error (bnt := bnt) hopt hparse hrun
    rw [← hpol] at hrep
    exact verifyCertMultiPass_of_replay_error hrep a hm
  · obtain ⟨e0, hrun⟩ := OptReplay.runOptRc_natCells (cfg := cfg) (P := inp.program) hnc
    obtain ⟨e, hrep⟩ := replayArtifact_plainRcOpt_error (bnt := bnt) hopt hparse hrun
    rw [← hpol] at hrep
    exact verifyCertMultiPass_of_replay_error hrep a hm

end IxCC.Exe.Cert

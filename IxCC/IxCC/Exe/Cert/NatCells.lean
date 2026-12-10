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
* `Exe.Cert.replayRouteCert_natCells`: `verify-exe`'s replay of the typed certificate (`Check.core`
  runs it on the certificate in the file's trailer) accepts no plain-RC certificate, plain or `--opt`,
  whose ownership part carries it.

The algebraic certificates (`RcReplay.RcRawCert`: `runRawFull`, `OptReplay.runOptRcRaw`, the grounded
`verifySoundShipped`) have no field for the mode, so they express the default mode only. The runtime
test is `IxCCTests.Recheck.Rc.NatCellsIO`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.Certificate

/-- **The check refuses the big-`Nat` mode's envelope**: `decodeFull` admits only the default formats. -/
theorem decodeFull_natCells {F : Fir.Program} {p : Proposal} (h : isNatCells p = true) :
    ∃ e, decodeFull F p = .error e := by
  have hf : p.format = .natCells := by simpa [isNatCells] using h
  exact ⟨_, by simp only [decodeFull, hf]; rfl⟩

/-- **Admission refuses the big-`Nat` mode** (until the machine-level theorem at `true` exists). -/
theorem admit_natCells {F : Fir.Program} {p : Proposal} {budget params : Nat} (h : isNatCells p = true) :
    ∃ e, admit F p budget params = .error e := by
  cases ha : admit F p budget params with
  | error e => exact ⟨e, rfl⟩
  | ok P =>
    obtain ⟨_, _, _, _, hd, _⟩ := admit_ok ha
    obtain ⟨e, he⟩ := decodeFull_natCells (F := F) h
    rw [hd] at he
    cases he

/-- **Contract-aware admission refuses the big-`Nat` mode** too. -/
theorem admitContract_natCells {F : Fir.Program} {p : Proposal} {budget params : Nat}
    (h : isNatCells p = true) : ∃ e, admitContract F p budget params = .error e := by
  cases ha : admitContract F p budget params with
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
`replayRouteCert` runs it on a plain-RC certificate). -/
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
theorem runArrFirFront_natCells {cfg : Config} {fir : Fir.Program} {own : Own.Plain.Certificate.Proposal}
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

/-- **`verify-exe` accepts no plain-RC program in the big-`Nat` mode** (until the machine-level
theorem at `true` exists): its replay of the typed certificate (`replayRouteCert`, which
`Check.core` runs on the certificate the trailer carries) refuses every plain-RC certificate, plain
or `--opt`, whose ownership part carries the mode's tag. -/
theorem replayRouteCert_natCells {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {rc : Recheck.RouteCert} {limits : Ix.Kernel.Admission.Limits}
    (hown : (∃ c, rc = .rc c ∧ isNatCells c.own = true) ∨
      (∃ c, rc = .rcOpt c ∧ isNatCells c.rc.own = true))
    (rep : VerifiedReplay) : replayRouteCert cfg inp claim rc limits ≠ .ok rep := by
  intro h
  obtain ⟨-, -, hvalid, -⟩ := replayRouteCert_sound h
  obtain ⟨-, -, hRc, hRcO⟩ := routeReplayValid_parts hvalid
  rcases hown with ⟨c, rfl, hnc⟩ | ⟨c, rfl, hnc⟩
  · obtain ⟨rcArt, hrun, -⟩ := hRc c rfl
    obtain ⟨e0, he⟩ := RcReplay.runUnified_natCells (cfg := cfg) (P := inp.program) (ll := {}) hnc
    rw [hrun] at he
    cases he
  · obtain ⟨optArt, hrun, -⟩ := hRcO c rfl
    obtain ⟨e0, he⟩ := OptReplay.runOptRc_natCells (cfg := cfg) (P := inp.program) hnc
    rw [hrun] at he
    cases he

end IxCC.Exe.Cert

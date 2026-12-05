import IxCC.Exe.Plain.OptTrap
import IxCCCorrect.GroundArray

/-!
# `Tier1` and `Tier2` for shipped `--opt` executables (`IxCCCorrect.OptTiers`)

The grounded verifier (`verifySoundShipped`) composes the grounding's facts on the source, the
shape check's progress facts and the replay's outcome theorems into `Tier1OnFile ∧ Tier2` on the
shipped file. The outcome theorems it used covered the zero-RC / immortal replay (`Recheck.run`)
and the plain-RC replay (`Recheck.RcReplay.runUnified`), not the executables built with `--opt`.
This module gives the same compositions for the `--opt` replays, `Recheck.OptReplay.runOpt`
(immortal and zero-RC) and `Recheck.OptReplay.runOptRc` (plain RC), whose optimised program is
checked against the certified `Lir.Opt.run` pipeline by the proved validator (`checkOptCert`,
including certificates without an explicit plan, as `Lir.Opt.TagUnswitch` leaves them):

* `Opt.abi_arity`, `RcOpt.abi_arity`: the claim's arity is the executable's.
* `Opt.tier2_plain_shipped`, `RcOpt.tier2_plain_shipped`, `Opt.tier12_shipped`,
  `RcOpt.tier12_shipped`: from `NeverWrong` (the existing route's shape check).
* `Opt.tier2_plain_shippedT`, `RcOpt.tier2_plain_shippedT`, `Opt.tier12_shippedTS`,
  `RcOpt.tier12_shippedTS`: from `NeverStuck` (the array route's shape check, a trap allowed and
  reported), over the grounding interface `GroundOkS`.

New theorems only; every existing statement is unchanged (IxMP lane R, E6). -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open IxCC.Src (CId Program)
open IxCC.Sem (Obs)
open IxCC.Grounding
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert
open IxCC.Exe.Plain (PlainExeOutcomeT TrapReported SourceTraps SourceStuck)

universe u

/-! ## The executable's arity -/

/-- The arity the claim's ABI states is the executable's (immortal and zero-RC `--opt`). -/
theorem Opt.abi_arity {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {abi : Abi} {target : Ixon.Address} {root : CId}
    (hroot : a.front.src.roots.head? = some (target, root))
    (hparams : abi.params = List.replicate (arityOf a.front.src root) ArgTy.nat) :
    abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat0, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  have hnat : CompileClaim.rootParamsAllNat a.front.src rt = true := hnat0
  have hhead : a.roots.head? = some rt := hahead
  rw [Recheck.OptReplay.runOpt_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

/-- The arity the claim's ABI states is the executable's (plain-RC `--opt`). -/
theorem RcOpt.abi_arity {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {abi : Abi} {target : Ixon.Address} {root : CId}
    (hroot : a.front.src.roots.head? = some (target, root))
    (hparams : abi.params = List.replicate (arityOf a.front.src root) ArgTy.nat) :
    abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat0, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  have hnat : CompileClaim.rootParamsAllNat a.front.src rt = true := hnat0
  have hhead : a.roots.head? = some rt := hahead
  rw [Recheck.OptReplay.runOptRc_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

/-! ## From `NeverWrong` (the existing route) -/

/-- **`Tier2` for a shipped immortal or zero-RC `--opt` executable** when the source is
`NeverWrong` on every input of the executable's arity. -/
theorem Opt.tier2_plain_shipped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw)
      (IxCC.Exe.Plain.Opt.plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcome hout
  · intro σ s hr
    have hr' : Run (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ s := by
      unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ := IxCC.Exe.Plain.PlainExeOutcome.goesWrong_of_other
        (IxCC.Exe.Plain.Opt.plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq
          (Run.other_of_unspecified hr' hu 0))
      exact not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.Opt.plain_exe_kept h hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw).elim

/-- **`Tier2` for a shipped plain-RC `--opt` executable** when the source is `NeverWrong` on every
input of the executable's arity. -/
theorem RcOpt.tier2_plain_shipped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := plainExeOutcome_mono
      (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw)
      (IxCC.Exe.Plain.RcOpt.plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcome hout
  · intro σ s hr
    have hr' : Run (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ s := by
      unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ := IxCC.Exe.Plain.PlainExeOutcome.goesWrong_of_other
        (IxCC.Exe.Plain.RcOpt.plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq
          (Run.other_of_unspecified hr' hu 0))
      exact rc_not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.RcOpt.plain_exe_kept h hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (rc_not_goesWrong_iff.mpr
          (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw).elim

/-- **`Tier1OnFile ∧ Tier2` for a shipped immortal or zero-RC `--opt` executable**, from the
grounding's facts (`GroundOkR`), canonical results, the claim's arity and `NeverWrong`. -/
theorem Opt.tier12_shipped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkR r a.front.src (Lam.Erase.Input.ofProgram a.front.src a.front.checked)
      (a.front.view 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  refine ⟨?_, Opt.tier2_plain_shipped h hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw)
    (IxCC.Exe.Plain.Opt.plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
    hcanon hout

/-- **`Tier1OnFile ∧ Tier2` for a shipped plain-RC `--opt` executable**, from the grounding's
facts (`GroundOkR`), canonical results, the claim's arity and `NeverWrong`. -/
theorem RcOpt.tier12_shipped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkR r a.front.src (Lam.Erase.Input.ofProgram a.front.src a.front.checked)
      (a.front.view 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  refine ⟨?_, RcOpt.tier2_plain_shipped h hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := plainExeOutcome_mono (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw)
    (IxCC.Exe.Plain.RcOpt.plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_treeViewOf _ _ 0) harity
    hcanon hout

/-! ## From `NeverStuck` (the array route: a trap allowed and reported) -/

/-- **`Tier2` for a shipped immortal or zero-RC `--opt` executable whose source may trap**: from
`NeverStuck` on every input of the executable's arity. -/
theorem Opt.tier2_plain_shippedT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck a.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
      (IxCC.Exe.Plain.Opt.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcomeT hout
  · intro σ s hr
    have hr' : Run (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ s := by
      unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ := IxCC.Exe.Plain.PlainExeOutcomeT.goesWrong_of_other
        (IxCC.Exe.Plain.Opt.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq
          (Run.other_of_unspecified hr' hu 0))
      exact hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.Opt.plain_exe_keptT h hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim

/-- **`Tier2` for a shipped plain-RC `--opt` executable whose source may trap.** -/
theorem RcOpt.tier2_plain_shippedT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck a.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
      (IxCC.Exe.Plain.RcOpt.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcomeT hout
  · intro σ s hr
    have hr' : Run (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ s := by
      unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ := IxCC.Exe.Plain.PlainExeOutcomeT.goesWrong_of_other
        (IxCC.Exe.Plain.RcOpt.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq
          (Run.other_of_unspecified hr' hu 0))
      exact hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.RcOpt.plain_exe_keptT h hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim

/-- **`Tier1OnFile ∧ Tier2` for a shipped immortal or zero-RC `--opt` executable whose source may
trap**, over the grounding interface (`GroundOkS`). -/
theorem Opt.tier12_shippedTS {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkS.{u} r a.front.src (Lam.Erase.Input.ofProgram a.front.src a.front.checked)
      (a.front.view 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck a.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  refine ⟨?_, Opt.tier2_plain_shippedT h hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
    (IxCC.Exe.Plain.Opt.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeST (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
    hcanon hout

/-- **`Tier1OnFile ∧ Tier2` for a shipped plain-RC `--opt` executable whose source may trap**,
over the grounding interface (`GroundOkS`). -/
theorem RcOpt.tier12_shippedTS {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkS.{u} r a.front.src (Lam.Erase.Input.ofProgram a.front.src a.front.checked)
      (a.front.view 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck a.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  refine ⟨?_, RcOpt.tier2_plain_shippedT h hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
    (IxCC.Exe.Plain.RcOpt.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeST (view := a.front.view) hok (viewNat_treeViewOf _ _ 0) harity
    hcanon hout

end IxCC.Correct

/-! ## Axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`), for this module and for
`IxCC.Exe.Plain.OptTrap` and `IxCC.Recheck.Rc.RawOptReplay` -/

/-- info: 'IxCC.Recheck.OptReplay.runOptRc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptRc_eq

/-- info: 'IxCC.Recheck.OptReplay.runOptRcRaw_to_runOptRc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptRcRaw_to_runOptRc

/-- info: 'IxCC.replayOne_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.replayOne_opt

/-- info: 'IxCC.replayOne_rcOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.replayOne_rcOpt

/-- info: 'IxCC.Exe.Plain.Opt.plain_exe_trailer_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Opt.plain_exe_trailer_soundT

/-- info: 'IxCC.Exe.Plain.RcOpt.plain_exe_trailer_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.RcOpt.plain_exe_trailer_soundT

/-- info: 'IxCC.Exe.Plain.Opt.stuck_of_objStuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Opt.stuck_of_objStuck

/-- info: 'IxCC.Exe.Plain.RcOpt.stuck_of_objStuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.RcOpt.stuck_of_objStuck

/-- info: 'IxCC.Exe.Plain.Opt.plain_exe_keptT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Opt.plain_exe_keptT

/-- info: 'IxCC.Exe.Plain.RcOpt.plain_exe_keptT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.RcOpt.plain_exe_keptT

/-- info: 'IxCC.Correct.Opt.abi_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Opt.abi_arity

/-- info: 'IxCC.Correct.RcOpt.abi_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.RcOpt.abi_arity

/-- info: 'IxCC.Correct.Opt.tier2_plain_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Opt.tier2_plain_shipped

/-- info: 'IxCC.Correct.RcOpt.tier2_plain_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.RcOpt.tier2_plain_shipped

/-- info: 'IxCC.Correct.Opt.tier12_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Opt.tier12_shipped

/-- info: 'IxCC.Correct.RcOpt.tier12_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.RcOpt.tier12_shipped

/-- info: 'IxCC.Correct.Opt.tier2_plain_shippedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Opt.tier2_plain_shippedT

/-- info: 'IxCC.Correct.RcOpt.tier2_plain_shippedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.RcOpt.tier2_plain_shippedT

/-- info: 'IxCC.Correct.Opt.tier12_shippedTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Opt.tier12_shippedTS

/-- info: 'IxCC.Correct.RcOpt.tier12_shippedTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.RcOpt.tier12_shippedTS

import IxCC.Exe.Plain.Trap
import IxCCCorrect.VerifySound
import IxCCCorrect.Trailer

/-!
# `Tier1` and `Tier2` for executables whose source may trap (`IxCCCorrect.TrapTiers`)

The grounded verifier's composition (`verifySound_tier1Core`, `verifySoundShipped_tier12Core`)
asks the source to go wrong nowhere (`NeverWrong`: neither stuck nor a trap), and the shape check
gives that for its fragment, which has no trapping primitive. A program that indexes an array is
outside it for a reason no extension of the shape check removes: an access out of range is a trap
at every level (decision D2, `IxCC.Src.ArrOp`), and the bound that excludes it is an erased proof
(`a[i]'h`), which a check of the source's shapes cannot read. For such programs this module gives
`Tier1` and `Tier2` from **`NeverStuck`** (the source is never stuck; a trap is allowed), through
the trap-reporting outcome of `IxCC.Exe.Plain.Trap`.

What that guarantees, read on its own: on every input, **what the executable prints agrees with the
kernel's meaning of the target** (`Tier1`: standard output is a prefix of the rendering of an
answer that agrees, and all of it if the run exits 0), and **the run stays safe** (`Tier2`: its
system calls are in the envelope, no state is unspecified, no byte outside the zero-filled segments
changes). A run that does not complete reports a resource limit, **reports a trap where the source
traps** (`TrapReported`: the shell's `trap` message on standard error, nothing on standard output,
a non-zero exit), or has not finished; `Tier3`, which would exclude the trap, is not claimed.

* `tier1Clauses_of_outcomeRT`: `Tier1`'s two clauses on one trace from `PlainExeOutcomeT` with no
  escape (the trap report writes nothing to standard output and never exits 0).
* `sysAllowed_of_outcomeT`: the envelope on one trace.
* `tier2_plain_shippedT`, `Rc.tier2_plain_shippedT`: `Tier2` on a shipped file from `NeverStuck`.
* `tier12_shippedT`, `Rc.tier12_shippedT`: `Tier1OnFile ∧ Tier2` on a shipped file from the
  grounding's facts (`GroundOkR`), the canonical results and `NeverStuck`: the composition the
  grounded verifier uses for array programs once its checks accept them.

Nothing here changes an existing statement; everything is beside the `NeverWrong` route. -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open IxCC.Sem (Obs)
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert
open IxCC.Exe.Plain (PlainExeOutcomeT TrapReported SourceTraps SourceStuck)

universe u

/-! ## One trace -/

/-- `PlainExeOutcomeT` with a weaker escape. -/
theorem PlainExeOutcomeT.mono {srcEval : List Nat → Option Obs → Prop} {traps g g' : List Nat → Prop}
    {arity : Nat} {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (hg : ∀ ns, ns.length = arity → g ns → g' ns)
    (h : PlainExeOutcomeT srcEval traps g arity result D args σ) :
    PlainExeOutcomeT srcEval traps g' arity result D args σ :=
  h.elim (fun h => .inl (IxCC.Progress.plainExeOutcome_mono hg h)) .inr

/-- The confinement followed by a report never exits 0. -/
theorem exitStatus_started_report {arity D : Nat} {m : Message} {ρ : List Sys}
    (hrep : ReportsMsg arity m ρ) : exitStatus (started D ++ ρ) ≠ some 0 := by
  intro hexit
  by_cases hρn : ρ = []
  · subst hρn
    rw [List.append_nil] at hexit
    exact cons_prefix_exit (by simp [exitStatus])
      (fun τ' hτ' => cons_prefix_exit (by simp [exitStatus]) nil_prefix_exit hτ')
      (List.prefix_refl (started D)) hexit
  · have hρ : exitStatus ρ = some 0 := by
      rw [← exitStatus_append (a := started D) hρn]
      exact hexit
    exact reportsMsg_prefix_exit hrep (List.prefix_refl ρ) hρ

/-- The confinement followed by a report writes nothing to standard output. -/
theorem stdout_started_report {arity D : Nat} {m : Message} {ρ : List Sys}
    (hrep : ReportsMsg arity m ρ) : stdout (started D ++ ρ) = [] := by
  have hout : stdout (started D ++ ρ) = stdout ρ := (written_append 1 (started D) ρ).trans rfl
  rw [hout]
  exact stdout_reportsMsg hrep

/-- **`Tier1`'s clauses on one trace whose source may trap**: as `tier1Clauses_of_outcomeR`, from
`PlainExeOutcomeT` with no escape; the trap report writes nothing to standard output and does not
exit 0. -/
theorem tier1Clauses_of_outcomeRT {claim : Claim} {r : EnvReading} {src : Src.Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkR r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target claim.abi)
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
  · exact tier1Clauses_of_outcomeR hok hnat harity hcanon h
  · exact ⟨.inl (stdout_started_report hrep), fun hexit => absurd hexit (exitStatus_started_report hrep)⟩

theorem sysAllowed_writeSeqT {fd : Word} (hfd : fd = 1 ∨ fd = 2) {status : Nat} :
    ∀ {m : List UInt8} {ok : Bool} {ρ : List Sys}, WriteSeq fd status m ok ρ →
      ∀ e ∈ ρ, SysAllowed e
  | _, _, _, .done, e, hm => by
    simp only [List.mem_singleton] at hm; subst hm; trivial
  | _, _, _, .step _ _ _ hrest, e, hm => by
    rcases List.mem_cons.mp hm with rfl | h2
    · exact hfd
    · exact sysAllowed_writeSeqT hfd hrest e h2
  | _, _, _, .refused _ _, e, hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hfd
    · trivial

theorem sysAllowed_reportsMsgT {arity : Nat} {m : Message} {ρ : List Sys}
    (h : ReportsMsg arity m ρ) : ∀ e ∈ ρ, SysAllowed e := by
  obtain ⟨ok, full, hw, ⟨t, rfl⟩⟩ := h
  intro e hm
  exact sysAllowed_writeSeqT (.inr rfl) hw e (List.mem_append_left t hm)

theorem sysAllowed_startedT {D : Nat} : ∀ e ∈ started D, SysAllowed e := by
  intro e hm
  simp only [started, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **The envelope on one trace whose source may trap.** -/
theorem sysAllowed_of_outcomeT {srcEval : List Nat → Option Obs → Prop} {traps : List Nat → Prop}
    {arity : Nat} {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeT srcEval traps (fun _ => False) arity result D args σ) :
    ∀ e ∈ σ, SysAllowed e := by
  rcases h with h | ⟨ρ, ns, rfl, -, -, -, hrep⟩
  · exact sysAllowed_of_outcome h
  · intro e hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact sysAllowed_startedT e h1
    · exact sysAllowed_reportsMsgT hrep e h2

/-! ## `Tier2` on a shipped file, from `NeverStuck` -/

/-- **`Tier2` for a shipped plain-RC executable whose source may trap**: from `NeverStuck` (a trap
allowed) on every input of the executable's arity. -/
theorem Rc.tier2_plain_shippedT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck rc.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck rc.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
      (IxCC.Exe.Plain.Rc.plain_exe_trailer_soundT h hto hb hag hargs hcoreLoad hargCore heq hσ')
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
        (IxCC.Exe.Plain.Rc.plain_exe_trailer_soundT h hto hb hag hargs hcoreLoad hargCore heq
          (Run.other_of_unspecified hr' hu 0))
      exact hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.Rc.plain_exe_keptT h hto hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim

/-- **`Tier2` for a shipped immortal or zero-RC executable whose source may trap.** -/
theorem tier2_plain_shippedT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩)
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
      (IxCC.Exe.Plain.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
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
        (IxCC.Exe.Plain.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq
          (Run.other_of_unspecified hr' hu 0))
      exact hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.plain_exe_keptT h hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim

/-! ## `Tier1 ∧ Tier2` on a shipped file, from the grounding and `NeverStuck` -/

/-- **`Tier1OnFile ∧ Tier2` for a shipped plain-RC executable whose source may trap**: from the
grounding's facts on the source (`GroundOkR`), canonical results, the claim's arity, and
`NeverStuck` on every input of that arity. What is printed agrees with the kernel's meaning of the
target; a run that does not complete reports a resource limit or a trap (the trap where the source
traps), and stays safe. -/
theorem Rc.tier12_shippedT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkR r rc.front.src (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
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
  exact tier1Clauses_of_outcomeRT (view := rc.front.view) hok (viewNat_treeViewOf _ _ 0) harity
    hcanon hout

/-- **`Tier1OnFile ∧ Tier2` for a shipped immortal or zero-RC executable whose source may trap.** -/
theorem tier12_shippedT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkR r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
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
  exact tier1Clauses_of_outcomeRT (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
    hcanon hout

end IxCC.Correct

/-! ## Axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`), for this module and for
`IxCC.Exe.Plain.Trap` -/

/-- info: 'IxCC.Sem.RefinesOn.stuck_of_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Sem.RefinesOn.stuck_of_stuck

/-- info: 'IxCC.Sem.RefinesOn.trap_or_stuck_of_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Sem.RefinesOn.trap_or_stuck_of_trap

/-- info: 'IxCC.Exe.Plain.PlainShows.refines_exeT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.PlainShows.refines_exeT

/-- info: 'IxCC.Exe.Plain.PlainExeOutcomeT.goesWrong_of_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.PlainExeOutcomeT.goesWrong_of_other

/-- info: 'IxCC.Exe.Plain.plain_exe_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_exe_soundT

/-- info: 'IxCC.Exe.Plain.Rc.plain_exe_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Rc.plain_exe_soundT

/-- info: 'IxCC.Exe.Plain.plain_exe_trailer_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_exe_trailer_soundT

/-- info: 'IxCC.Exe.Plain.Rc.plain_exe_trailer_soundT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Rc.plain_exe_trailer_soundT

/-- info: 'IxCC.Exe.Plain.plain_exe_keptT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.plain_exe_keptT

/-- info: 'IxCC.Exe.Plain.Rc.plain_exe_keptT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Plain.Rc.plain_exe_keptT

/-- info: 'IxCC.Correct.tier1Clauses_of_outcomeRT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Clauses_of_outcomeRT

/-- info: 'IxCC.Correct.sysAllowed_of_outcomeT' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.sysAllowed_of_outcomeT

/-- info: 'IxCC.Correct.Rc.tier2_plain_shippedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.tier2_plain_shippedT

/-- info: 'IxCC.Correct.tier2_plain_shippedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier2_plain_shippedT

/-- info: 'IxCC.Correct.Rc.tier12_shippedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.tier12_shippedT

/-- info: 'IxCC.Correct.tier12_shippedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier12_shippedT

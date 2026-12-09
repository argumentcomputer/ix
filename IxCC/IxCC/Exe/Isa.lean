import IxCC.Exe.Cert

/-! # The x86-64 tier an executable requires (`Exe.Cert.requiredIsa`)

The tier is read off the program a verifier replays, not off the trailer: the trailer
records no target, and a replayed program is the shipped one byte for byte. Every route
replays to a `Recheck.Artifact` whose `backend.program` is the typed x86 program the object
encodes, so the check covers the routes that never select for a target (plain RC, the
standard-input routes, BigNat with its limb library) as well as those that do.

No callee escapes the check: `IsaTarget.instrAllows` passes `call`, `callRuntime` and
`unwind` without a row check because a `call` targets a block of the same checked program,
an `unwind` executes `X86.unwindRow` (a base `mov`), and a `callRuntime` is an external
relocation, which the executable writer refuses (`X86.Exe.objectPartsFor`, `.relocations`),
so no executable links code from outside the program.

The executable's shell (startup, the standard-input reader, the machine driver) is emitted
outside the backend program and rebuilt byte for byte by `verify-exe`; that each shell uses
only base-tier rows, whatever it is built for, is proved: `X86.Exe.shell_allows_base`,
`X86.Exe.Bytes.shell_allows_base` and `X86.Exe.Machine.shell_allows_base`. -/

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert
open IxCC.Xv.Select (IsaTarget)

/-- The weakest x86-64 tier a typed program runs on. `beyondV3` is a program with a row
neither tier admits (AES-NI or PCLMULQDQ: `Op.isaTier` assigns no row to AVX2). -/
inductive RequiredIsa where
  | base
  | v3
  | beyondV3
  deriving DecidableEq, Repr, Inhabited

def requiredIsaOf (p : X86.Program) : RequiredIsa :=
  if IsaTarget.base.programAllows p then .base
  else if IsaTarget.v3.programAllows p then .v3
  else .beyondV3

def RequiredIsa.render : RequiredIsa → String
  | .base => "x86-64 base"
  | .v3 => "x86-64-v3"
  | .beyondV3 => "beyond x86-64-v3 (AES-NI or PCLMULQDQ rows)"

/-- Whether a processor of tier `t` runs a program requiring `r`. -/
def RequiredIsa.within : RequiredIsa → IsaTarget → Bool
  | .base, _ => true
  | .v3, t => t == .v3
  | .beyondV3, _ => false

private theorem allowsOp_of_base {t : IsaTarget} {o : X86.Op}
    (h : IsaTarget.base.allowsOp o = true) : t.allowsOp o = true := by
  unfold IsaTarget.allowsOp at h ⊢
  generalize o.isaTier = k at h ⊢
  cases t <;> cases k <;> simp_all [IsaTarget.allowsTier]

private theorem all_mono {α : Type} {l : List α} {f g : α → Bool}
    (hfg : ∀ a, f a = true → g a = true) (h : l.all f = true) : l.all g = true :=
  List.all_eq_true.mpr fun a ha => hfg a (List.all_eq_true.mp h a ha)

private theorem instrAllows_of_base {t : IsaTarget} {i : X86.Instr}
    (h : IsaTarget.base.instrAllows i = true) : t.instrAllows i = true := by
  cases i <;> simp only [IsaTarget.instrAllows, Bool.and_eq_true] at h ⊢
  · exact allowsOp_of_base h
  · exact ⟨allowsOp_of_base h.1, allowsOp_of_base h.2⟩
  · exact ⟨allowsOp_of_base h.1, all_mono (fun _ => allowsOp_of_base) h.2⟩

private theorem programAllows_of_base {t : IsaTarget} {p : X86.Program}
    (h : IsaTarget.base.programAllows p = true) : t.programAllows p = true := by
  unfold IsaTarget.programAllows at h ⊢
  refine all_mono (fun b hb => ?_) h
  unfold IsaTarget.blockAllows at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  refine ⟨all_mono (fun _ => instrAllows_of_base) hb.1, ?_⟩
  revert hb
  cases b.terminator <;> simp only [and_imp] <;> intro _ h <;> first | exact h | exact allowsOp_of_base h

/-- A program accepted as within tier `t` runs only rows `t` admits. -/
theorem requiredIsaOf_within {p : X86.Program} {t : IsaTarget}
    (h : (requiredIsaOf p).within t = true) : t.programAllows p = true := by
  unfold requiredIsaOf at h
  by_cases hb : IsaTarget.base.programAllows p = true
  · exact programAllows_of_base hb
  · by_cases hv : IsaTarget.v3.programAllows p = true
    · cases t
      · simp only [hb, hv, Bool.false_eq_true, ↓reduceIte, RequiredIsa.within] at h
        exact absurd h (by decide)
      · exact hv
    · simp only [hb, hv, Bool.false_eq_true, ↓reduceIte, RequiredIsa.within] at h

/-- The artifact an executable's embedded certificate replays to, by the verifier's own
replay (`verifyCertSinglePassBytes` for a standard-input executable, `verifyExeBytesTyped`
otherwise). -/
def replayedArtifact (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) : Except Err Recheck.Artifact := do
  if isBytesExePayload exeBytes then
    let (_, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
      Exe.err "exe.cert.trailer" e.render
    let mode ← (payloadModeOf payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let inner ← if mode == modeSuccinct then
        (decodeMode02Payload payloadBytes).map (·.bundleBytes) |>.mapError fun e =>
          Exe.err "exe.cert.payload" e.render
      else pure payloadBytes
    let payload ← (Payload.decode inner).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    verifyCertSinglePassBytes (Recheck.Config.forInput selCfg inp) inp claim certText limits
  else
    let (_, rep) ← verifyExeBytesTyped exeBytes extEnv? extEq? limits bigNatTrust
    pure rep.toRecheckArtifact

end IxCC.Exe.Cert

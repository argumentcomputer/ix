import IxCC.Recheck.Rc.RawReplay
import IxCC.Shape.Src.Check
import IxCC.Exe
import IxCC.X86.ELFCheckK
import IxCC.X86.Exe.Cert

/-! # Pure soundness verifier core and deterministic quality metrics (`IxCC.VerifySound`)

Production-layer core of the soundness verifier (`verifySoundCore`), free of
`Lean.Json` and `String` error formatting and importing neither `IxCCGrounding`
nor `IxCCCorrect` nor the kernel's semantic model.

Each check runs once:
1. Single replay (`Recheck.run` for zero-RC / immortal, or algebraic
   `Recheck.RcReplay.runRawFull` for plain-RC) yielding a `Replayed` artifact.
2. Single kernel-reducible executable rebuild (`buildExeK`, delegating to
   `X86.Exe.writeCheckedK`) binding `layout`, plus list-style core byte match
   (`X86.ELF.bytesEq core ce.bytes`).
3. Single shape decision (`SrcShape.certOk rep.src sc`).
4. Single caller-supplied grounding + root-shape decision (`groundPred`), which
   `IxCCCorrect.VerifySound` instantiates with `EnvReading`-parametric
   `budgetB` + `groundOkB` + `shapeRootB` + `abiOf == claim.abi`.
5. Deterministic static quality metrics (`computeQualityMetrics`). -/

set_option autoImplicit false

namespace IxCC

/-! ## Deterministic static quality metrics (`QualityMetrics` defined in `IxCC.X86.Exe.Cert`) -/

/-- Static instruction + terminator count over the laid-out typed x86 program. -/
def staticProgramCost (prog : X86.Program) : Nat :=
  prog.blocks.toList.foldl (fun acc b => acc + b.instructions.size + 1) 0

/-- Maximum single-function stack frame footprint (checked minimal frame size
plus 8-byte return address) across all functions in `xl`. -/
def maxFrameBytes (xl : Xv.LProgram) : Nat :=
  xl.funcs.toList.foldl
    (fun acc f => max acc (Xv.Stacking.FrameLayout.expectedSize f.facts + 8)) 0

/-- Deterministic static quality metric computation from `a`, `core`, and `policyTier`. -/
def computeQualityMetrics (a : Recheck.Artifact) (core : ByteArray) (policyTier : Nat := 0) :
    QualityMetrics :=
  { codeBytes := a.backend.encoded.text.size
    staticCost := staticProgramCost a.backend.program
    maxStackBytes := maxFrameBytes a.xl
    elfBytes := core.size
    policyTier }

/-- `MetricsMatch a core m`: `m` is the exact deterministic static quality
metrics of artifact `a` and core executable `core` at a valid certified policy
tier (`0` = zero-RC / immortal, `1` = plain-RC). -/
def MetricsMatch (a : Recheck.Artifact) (core : ByteArray) (m : QualityMetrics) : Prop :=
  ∃ policyTier, (policyTier = 0 ∨ policyTier = 1) ∧
    m = computeQualityMetrics a core policyTier

/-! ## Algebraic certificate union and single replay -/

/-- Algebraic union of a zero-RC/immortal certificate and an algebraic plain-RC
certificate (zero `String`, zero `Lean.Json`). -/
inductive ZeroOrRcRawCert where
  | zero (cert : Recheck.Cert)
  | plainRc (cert : Recheck.RcReplay.RcRawCert)
  deriving Inhabited

def ZeroOrRcRawCert.policyTier : ZeroOrRcRawCert → Nat
  | .zero _ => 0
  | .plainRc _ => 1

def ZeroOrRcRawCert.base : ZeroOrRcRawCert → Recheck.Cert
  | .zero c => c
  | .plainRc c => c.base

/-- Outcome of a single certificate replay, carrying the unified
`Recheck.Artifact` view together with the path-specific root-0 observation view. -/
inductive Replayed where
  | zero (cert : Recheck.Cert) (art : Recheck.Artifact)
  | plainRc (cert : Recheck.RcReplay.RcRawCert) (full : Recheck.RcReplay.RawFull)

def Replayed.artifact : Replayed → Recheck.Artifact
  | .zero _ a => a
  | .plainRc _ full => full.toRecheckArtifact

def Replayed.src : Replayed → Src.Program
  | .zero _ a => a.src
  | .plainRc _ full => full.artifact.front.src

def Replayed.checked : Replayed → Src.Relevance.Checked
  | .zero _ a => a.checked
  | .plainRc _ full => full.artifact.front.checked

def Replayed.ann : Replayed → Src.Relevance.Ann
  | .zero c _ => c.relevance
  | .plainRc c _ => c.base.relevance

def Replayed.view0 : Replayed → Option Sem.Obs → Option (Option Sem.Obs)
  | .zero _ a => a.front.view 0
  | .plainRc _ full => full.artifact.front.view 0

def Replayed.policyTier : Replayed → Nat
  | .zero _ _ => 0
  | .plainRc _ _ => 1

/-- Single replay dispatching on `ZeroOrRcRawCert` (zero JSON, zero duplicate passes). -/
def replayOne (cfg : Recheck.Config) (P : Src.Program) : ZeroOrRcRawCert → Option Replayed
  | .zero c =>
    match Recheck.run cfg P c with
    | .ok a => some (.zero c a)
    | .error _ => none
  | .plainRc c =>
    match Recheck.RcReplay.runRawFull cfg P c with
    | .ok full => some (.plainRc c full)
    | .error _ => none

/-! ## Zero-`String` kernel-reducible executable rebuild (`buildExeK`) -/

/-- Pure `Option` twin of `Exe.fragment` without `String` error formatting. -/
def fragmentRaw (a : Recheck.Artifact) : Option (Recheck.Root × X86.Exe.ResultKind) :=
  match a.roots.head? with
  | none => none
  | some root =>
    if decide (root.params ≤ Recheck.maxParams) && CompileClaim.rootParamsAllNat a.src root then
      match root.ty with
      | some (_, .nat) => some (root, .nat)
      | some (sig, .ind i) =>
        if CompileClaim.isImmortalViewType sig (.ind i) then
          some (root, .enum ((sig.inds[i]?.map List.length).getD 0))
        else none
      | none => none
    else none

/-- Pure `Option` twin of `Exe.input` without `String` error formatting. -/
def inputRaw (a : Recheck.Artifact) (layout : X86.Exe.Layout) : Option X86.Exe.Input :=
  match fragmentRaw a with
  | none => none
  | some (root, result) =>
    if layout.check then
      some { object := a.object, root := root.symbol, arity := root.params, result, layout }
    else none

/-- Pure `Option` kernel-reducible executable builder using `X86.Exe.writeCheckedK`
with zero `String` error formatting. -/
def buildExeK (a : Recheck.Artifact) (layout : X86.Exe.Layout) :
    Option ((i : X86.Exe.Input) × X86.Exe.Certified i) :=
  match inputRaw a layout with
  | none => none
  | some i =>
    match X86.Exe.writeCheckedK i with
    | .ok c => some ⟨i, c⟩
    | .error _ => none

theorem fragmentRaw_to_fragment {a : Recheck.Artifact} {p : Recheck.Root × X86.Exe.ResultKind}
    (h : fragmentRaw a = some p) : Exe.fragment a = .ok p := by
  unfold fragmentRaw at h
  unfold Exe.fragment
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases hr : a.roots.head? with
  | none => simp [hr] at h
  | some root =>
    simp only [hr] at h ⊢
    cases hpar : decide (root.params ≤ Recheck.maxParams) with
    | false => simp [hpar] at h
    | true =>
      have hle : root.params ≤ Recheck.maxParams := of_decide_eq_true hpar
      cases hnat : CompileClaim.rootParamsAllNat a.src root with
      | false => simp [hpar, hnat] at h
      | true =>
        simp only [hpar, hnat, Bool.and_self, ↓reduceIte] at h
        simp only [hle, ↓reduceIte]
        cases hty : root.ty with
        | none => simp [hty] at h
        | some st =>
          rcases st with ⟨sig, ty⟩
          cases ty with
          | nat =>
            simp only [hty, Option.some.injEq] at h
            subst h
            rfl
          | ind i =>
            simp only [hty] at h ⊢
            split at h
            · rename_i himm
              simp only [Option.some.injEq] at h
              subst h
              simp only [himm, ↓reduceIte]
            · cases h

theorem inputRaw_to_input {a : Recheck.Artifact} {layout : X86.Exe.Layout} {i : X86.Exe.Input}
    (h : inputRaw a layout = some i) : Exe.input a layout = .ok i := by
  unfold inputRaw at h
  unfold Exe.input
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases hf : fragmentRaw a with
  | none => simp [hf] at h
  | some pair =>
    obtain ⟨root, result⟩ := pair
    simp only [hf] at h
    cases hlay : layout.check with
    | false => simp [hlay] at h
    | true =>
      simp only [hlay, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [fragmentRaw_to_fragment hf, ↓reduceIte]

theorem buildExeK_to_build {a : Recheck.Artifact} {layout : X86.Exe.Layout}
    {res : (i : X86.Exe.Input) × X86.Exe.Certified i}
    (h : buildExeK a layout = some res) : Exe.build a layout = .ok res := by
  unfold buildExeK at h
  unfold Exe.build
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases hi : inputRaw a layout with
  | none => simp [hi] at h
  | some i =>
    simp only [hi] at h
    cases hw : X86.Exe.writeCheckedK i with
    | error e => simp [hw] at h
    | ok c =>
      simp only [hw, Option.some.injEq] at h
      subst h
      simp only [inputRaw_to_input hi, hw]

/-! ## Pure `verifySoundCore` -/

/-- **Pure, kernel-reducible soundness verifier core**: runs replay once,
rebuilds and validates the core executable against `layout` via `writeCheckedK`,
checks byte equality with `core`, checks the shape certificate `sc`, runs the
caller's grounding/ABI decision `groundPred`, and returns deterministic
`QualityMetrics`. -/
def verifySoundCore
    (layout : X86.Exe.Layout)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool) : Option QualityMetrics :=
  match replayOne cfg P cert with
  | none => none
  | some rep =>
    match buildExeK rep.artifact layout with
    | none => none
    | some ⟨_, ce⟩ =>
      if X86.ELF.bytesEq core ce.bytes &&
         SrcShape.certOk rep.src sc &&
         groundPred rep.src rep.checked rep.ann rep.view0 then
        some (computeQualityMetrics rep.artifact ce.bytes rep.policyTier)
      else none

/-- Decomposition of an accepting `verifySoundCore` run into its verified
witnesses (replay, certified executable, byte equality, shape certificate,
grounding predicate, and exact static metrics). -/
theorem verifySoundCore_ok
    {layout : X86.Exe.Layout} {core : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert}
    {groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool}
    {m : QualityMetrics}
    (h : verifySoundCore layout core cfg P cert sc groundPred = some m) :
    ∃ (rep : Replayed) (inp' : X86.Exe.Input) (ce : X86.Exe.Certified inp'),
      replayOne cfg P cert = some rep ∧
      Exe.build rep.artifact layout = .ok ⟨inp', ce⟩ ∧
      ce.bytes = core ∧
      SrcShape.certOk rep.src sc = true ∧
      groundPred rep.src rep.checked rep.ann rep.view0 = true ∧
      m = computeQualityMetrics rep.artifact core rep.policyTier ∧
      MetricsMatch rep.artifact core m := by
  unfold verifySoundCore at h
  cases hrep : replayOne cfg P cert with
  | none => simp [hrep] at h
  | some rep =>
    simp only [hrep] at h
    cases hb : buildExeK rep.artifact layout with
    | none => simp [hb] at h
    | some built =>
      obtain ⟨inp', ce⟩ := built
      simp only [hb] at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true, X86.ELF.bytesEq_eq, beq_iff_eq] at hcond
        obtain ⟨⟨hbytes, hshape⟩, hground⟩ := hcond
        have htier : rep.policyTier = 0 ∨ rep.policyTier = 1 := by
          cases rep <;> simp [Replayed.policyTier]
        refine ⟨rep, inp', ce, rfl, buildExeK_to_build hb, hbytes.symm, hshape, hground, ?_, ?_⟩
        · rw [← h, hbytes]
        · exact ⟨rep.policyTier, htier, by rw [← h, hbytes]⟩
      · cases h

/-- Exact specification of `replayOne` in the zero-RC / immortal case. -/
theorem replayOne_zero {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {rep : Replayed} (h : replayOne cfg P (.zero c) = some rep) :
    ∃ a, Recheck.run cfg P c = .ok a ∧ rep = .zero c a := by
  unfold replayOne at h
  cases hrun : Recheck.run cfg P c with
  | error e => simp [hrun] at h
  | ok a =>
    simp only [hrun, Option.some.injEq] at h
    exact ⟨a, rfl, h.symm⟩

/-- Exact specification of `replayOne` in the algebraic plain-RC case. -/
theorem replayOne_plainRc {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.RcRawCert} {rep : Replayed}
    (h : replayOne cfg P (.plainRc c) = some rep) :
    ∃ full, Recheck.RcReplay.runRawFull cfg P c = .ok full ∧ rep = .plainRc c full := by
  unfold replayOne at h
  cases hrun : Recheck.RcReplay.runRawFull cfg P c with
  | error e => simp [hrun] at h
  | ok full =>
    simp only [hrun, Option.some.injEq] at h
    exact ⟨full, rfl, h.symm⟩

/-- **Shipped-file production core verifier**: checks exact deterministic
`.ix.cert` trailer assembly (`X86.Exe.Cert.checkTrailer core payload shipped`)
and runs `verifySoundCore` on `core`. -/
def verifySoundShippedCore
    (layout : X86.Exe.Layout)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool) : Option QualityMetrics :=
  if X86.Exe.Cert.checkTrailer core payload shipped then
    verifySoundCore layout core cfg P cert sc groundPred
  else none

/-- Decomposition of an accepting `verifySoundShippedCore` run. -/
theorem verifySoundShippedCore_ok
    {layout : X86.Exe.Layout} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert}
    {groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool}
    {m : QualityMetrics}
    (h : verifySoundShippedCore layout core payload shipped cfg P cert sc groundPred = some m) :
    X86.Exe.Cert.checkTrailer core payload shipped = true ∧
    verifySoundCore layout core cfg P cert sc groundPred = some m := by
  unfold verifySoundShippedCore at h
  cases hchk : X86.Exe.Cert.checkTrailer core payload shipped with
  | false => simp [hchk] at h
  | true =>
    simp only [hchk, ↓reduceIte] at h
    exact ⟨rfl, h⟩

end IxCC

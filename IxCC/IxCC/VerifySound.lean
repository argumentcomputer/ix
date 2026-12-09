import IxCC.Recheck.Rc.RawReplay
import IxCC.Recheck.Rc.RawOptReplay
import IxCC.Recheck.DefAsserts
import IxCC.Shape.Src.Check
import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.ProduceT
import IxCC.Shape.Src.Hook
import IxCC.Exe
import IxCC.Exe.Cert.Proof
import IxCC.X86.ELFCheckK
import IxCC.X86.Exe.Cert
import IxCC.Check

/-! # Pure soundness verifier core and deterministic quality metrics (`IxCC.VerifySound`)

Production-layer core of the soundness verifier (`verifySoundCore`), free of
`Lean.Json` and `String` error formatting and importing neither `IxCCGrounding`
nor `IxCCCorrect` nor the kernel's semantic model.

Each check runs once:
1. Single replay (`Recheck.run` for zero-RC / immortal, or algebraic
   `Recheck.RcReplay.runRawFull` for plain-RC; for `--opt` certificates
   `Recheck.OptReplay.runOpt` and the algebraic `Recheck.OptReplay.runOptRcRaw`) yielding a
   `Replayed` artifact.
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

/-! ## Algebraic certificate union and single replay -/

/-- Algebraic union of a zero-RC/immortal certificate and an algebraic plain-RC
certificate (zero `String`, zero `Lean.Json`), and of their `--opt` forms (IxMP lane R, E6):
`opt`, the immortal / zero-RC `--opt` certificate (`OptReplay.OptReplayCert`, no `Lean.Json`), and
`rcOpt`, the plain-RC `--opt` certificate with the algebraic ownership part
(`OptReplay.RcOptRawCert`). -/
inductive ZeroOrRcRawCert where
  | zero (cert : Recheck.Cert)
  | plainRc (cert : Recheck.RcReplay.RcRawCert)
  | opt (cert : Recheck.OptReplay.OptReplayCert)
  | rcOpt (cert : Recheck.OptReplay.RcOptRawCert)
  deriving Inhabited

def ZeroOrRcRawCert.policyTier : ZeroOrRcRawCert → Nat
  | .zero _ => 0
  | .plainRc _ => 1
  | .opt _ => 0
  | .rcOpt _ => 1

def ZeroOrRcRawCert.base : ZeroOrRcRawCert → Recheck.Cert
  | .zero c => c
  | .plainRc c => c.base
  | .opt c => c.base
  | .rcOpt c => c.rc.base

/-- Outcome of a single certificate replay, carrying the unified
`Recheck.Artifact` view together with the path-specific root-0 observation view. -/
inductive Replayed where
  | zero (cert : Recheck.Cert) (art : Recheck.Artifact)
  | plainRc (cert : Recheck.RcReplay.RcRawCert) (full : Recheck.RcReplay.RawFull)
  | opt (cert : Recheck.OptReplay.OptReplayCert) (art : Recheck.OptReplay.OptArtifact)
  | rcOpt (cert : Recheck.OptReplay.RcOptRawCert) (art : Recheck.OptReplay.RcOptArtifact)

def Replayed.artifact : Replayed → Recheck.Artifact
  | .zero _ a => a
  | .plainRc _ full => full.toRecheckArtifact
  | .opt _ a => a.toRecheckArtifact
  | .rcOpt _ a => a.toRecheckArtifact

def Replayed.src : Replayed → Src.Program
  | .zero _ a => a.src
  | .plainRc _ full => full.artifact.front.src
  | .opt _ a => a.front.src
  | .rcOpt _ a => a.front.src

def Replayed.checked : Replayed → Src.Relevance.Checked
  | .zero _ a => a.checked
  | .plainRc _ full => full.artifact.front.checked
  | .opt _ a => a.front.checked
  | .rcOpt _ a => a.front.checked

def Replayed.ann : Replayed → Src.Relevance.Ann
  | .zero c _ => c.relevance
  | .plainRc c _ => c.base.relevance
  | .opt c _ => c.base.relevance
  | .rcOpt c _ => c.rc.base.relevance

def Replayed.view0 : Replayed → Option Sem.Obs → Option (Option Sem.Obs)
  | .zero _ a => a.front.view 0
  | .plainRc _ full => full.artifact.front.view 0
  | .opt _ a => a.front.view 0
  | .rcOpt _ a => a.front.view 0

def Replayed.policyTier : Replayed → Nat
  | .zero _ _ => 0
  | .plainRc _ _ => 1
  | .opt _ _ => 0
  | .rcOpt _ _ => 1

/-- The ISA admission gate on a replay: `some rep` exactly when the replayed program's every
instruction is admitted by the verifier's required target `cfg.requireIsa` (always, when none is
named).
The gate is recomputed from the replayed program, so a certificate whose routes the selection
target does not reach is refused rather than trusted. -/
def Replayed.gate (cfg : Recheck.Config) (rep : Replayed) : Option Replayed :=
  if Xv.Select.programAllowsIsa cfg.requireIsa rep.artifact.backend.program then some rep else none

theorem Replayed.gate_eq {cfg : Recheck.Config} {rep rep' : Replayed}
    (h : Replayed.gate cfg rep = some rep') : rep' = rep := by
  unfold Replayed.gate at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem Replayed.gate_allows {cfg : Recheck.Config} {rep rep' : Replayed}
    (h : Replayed.gate cfg rep = some rep') :
    Xv.Select.programAllowsIsa cfg.requireIsa rep'.artifact.backend.program = true := by
  have e := Replayed.gate_eq h
  subst e
  unfold Replayed.gate at h
  split at h
  · assumption
  · cases h

/-- Single replay dispatching on `ZeroOrRcRawCert` (zero JSON, zero duplicate passes). The `--opt`
certificates (IxMP lane R, E6) replay through `OptReplay.runOpt` and the algebraic
`OptReplay.runOptRcRaw`: the certified `Lir.Opt.run` pipeline, then the certificate's optimised
program checked by the proved validator (`checkOptCert`). Every replay passes `Replayed.gate`. -/
def replayOne (cfg : Recheck.Config) (P : Src.Program) : ZeroOrRcRawCert → Option Replayed
  | .zero c =>
    match Recheck.run cfg P c with
    | .ok a => Replayed.gate cfg (.zero c a)
    | .error _ => none
  | .plainRc c =>
    match Recheck.RcReplay.runRawFull cfg P c with
    | .ok full => Replayed.gate cfg (.plainRc c full)
    | .error _ => none
  | .opt c =>
    match Recheck.OptReplay.runOpt cfg P c with
    | .ok a => Replayed.gate cfg (.opt c a)
    | .error _ => none
  | .rcOpt c =>
    match Recheck.OptReplay.runOptRcRaw cfg P c with
    | .ok a => Replayed.gate cfg (.rcOpt c a)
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
    simp only [hrun] at h
    exact ⟨a, rfl, Replayed.gate_eq h⟩

/-- Exact specification of `replayOne` in the algebraic plain-RC case. -/
theorem replayOne_plainRc {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.RcRawCert} {rep : Replayed}
    (h : replayOne cfg P (.plainRc c) = some rep) :
    ∃ full, Recheck.RcReplay.runRawFull cfg P c = .ok full ∧ rep = .plainRc c full := by
  unfold replayOne at h
  cases hrun : Recheck.RcReplay.runRawFull cfg P c with
  | error e => simp [hrun] at h
  | ok full =>
    simp only [hrun] at h
    exact ⟨full, rfl, Replayed.gate_eq h⟩

/-- Exact specification of `replayOne` in the immortal / zero-RC `--opt` case (IxMP lane R, E6). -/
theorem replayOne_opt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {rep : Replayed}
    (h : replayOne cfg P (.opt c) = some rep) :
    ∃ a, Recheck.OptReplay.runOpt cfg P c = .ok a ∧ rep = .opt c a := by
  unfold replayOne at h
  cases hrun : Recheck.OptReplay.runOpt cfg P c with
  | error e => simp [hrun] at h
  | ok a =>
    simp only [hrun] at h
    exact ⟨a, rfl, Replayed.gate_eq h⟩

/-- Exact specification of `replayOne` in the plain-RC `--opt` case (IxMP lane R, E6): the
algebraic replay, and the `runOptRc` replay of the proof-only JSON certificate it stands for. -/
theorem replayOne_rcOpt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptRawCert} {rep : Replayed}
    (h : replayOne cfg P (.rcOpt c) = some rep) :
    ∃ a, Recheck.OptReplay.runOptRcRaw cfg P c = .ok a ∧
      Recheck.OptReplay.runOptRc cfg P c.toCert = .ok a ∧ rep = .rcOpt c a := by
  unfold replayOne at h
  cases hrun : Recheck.OptReplay.runOptRcRaw cfg P c with
  | error e => simp [hrun] at h
  | ok a =>
    simp only [hrun] at h
    exact ⟨a, rfl, Recheck.OptReplay.runOptRcRaw_to_runOptRc hrun, Replayed.gate_eq h⟩

/-- **ISA admission of every accepted replay**: whatever `replayOne` returns runs only
instructions the verifier's required target `cfg.requireIsa` admits. With
`cfg.requireIsa = some .base`, an artifact
selected for `.v3` (any `mulx`/`rorx`/`shlx`/`shrx`/`sarx`/`adcx`/`adox` row) is refused. -/
theorem replayOne_isa {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {rep : Replayed} (h : replayOne cfg P cert = some rep) :
    Xv.Select.programAllowsIsa cfg.requireIsa rep.artifact.backend.program = true := by
  unfold replayOne at h
  cases cert with
  | zero c =>
    cases hrun : Recheck.run cfg P c with
    | error e => simp [hrun] at h
    | ok a => simp only [hrun] at h; exact Replayed.gate_allows h
  | plainRc c =>
    cases hrun : Recheck.RcReplay.runRawFull cfg P c with
    | error e => simp [hrun] at h
    | ok full => simp only [hrun] at h; exact Replayed.gate_allows h
  | opt c =>
    cases hrun : Recheck.OptReplay.runOpt cfg P c with
    | error e => simp [hrun] at h
    | ok a => simp only [hrun] at h; exact Replayed.gate_allows h
  | rcOpt c =>
    cases hrun : Recheck.OptReplay.runOptRcRaw cfg P c with
    | error e => simp [hrun] at h
    | ok a => simp only [hrun] at h; exact Replayed.gate_allows h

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

/-! ## Extended first-order root classification (`ExtRootTy` / `fragmentRawExt`)

Production-layer mirror of `IxCC.Grounding.FoTyExt` (`nat`, `enum`, `word`,
`option`, `pair`, `list`, `byteArray`) without importing `IxCCGrounding`.
Conservatively extends `fragmentRaw` (`fragmentRawExt_of_fragmentRaw`) and
exposes `verifySoundObjExtCore` for arbitrary `ExtRootTy` roots. -/

/-- Production-layer mirror of `IxCC.Grounding.FoTyExt`: classifies all 7
extended first-order root ABI shapes (`nat`, `enum`, `word`, `option`, `pair`,
`list`, `byteArray`). -/
inductive ExtRootTy where
  | nat
  | enum (ind : Src.CId) (ctors : Nat)
  | word (w : Src.Width)
  | option (t : ExtRootTy)
  | pair (a b : ExtRootTy)
  | list (t : ExtRootTy)
  | byteArray
  deriving DecidableEq, Repr, Inhabited

/-- Optional constant-ID schema for recognizing fixed-width word and structured
container types (`UInt8`/`16`/`32`/`64`, `Option`, `Prod`, `List`, `ByteArray`)
in `Src.Program`. -/
structure ExtRootSchema where
  wordInd : Src.Width → Option Src.CId := fun _ => none
  optionInd : Option Src.CId := none
  pairInd : Option Src.CId := none
  listInd : Option Src.CId := none
  byteArrayInd : Option Src.CId := none
  deriving Inhabited

/-- Executable shell rendering class supported by `X86.Exe.ResultKind` for an
`ExtRootTy`: `Nat` and fixed-width unsigned words render as `.nat`, field-less
enumerations as `.enum ctors`, and structured container types return `none`. -/
def ExtRootTy.toResultKind? : ExtRootTy → Option X86.Exe.ResultKind
  | .nat => some .nat
  | .enum _ n => some (.enum n)
  | .word _ => some .nat
  | .option _ | .pair _ _ | .list _ | .byteArray => none

private def matchWordInd (sch : ExtRootSchema) (c : Src.CId) : Option Src.Width :=
  if sch.wordInd .w8 == some c then some .w8
  else if sch.wordInd .w16 == some c then some .w16
  else if sch.wordInd .w32 == some c then some .w32
  else if sch.wordInd .w64 == some c then some .w64
  else none

/-- Fuel-bounded structural classifier of a `Src.Term` into `ExtRootTy` across
all 7 shapes (`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`). -/
def classifyTermExt (p : Src.Program) (sch : ExtRootSchema) : Nat → Src.Term → Option ExtRootTy
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .const c [] =>
      if p.known.nat == some c then some .nat
      else if sch.byteArrayInd == some c then some .byteArray
      else match matchWordInd sch c with
      | some w => some (.word w)
      | none =>
        match p.decl? c with
        | some (.induct _ 0 0 0 _ cs) =>
          if cs.all (fun ctor => match p.decl? ctor with
              | some (.ctor _ 0 d' _ 0 0 _) => d' == c
              | _ => false) then
            some (.enum c cs.length)
          else none
        | _ => none
    | .app (.const c [.zero]) a _ _ =>
      if sch.optionInd == some c then
        (classifyTermExt p sch fuel a).map .option
      else if sch.listInd == some c then
        (classifyTermExt p sch fuel a).map .list
      else none
    | .app (.app (.const c [.zero, .zero]) a _ _) b _ _ =>
      if sch.pairInd == some c then
        match classifyTermExt p sch fuel a, classifyTermExt p sch fuel b with
        | some ta, some tb => some (.pair ta tb)
        | _, _ => none
      else none
    | _ => none

/-- Classify a root's parameter list and result type into `ExtRootTy` shapes
using `classifyTermExt` (conservatively generalizing `fragmentRaw` to all 7
`FoTyExt` shapes: `nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`). -/
def fragmentRawExt (a : Recheck.Artifact) (sch : ExtRootSchema := {}) (fuel : Nat := 16) :
    Option (Recheck.Root × List ExtRootTy × ExtRootTy) :=
  match a.roots.head? with
  | none => none
  | some root =>
    if decide (root.params ≤ Recheck.maxParams) then
      match a.src.decl? root.const with
      | some d =>
        if d.lvls == 0 && d.type.pis.1.length == root.params then
          let paramTys := (d.type.pis.1.take root.params).map fun (_, dom) =>
            classifyTermExt a.src sch fuel dom
          let rec collect : List (Option ExtRootTy) → Option (List ExtRootTy)
            | [] => some []
            | some t :: rest => (collect rest).map (t :: ·)
            | none :: _ => none
          match collect paramTys, classifyTermExt a.src sch fuel d.type.pis.2 with
          | some args, some res => some (root, args, res)
          | _, _ =>
            match fragmentRaw a with
            | some (_, .nat) => some (root, List.replicate root.params .nat, .nat)
            | some (_, .enum n) => some (root, List.replicate root.params .nat, .enum root.const n)
            | none => none
        else none
      | none => none
    else none

/-- Conservative extension: every root accepted by `fragmentRaw` is accepted by
`fragmentRawExt` (for any schema and fuel). -/
theorem fragmentRawExt_of_fragmentRaw {a : Recheck.Artifact} {root : Recheck.Root}
    {rk : X86.Exe.ResultKind} (h : fragmentRaw a = some (root, rk))
    (sch : ExtRootSchema := {}) (fuel : Nat := 16) :
    ∃ args res, fragmentRawExt a sch fuel = some (root, args, res) := by
  have h0 := h
  unfold fragmentRaw at h
  cases hr : a.roots.head? with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    cases hpar : decide (r.params ≤ Recheck.maxParams) with
    | false => simp [hpar] at h
    | true =>
      cases hnat : CompileClaim.rootParamsAllNat a.src r with
      | false => simp [hpar, hnat] at h
      | true =>
        simp only [hpar, hnat, Bool.and_self, ↓reduceIte] at h
        have hrEq : r = root := by
          cases hty : r.ty with
          | none => simp [hty] at h
          | some st =>
            rcases st with ⟨sig, ty⟩
            cases ty with
            | nat => simp [hty] at h; exact h.1
            | ind i =>
              simp only [hty] at h
              split at h
              · simp at h; exact h.1
              · cases h
        subst hrEq
        unfold CompileClaim.rootParamsAllNat at hnat
        cases hd : a.src.decl? r.const with
        | none => simp [hd] at hnat
        | some d =>
          simp only [hd, Bool.and_eq_true] at hnat
          obtain ⟨⟨hlvl, hlen⟩, -⟩ := hnat
          unfold fragmentRawExt
          simp only [hr, hpar, ↓reduceIte, hd, hlvl, hlen, Bool.and_self]
          split
          · rename_i args res _ _
            exact ⟨args, res, rfl⟩
          · rw [h0]
            cases rk with
            | nat => exact ⟨List.replicate r.params .nat, .nat, rfl⟩
            | enum n => exact ⟨List.replicate r.params .nat, .enum r.const n, rfl⟩

/-- Pure object-level soundness verifier core for extended `FoTyExt` roots
(`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`): runs single
replay (`replayOne`), checks `obj == rep.artifact.object`, runs `fragmentRawExt`,
and checks the caller's extended grounding predicate `groundExtPred`. -/
def verifySoundObjExtCore
    (obj : ByteArray)
    (sch : ExtRootSchema)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (groundExtPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      Recheck.Root → List ExtRootTy → ExtRootTy → Bool) :
    Option (Recheck.Root × List ExtRootTy × ExtRootTy) :=
  match replayOne cfg P cert with
  | none => none
  | some rep =>
    match fragmentRawExt rep.artifact sch with
    | none => none
    | some (root, args, res) =>
      if X86.ELF.bytesEq obj rep.artifact.object &&
         groundExtPred rep.src rep.checked rep.ann root args res then
        some (root, args, res)
      else none

theorem verifySoundObjExtCore_ok
    {obj : ByteArray} {sch : ExtRootSchema}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {groundExtPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      Recheck.Root → List ExtRootTy → ExtRootTy → Bool}
    {root : Recheck.Root} {args : List ExtRootTy} {res : ExtRootTy}
    (h : verifySoundObjExtCore obj sch cfg P cert groundExtPred = some (root, args, res)) :
    ∃ rep : Replayed,
      replayOne cfg P cert = some rep ∧
      fragmentRawExt rep.artifact sch = some (root, args, res) ∧
      rep.artifact.object = obj ∧
      groundExtPred rep.src rep.checked rep.ann root args res = true := by
  unfold verifySoundObjExtCore at h
  cases hrep : replayOne cfg P cert with
  | none => simp [hrep] at h
  | some rep =>
    simp only [hrep] at h
    cases hfrag : fragmentRawExt rep.artifact sch with
    | none => simp [hfrag] at h
    | some triple =>
      obtain ⟨r', args', res'⟩ := triple
      simp only [hfrag] at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, X86.ELF.bytesEq_eq, beq_iff_eq] at hcond
        exact ⟨rep, rfl, hfrag, hcond.1.symm, hcond.2⟩
      · cases h

/-! ## Mode `0x02` shipped-file verifier core (`checkMode02Header` defined in `IxCC.Exe.Cert`) -/

/-- Production-layer Mode `0x02` shipped-file verifier core: runs
`verifySoundShippedCore`, decodes `payload` via `decodeMode02Payload`, and
binds the Mode `0x02` header via `checkMode02Header`. -/
def verifySoundShippedMode02Core
    (layout : X86.Exe.Layout)
    (envAddr roleTableAddr targetAddr : Ixon.Address)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool) :
    Option (X86.Exe.Cert.CertMode02Payload × QualityMetrics) :=
  match verifySoundShippedCore layout core payload shipped cfg P cert sc groundPred with
  | none => none
  | some m =>
    match X86.Exe.Cert.decodeMode02Payload payload with
    | .error _ => none
    | .ok p =>
      if checkMode02Header p core envAddr roleTableAddr targetAddr layout m then
        some (p, m)
      else none

theorem verifySoundShippedMode02Core_ok
    {layout : X86.Exe.Layout} {envAddr roleTableAddr targetAddr : Ixon.Address}
    {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert}
    {groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool}
    {p : X86.Exe.Cert.CertMode02Payload} {m : QualityMetrics}
    (h : verifySoundShippedMode02Core layout envAddr roleTableAddr targetAddr
      core payload shipped cfg P cert sc groundPred = some (p, m)) :
    verifySoundShippedCore layout core payload shipped cfg P cert sc groundPred = some m ∧
    X86.Exe.Cert.decodeMode02Payload payload = .ok p ∧
    checkMode02Header p core envAddr roleTableAddr targetAddr layout m = true := by
  unfold verifySoundShippedMode02Core at h
  cases hvs : verifySoundShippedCore layout core payload shipped cfg P cert sc groundPred with
  | none => simp [hvs] at h
  | some m' =>
    simp only [hvs] at h
    cases hdec : X86.Exe.Cert.decodeMode02Payload payload with
    | error _ => simp [hdec] at h
    | ok p' =>
      simp only [hdec] at h
      split at h
      · rename_i hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, hchk⟩
      · cases h

/-! ## `DefAsserts`-enforcing verifier cores (`Replayed.checkDefAsserts`)

Closes the gap between `VerifySound*` and `Recheck.DefAsserts`: enforces decoded
Ixon v5 `Definition.asserts` (`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`,
including middle-end inline preservation and pre/post-`Lir.Opt` checks on
`--opt` routes) directly on `Replayed` artifacts with zero `Lean.Json`. -/

/-- Enforce decoded Ixon v5 `Definition.asserts` on a `Replayed` artifact across
all 4 certificate forms (`.zero`, `.plainRc`, `.opt`, `.rcOpt`), requiring zero
`Lean.Json` even on algebraic plain-RC routes. -/
def Replayed.checkDefAsserts (rd : Src.KernelFront.Reading)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    Replayed → Except Recheck.Err Unit
  | .zero c a =>
    Recheck.DefAsserts.checkWithReading rd a c witness?
  | .plainRc c full =>
    let asserts := rd.assertsMap full.artifact.front.src
    do
      Recheck.DefAsserts.checkMidNoUnsafeInline asserts
        full.artifact.front.src full.artifact.front.lam c.base.mid
      let ctx := Recheck.DefAsserts.ctxOfRcFront
        full.artifact.front full.artifact.front.lowered.program c.base.frames
      Recheck.DefAsserts.check ctx asserts witness?
  | .opt c a =>
    Recheck.OptReplay.checkOptWithReading rd a c witness?
  | .rcOpt c a =>
    let asserts := rd.assertsMap a.front.src
    do
      Recheck.DefAsserts.checkMidNoUnsafeInline asserts a.front.src a.front.lam c.rc.base.mid
      let gcMap := (Lir.Gc.compactExports a.optLir).2
      let preGcFrames := Lir.Gc.unmapList gcMap default c.rc.base.frames
      let preCtx := Recheck.DefAsserts.ctxOfRcFront
        a.front a.front.lowered.program preGcFrames
      Recheck.DefAsserts.check preCtx asserts none
      let postCtx := Recheck.DefAsserts.ctxOfRcFront a.front a.optLir preGcFrames
      Recheck.DefAsserts.check postCtx asserts witness?

/-- `Replayed.checkDefAsserts` on `.plainRc` agrees definitionally with
`DefAsserts.checkRcWithReading` on the equivalent JSON certificate `c.toCert`. -/
theorem Replayed.checkDefAsserts_plainRc_eq (rd : Src.KernelFront.Reading)
    (c : Recheck.RcReplay.RcRawCert) (full : Recheck.RcReplay.RawFull)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    (Replayed.plainRc c full).checkDefAsserts rd witness? =
      Recheck.DefAsserts.checkRcWithReading rd full.artifact c.toCert witness? := rfl

/-- `Replayed.checkDefAsserts` on `.rcOpt` agrees definitionally with
`OptReplay.checkRcOptWithReading` on the equivalent JSON certificate `c.toCert`. -/
theorem Replayed.checkDefAsserts_rcOpt_eq (rd : Src.KernelFront.Reading)
    (c : Recheck.OptReplay.RcOptRawCert) (a : Recheck.OptReplay.RcOptArtifact)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    (Replayed.rcOpt c a).checkDefAsserts rd witness? =
      Recheck.OptReplay.checkRcOptWithReading rd a c.toCert witness? := rfl

/-- **Pure soundness verifier core with `DefAsserts` enforcement**: runs
`replayOne`, enforces `rep.checkDefAsserts rd witness?` (including `@[no_rc]`,
`@[no_alloc]`, `@[bounded_stack]`, middle-end inline checks, and pre/post-opt
checks on `--opt`), rebuilds `core` via `buildExeK`, checks byte match,
`SrcShape.certOk`, and `groundPred`. -/
def verifySoundCoreWithAsserts
    (layout : X86.Exe.Layout)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) : Option QualityMetrics :=
  match replayOne cfg P cert with
  | none => none
  | some rep =>
    match rep.checkDefAsserts rd witness? with
    | .error _ => none
    | .ok () =>
      match buildExeK rep.artifact layout with
      | none => none
      | some ⟨_, ce⟩ =>
        if X86.ELF.bytesEq core ce.bytes &&
           SrcShape.certOk rep.src sc &&
           groundPred rep.src rep.checked rep.ann rep.view0 then
          some (computeQualityMetrics rep.artifact ce.bytes rep.policyTier)
        else none

/-- Decomposition of `verifySoundCoreWithAsserts`: implies EVERY guarantee of
`verifySoundCore` PLUS `rep.checkDefAsserts rd witness? = .ok ()`. -/
theorem verifySoundCoreWithAsserts_ok
    {layout : X86.Exe.Layout} {core : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool}
    {witness? : Option Recheck.DefAsserts.StackWitness}
    {m : QualityMetrics}
    (h : verifySoundCoreWithAsserts layout core cfg P rd cert sc groundPred witness? = some m) :
    verifySoundCore layout core cfg P cert sc groundPred = some m ∧
    ∃ rep, replayOne cfg P cert = some rep ∧ rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundCoreWithAsserts at h
  cases hrep : replayOne cfg P cert with
  | none => simp [hrep] at h
  | some rep =>
    simp only [hrep] at h
    cases hda : rep.checkDefAsserts rd witness? with
    | error e => simp [hda] at h
    | ok u =>
      cases u
      simp only [hda] at h
      exact ⟨by unfold verifySoundCore; simp only [hrep]; exact h, rep, rfl, hda⟩

/-- **Shipped-file production core verifier with `DefAsserts` enforcement**. -/
def verifySoundShippedCoreWithAsserts
    (layout : X86.Exe.Layout)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) : Option QualityMetrics :=
  if X86.Exe.Cert.checkTrailer core payload shipped then
    verifySoundCoreWithAsserts layout core cfg P rd cert sc groundPred witness?
  else none

/-- Decomposition of `verifySoundShippedCoreWithAsserts`: implies
`verifySoundShippedCore` PLUS `rep.checkDefAsserts rd witness? = .ok ()`. -/
theorem verifySoundShippedCoreWithAsserts_ok
    {layout : X86.Exe.Layout} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool}
    {witness? : Option Recheck.DefAsserts.StackWitness}
    {m : QualityMetrics}
    (h : verifySoundShippedCoreWithAsserts layout core payload shipped cfg P rd cert sc groundPred
      witness? = some m) :
    verifySoundShippedCore layout core payload shipped cfg P cert sc groundPred = some m ∧
    ∃ rep, replayOne cfg P cert = some rep ∧ rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundShippedCoreWithAsserts at h
  cases hchk : X86.Exe.Cert.checkTrailer core payload shipped with
  | false => simp [hchk] at h
  | true =>
    simp only [hchk, ↓reduceIte] at h
    obtain ⟨hcore, hda⟩ := verifySoundCoreWithAsserts_ok h
    exact ⟨by unfold verifySoundShippedCore; simp [hchk, hcore], hda⟩

/-- **Mode `0x02` shipped-file verifier core with `DefAsserts` enforcement**. -/
def verifySoundShippedMode02CoreWithAsserts
    (layout : X86.Exe.Layout)
    (envAddr roleTableAddr targetAddr : Ixon.Address)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    Option (X86.Exe.Cert.CertMode02Payload × QualityMetrics) :=
  match verifySoundShippedCoreWithAsserts layout core payload shipped cfg P rd cert sc groundPred
      witness? with
  | none => none
  | some m =>
    match X86.Exe.Cert.decodeMode02Payload payload with
    | .error _ => none
    | .ok p =>
      if checkMode02Header p core envAddr roleTableAddr targetAddr layout m then
        some (p, m)
      else none

/-- Decomposition of `verifySoundShippedMode02CoreWithAsserts`: implies
`verifySoundShippedMode02Core` PLUS `rep.checkDefAsserts rd witness? = .ok ()`. -/
theorem verifySoundShippedMode02CoreWithAsserts_ok
    {layout : X86.Exe.Layout} {envAddr roleTableAddr targetAddr : Ixon.Address}
    {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {groundPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      (Option Sem.Obs → Option (Option Sem.Obs)) → Bool}
    {witness? : Option Recheck.DefAsserts.StackWitness}
    {p : X86.Exe.Cert.CertMode02Payload} {m : QualityMetrics}
    (h : verifySoundShippedMode02CoreWithAsserts layout envAddr roleTableAddr targetAddr
      core payload shipped cfg P rd cert sc groundPred witness? = some (p, m)) :
    verifySoundShippedMode02Core layout envAddr roleTableAddr targetAddr
      core payload shipped cfg P cert sc groundPred = some (p, m) ∧
    ∃ rep, replayOne cfg P cert = some rep ∧ rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundShippedMode02CoreWithAsserts at h
  cases hvs : verifySoundShippedCoreWithAsserts layout core payload shipped cfg P rd cert sc
      groundPred witness? with
  | none => simp [hvs] at h
  | some m' =>
    simp only [hvs] at h
    obtain ⟨hship, hda⟩ := verifySoundShippedCoreWithAsserts_ok hvs
    exact ⟨by unfold verifySoundShippedMode02Core; simp only [hship]; exact h, hda⟩

/-- **Object-level extended verifier core with `DefAsserts` enforcement**. -/
def verifySoundObjExtCoreWithAsserts
    (obj : ByteArray)
    (sch : ExtRootSchema)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert)
    (groundExtPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      Recheck.Root → List ExtRootTy → ExtRootTy → Bool)
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    Option (Recheck.Root × List ExtRootTy × ExtRootTy) :=
  match replayOne cfg P cert with
  | none => none
  | some rep =>
    match rep.checkDefAsserts rd witness? with
    | .error _ => none
    | .ok () =>
      match fragmentRawExt rep.artifact sch with
      | none => none
      | some (root, args, res) =>
        if X86.ELF.bytesEq obj rep.artifact.object &&
           groundExtPred rep.src rep.checked rep.ann root args res then
          some (root, args, res)
        else none

/-- Decomposition of `verifySoundObjExtCoreWithAsserts`: implies
`verifySoundObjExtCore` PLUS `rep.checkDefAsserts rd witness? = .ok ()`. -/
theorem verifySoundObjExtCoreWithAsserts_ok
    {obj : ByteArray} {sch : ExtRootSchema}
    {cfg : Recheck.Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {cert : ZeroOrRcRawCert}
    {groundExtPred : Src.Program → Src.Relevance.Checked → Src.Relevance.Ann →
      Recheck.Root → List ExtRootTy → ExtRootTy → Bool}
    {witness? : Option Recheck.DefAsserts.StackWitness}
    {root : Recheck.Root} {args : List ExtRootTy} {res : ExtRootTy}
    (h : verifySoundObjExtCoreWithAsserts obj sch cfg P rd cert groundExtPred witness? =
      some (root, args, res)) :
    verifySoundObjExtCore obj sch cfg P cert groundExtPred = some (root, args, res) ∧
    ∃ rep, replayOne cfg P cert = some rep ∧ rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundObjExtCoreWithAsserts at h
  cases hrep : replayOne cfg P cert with
  | none => simp [hrep] at h
  | some rep =>
    simp only [hrep] at h
    cases hda : rep.checkDefAsserts rd witness? with
    | error e => simp [hda] at h
    | ok u =>
      cases u
      simp only [hda] at h
      exact ⟨by unfold verifySoundObjExtCore; simp only [hrep]; exact h, rep, rfl, hda⟩

/-! ## Root checks on the reference-counted front -/

/-- Check a root at index `r` and `arity` on the reference-counted front for plain
executable result types (`Nat` or enumeration, checked against the RC front's
actual `treeViewOf` rather than the immortal `viewOf`). -/
def rcPlainRootOk (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert) (r arity : Nat) : Bool :=
  SrcShape.natRootOk f.src sc r arity || SrcShape.rcEnumRootOk f sc r arity

/-! ## Route-uniform progress & W3 discharge helpers (`NeverWrong` and `NeverStuck`) -/

/-- `NeverWrong` at root 0 on an immortal/zero-RC front from `certOk` + `frontRootsOk`. -/
theorem front_neverWrong_of_rootsOk {f : Recheck.Front} {sc : SrcShape.Cert}
    (hc : SrcShape.certOk f.src sc = true) {ns : List Nat}
    (hr : SrcShape.frontRootsOk f sc 0 [ns.length] = true) :
    Progress.NeverWrong f.source (0, ns) := by
  have hn := SrcShape.frontRootsOk_get [ns.length] 0 hr 0 ns.length rfl
  rw [Nat.zero_add] at hn
  unfold SrcShape.rootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact SrcShape.neverWrong_of_check hc ns hn
  · exact SrcShape.neverWrong_of_enumRoot hc ns hn

/-- `NeverStuck` at root 0 on an immortal/zero-RC front from `certOkT` + `frontRootsOk`. -/
theorem front_neverStuck_of_rootsOk {f : Recheck.Front} {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT f.src sc = true) {ns : List Nat}
    (hr : SrcShape.frontRootsOk f sc 0 [ns.length] = true) :
    Progress.NeverStuck f.source (0, ns) := by
  have hn := SrcShape.frontRootsOk_get [ns.length] 0 hr 0 ns.length rfl
  rw [Nat.zero_add] at hn
  unfold SrcShape.rootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact SrcShape.neverStuck_of_checkT_nat hc ns hn
  · exact SrcShape.neverStuck_of_checkT_enum hc ns hn

/-- `NeverWrong` at root 0 on a plain-RC front from `certOk` + `rcPlainRootOk`. -/
theorem rcFront_neverWrong_of_plainRootOk {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert}
    (hc : SrcShape.certOk f.src sc = true) {ns : List Nat}
    (hr : rcPlainRootOk f sc 0 ns.length = true) :
    Progress.NeverWrong f.source (0, ns) := by
  unfold rcPlainRootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.rc_neverWrong_of_check hc ns hn
  · exact SrcShape.rc_neverWrong_of_enumRoot hc ns hn

/-- `NeverStuck` at root 0 on a plain-RC front from `certOkT` + `rcPlainRootOk`. -/
theorem rcFront_neverStuck_of_plainRootOk {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT f.src sc = true) {ns : List Nat}
    (hr : rcPlainRootOk f sc 0 ns.length = true) :
    Progress.NeverStuck f.source (0, ns) := by
  unfold rcPlainRootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.rc_neverStuck_of_checkT_nat hc ns hn
  · exact SrcShape.rc_neverStuck_of_checkT_enum hc ns hn

/-- Generic value soundness + zero-stuck discharge from `Sem.RefinesOn` and `NeverStuck`. -/
theorem refines_sound_of_neverStuck {Dm : Nat × List Nat → Prop}
    {s : Sem.Viewed Lam.Erase.Proof.CheckedProgram} {obj : X86.Linked}
    (href : Sem.RefinesOn Dm s obj) {i : Nat × List Nat} (hi : Dm i)
    (hns : Progress.NeverStuck s i) :
    (∀ k w, Sem.Lang.run obj i k = .ok w →
      ∃ k' v, Sem.Lang.run s.prog i k' = .ok v ∧ s.view i.1 (Sem.Lang.obs v) = some w) ∧
    (∀ k, Sem.Lang.run obj i k ≠ .stuck) := by
  refine ⟨fun k w hw => ?_, Progress.not_stuck_of_refinesOn href hi hns⟩
  rcases href.backward hi hw with ⟨k', o, ho, hobs⟩ | ⟨k', hst⟩
  · obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok ho
    have hEq : o = w := hobs
    exact ⟨k', v, hv, hview.trans (congrArg some hEq)⟩
  · exact absurd hst (hns k')

/-- `Recheck.OptReplay.runOpt_sound` under `NeverWrong` (zero `GoesWrong` escape). -/
theorem opt_sound_of_neverWrong {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat)
    (hi : a.front.Covered c.base i) (hp : Progress.NeverWrong a.front.source i) :
    (∀ k w, Sem.Lang.run (a.linked D) i k = .ok w →
      ∃ k' v, Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Sem.Lang.obs v) = some w) ∧
    (∀ k, ¬ (Sem.Lang.run (a.linked D) i k).GoesWrong) := by
  have hs := Recheck.OptReplay.runOpt_sound h D hD i hi
  have hn : ¬ a.front.GoesWrong i := Progress.not_goesWrong_iff.2 hp
  refine ⟨fun k w hw => ?_, hs.2.1 hn⟩
  rcases hs.1 k w hw with h' | h'
  · exact h'
  · exact absurd h' hn

/-- `Recheck.OptReplay.runOpt_rc_sound` under `NeverWrong` (zero `GoesWrong` escape). -/
theorem rcOpt_sound_of_neverWrong {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat)
    (hi : a.front.Covered c.rc i) (hp : Progress.NeverWrong a.front.source i) :
    (∀ k w, Sem.Lang.run (a.linked D) i k = .ok w →
      ∃ k' v, Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Sem.Lang.obs v) = some w) ∧
    (∀ k, ¬ (Sem.Lang.run (a.linked D) i k).GoesWrong) := by
  have hs := Recheck.OptReplay.runOpt_rc_sound h D hD i hi
  have hn : ¬ a.front.GoesWrong i := Progress.rc_not_goesWrong_iff.2 hp
  refine ⟨fun k w hw => ?_, hs.2.1 hn⟩
  rcases hs.1 k w hw with h' | h'
  · exact h'
  · exact absurd h' hn

/-- **Anti-downgrade soundness of `verify-exe`'s verifier** (`Exe.Cert.verifyExeBytesCertified`,
a wrapper over `Check.run`): whenever it accepts `exeBytes` at `minLevel` (with `noTrap`),
1. the trailer records parameters `p` (`Check.trailerParams`), at the base ISA tier, and
   `Check.run p` accepted the file with the same result;
2. the reported level and route are the recorded ones, and the level is at least `minLevel`;
   under `noTrap` the recorded route is not trap-allowing;
3. at the replay-only level, `minLevel` is replay-only and `verifyExeBytesAny` accepted;
4. at the shaped level, the file is not a standard-input one and the shaped verifier of the
   recorded route (`verifyExeBytesShapedT` or `verifyExeBytesShaped`) accepted, checking the
   shape certificate the trailer ships;
5. at the grounded level, the grounded verifier of the recorded kind and route
   (`verifyExeBytesGroundedBytes`, `…GroundedT` or `verifyExeBytesGrounded`) accepted.
No case runs a shape producer. Stated at any kernel `limits`. -/
theorem verifyExeBytesCertified_sound_at {minLevel : X86.Exe.Cert.CertLevel}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {bigNatTrust : Exe.Cert.BigNatTrust} {noTrap : Bool} {c : Exe.Cert.VerifiedExeCertified}
    {limits : Ix.Kernel.Admission.Limits}
    (h : Exe.Cert.verifyExeBytesCertified minLevel exeBytes extEnv? extEq?
      limits bigNatTrust noTrap = .ok c) :
    ∃ p : Check.Params, Check.trailerParams exeBytes = .ok p ∧ p.isa = .base ∧
      Check.run p exeBytes extEnv? extEq? limits bigNatTrust = .ok c ∧
      Exe.Cert.trailerCertLevel exeBytes = .ok p.level ∧
      c.enforcedLevel = p.level ∧ c.trapAllowed = p.trapAllowed ∧
      minLevel.rank ≤ c.enforcedLevel.rank ∧ (noTrap = true → c.trapAllowed = false) ∧
      (p.level = .replayOnly → minLevel = .replayOnly ∧
        Exe.Cert.verifyExeBytesAny exeBytes extEnv? extEq? limits bigNatTrust = .ok c.verified) ∧
      (p.level = .shaped → p.exeKind ≠ .bytes ∧
        ∃ vs : Exe.Cert.VerifiedExeShaped, vs.verified = c.verified ∧
          (p.trapAllowed = true →
            Exe.Cert.verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs) ∧
          (p.trapAllowed = false →
            Exe.Cert.verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs)) ∧
      (p.level = .grounded →
        ∃ vg : Exe.Cert.VerifiedExeGrounded, vg.verified = c.verified ∧
          (p.exeKind = .bytes →
            Exe.Cert.verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) ∧
          (p.exeKind ≠ .bytes → p.trapAllowed = true →
            Exe.Cert.verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg) ∧
          (p.trapAllowed = false →
            Exe.Cert.verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg)) := by
  obtain ⟨p, hp, hmin, hnt, hrun⟩ := Exe.Cert.verifyExeBytesCertified_run h
  obtain ⟨hl, -, -⟩ := Exe.Cert.trailerParams_spec hp
  obtain ⟨he, htr⟩ := Check.run_enforced hrun
  have hisa := (Check.run_params hrun).2.1
  refine ⟨p, hp, hisa, hrun, hl, he, htr, he ▸ hmin, htr ▸ hnt, ?_, ?_, ?_⟩
  · intro hlev
    obtain ⟨level, trap, kind, isa⟩ := p
    simp only at hlev
    subst hlev
    refine ⟨?_, (Check.run_replayOnly hrun).2⟩
    cases minLevel <;> simp_all [X86.Exe.Cert.CertLevel.rank]
  · intro hlev
    obtain ⟨level, trap, kind, isa⟩ := p
    simp only at hlev
    subst hlev
    obtain ⟨vs, hvs, -, -, hk, hT, hS⟩ := Check.run_shaped hrun
    exact ⟨hk, vs, hvs, hT, hS⟩
  · intro hlev
    obtain ⟨level, trap, kind, isa⟩ := p
    simp only at hlev
    subst hlev
    obtain ⟨vg, hvg, -, -, hB, hT, hS⟩ := Check.run_grounded hrun
    exact ⟨vg, hvg, hB, hT, hS⟩

/-- The `defaultLimits` instance of `verifyExeBytesCertified_sound_at`. -/
theorem verifyExeBytesCertified_sound {minLevel : X86.Exe.Cert.CertLevel}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {bigNatTrust : Exe.Cert.BigNatTrust} {noTrap : Bool} {c : Exe.Cert.VerifiedExeCertified}
    (h : Exe.Cert.verifyExeBytesCertified minLevel exeBytes extEnv? extEq?
      Src.KernelFront.defaultLimits bigNatTrust noTrap = .ok c) :
    ∃ p : Check.Params, Check.trailerParams exeBytes = .ok p ∧ p.isa = .base ∧
      Check.run p exeBytes extEnv? extEq? Src.KernelFront.defaultLimits bigNatTrust = .ok c ∧
      Exe.Cert.trailerCertLevel exeBytes = .ok p.level ∧
      c.enforcedLevel = p.level ∧ c.trapAllowed = p.trapAllowed ∧
      minLevel.rank ≤ c.enforcedLevel.rank ∧ (noTrap = true → c.trapAllowed = false) ∧
      (p.level = .replayOnly → minLevel = .replayOnly ∧
        Exe.Cert.verifyExeBytesAny exeBytes extEnv? extEq? Src.KernelFront.defaultLimits
          bigNatTrust = .ok c.verified) ∧
      (p.level = .shaped → p.exeKind ≠ .bytes ∧
        ∃ vs : Exe.Cert.VerifiedExeShaped, vs.verified = c.verified ∧
          (p.trapAllowed = true → Exe.Cert.verifyExeBytesShapedT exeBytes extEnv? extEq?
            Src.KernelFront.defaultLimits = .ok vs) ∧
          (p.trapAllowed = false → Exe.Cert.verifyExeBytesShaped exeBytes extEnv? extEq?
            Src.KernelFront.defaultLimits = .ok vs)) ∧
      (p.level = .grounded →
        ∃ vg : Exe.Cert.VerifiedExeGrounded, vg.verified = c.verified ∧
          (p.exeKind = .bytes → Exe.Cert.verifyExeBytesGroundedBytes exeBytes extEnv? extEq?
            Src.KernelFront.defaultLimits = .ok vg) ∧
          (p.exeKind ≠ .bytes → p.trapAllowed = true →
            Exe.Cert.verifyExeBytesGroundedT exeBytes extEnv? extEq?
              Src.KernelFront.defaultLimits = .ok vg) ∧
          (p.trapAllowed = false → Exe.Cert.verifyExeBytesGrounded exeBytes extEnv? extEq?
            Src.KernelFront.defaultLimits = .ok vg)) :=
  verifyExeBytesCertified_sound_at h

end IxCC

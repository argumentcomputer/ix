import IxCC.Recheck.Rc.RawReplay
import IxCC.Recheck.Rc.RawOptReplay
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

/-- Single replay dispatching on `ZeroOrRcRawCert` (zero JSON, zero duplicate passes). The `--opt`
certificates (IxMP lane R, E6) replay through `OptReplay.runOpt` and the algebraic
`OptReplay.runOptRcRaw`: the certified `Lir.Opt.run` pipeline, then the certificate's optimised
program checked by the proved validator (`checkOptCert`). -/
def replayOne (cfg : Recheck.Config) (P : Src.Program) : ZeroOrRcRawCert → Option Replayed
  | .zero c =>
    match Recheck.run cfg P c with
    | .ok a => some (.zero c a)
    | .error _ => none
  | .plainRc c =>
    match Recheck.RcReplay.runRawFull cfg P c with
    | .ok full => some (.plainRc c full)
    | .error _ => none
  | .opt c =>
    match Recheck.OptReplay.runOpt cfg P c with
    | .ok a => some (.opt c a)
    | .error _ => none
  | .rcOpt c =>
    match Recheck.OptReplay.runOptRcRaw cfg P c with
    | .ok a => some (.rcOpt c a)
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

/-- Exact specification of `replayOne` in the immortal / zero-RC `--opt` case (IxMP lane R, E6). -/
theorem replayOne_opt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {rep : Replayed}
    (h : replayOne cfg P (.opt c) = some rep) :
    ∃ a, Recheck.OptReplay.runOpt cfg P c = .ok a ∧ rep = .opt c a := by
  unfold replayOne at h
  cases hrun : Recheck.OptReplay.runOpt cfg P c with
  | error e => simp [hrun] at h
  | ok a =>
    simp only [hrun, Option.some.injEq] at h
    exact ⟨a, rfl, h.symm⟩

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
    simp only [hrun, Option.some.injEq] at h
    exact ⟨a, rfl, Recheck.OptReplay.runOptRcRaw_to_runOptRc hrun, h.symm⟩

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

end IxCC

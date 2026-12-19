import IxCCCorrect.Ep1Bridge
import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.CellsGroundedBytesSound

/-!
# Route D on the shipped stdin ELF

The external binary closure fixes the reading of the bytes actually consumed by the
grounded verifier. The separate theorem closure is pinned by a digest of all its bytes.
The caller must choose a theorem address whose conclusion has the intended meaning.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open IxCC.X86.Exe.Process
open Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Grounding (KEnv KKey KExpr)

universe w

/-- Independent consumer inputs. The theorem digest covers the complete anonymous envelope. -/
structure Pins where
  target : Ixon.Address
  env : Ixon.Address
  theoremDigest : Ixon.Address
  spec : Ixon.Address

/-- Keys resolved through the actual byte ABI. -/
structure Witness where
  role : Ixon.Address
  bytes : BytesAddrs
  aF : Ixon.Address
  aT : Ixon.Address
  bk : BytesKeys

/-- The stored implication and its two kernel readings. -/
structure Inputs where
  r : EnvReading
  t : EnvReading
  argK : KKey
  fK : KKey
  specK : KKey
  cv : ConstantVal .anon
  pf : KExpr
  m₁ : BinderMeta
  m₂ : BinderMeta
  body : KExpr

/-- Discovery is untrusted. The check below revalidates all fields. -/
private def discover (vg : Exe.Cert.VerifiedExeGrounded) (r t : EnvReading) : Option Witness := do
  let role ← vg.verified.claim.roleTable
  let .stdinBytes bytes := vg.abi.convention | none
  let .enum [aF, aT] := vg.abi.result | none
  let baMk ← r.keyAt bytes.byteArrayMk
  let arrMk ← r.keyAt bytes.arrayMk
  let listNil ← r.keyAt bytes.listNil
  let listCons ← r.keyAt bytes.listCons
  let u8Ind ← r.keyAt bytes.uint8
  let u8OfNat ← r.keyAt bytes.uint8OfNat
  let ba ← t.kenv.find? baMk
  let arr ← t.kenv.find? arrMk
  let .forallE (.app (.const arrInd _) _) (.const baInd _) _ := ba.toConstantVal.type | none
  let .forallE _ (.forallE (.app (.const listInd _) _) _ _) _ := arr.toConstantVal.type | none
  let bk := { baInd, baMk, arrInd, arrMk, listInd, listNil, listCons, u8Ind, u8OfNat : BytesKeys }
  pure { role, bytes, aF, aT, bk }

/-- Exact implication to apply. The output is the body under the two binders. -/
def Inputs.statement (d : Inputs) : KExpr :=
  .forallE (.const d.argK [])
    (.forallE (.app (.app (.app (.const eqName [.succ .zero]) (.const boolName []))
      (.app (.const d.fK []) (.bvar 0))) (.const boolTrueName [])) d.body d.m₂) d.m₁

/-- Indexed forms of the Route D checks. Each closure is indexed once. -/
private def resolves (fe : FEnv .anon) (c : ConstantInfo .anon) : Bool :=
  Cached.constsResolveFC fe c.toConstantVal.type &&
    match c with
    | .defnInfo _ v _ => Cached.constsResolveFC fe v
    | .recInfo _ _ _ rules => rules.all fun r => Cached.constsResolveFC fe r.rhs
    | .projInfo tbl => (fe.find? tbl.ctor).isSome && tbl.bodies.all (Cached.constsResolveFC fe)
    | _ => true

private theorem resolves_eq (env : KEnv) :
    resolves (mkFEnv env) = Closure.constResolvesB env := by
  have heq : Cached.constsResolveFC (mkFEnv env) = fun e => e.constsResolve env :=
    funext (fun e => Closure.constsResolveFC_canon rfl e)
  funext c
  cases c <;> simp only [resolves, heq, mkFEnv_find?, Closure.constResolvesB]

def indexedSubReadingB (r t : EnvReading) : Bool :=
  let small := mkFEnv r.kenv
  let big := mkFEnv t.kenv
  decide ((r.kenv.consts.map (·.name)).Nodup) &&
    r.kenv.consts.all (fun c => (big.find? c.name).map stripHint == some (stripHint c)) &&
    r.kenv.consts.all (fun c =>
      big.find? (projTableName c.name) == small.find? (projTableName c.name)) &&
    r.kenv.consts.all (resolves small) &&
    baseKeys.all (fun n => (small.find? n).isSome)

theorem indexedSubReadingB_eq (r t : EnvReading) :
    indexedSubReadingB r t = subReadingB r t := by
  simp only [indexedSubReadingB, mkFEnv_find?, resolves_eq, subReadingB]

/-- The theorem envelope may be much larger than the executable closure. Bound it
independently, and still run IxCK preflight with the same theorem limits. -/
def decodeTheorem (limits : Admission.Limits) (bytes : ByteArray) :=
  Ixon.V3.decodeAnonymousEnv bytes limits.maxTotalBytes (max limits.maxRecords limits.maxBlobs)
    limits.maxRecordBytes

private theorem ok_of_some {α ε : Type} {x : Except ε α} {a : α}
    (h : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]


private def readStatement (pins : Pins) (r t : EnvReading) : Option Inputs := do
  let fK ← r.keyAt pins.target
  let specK ← t.keyAt pins.spec
  let .thmInfo cv pf ← t.kenv.find? specK | none
  let .forallE (.const argK []) (.forallE _ body m₂) m₁ := cv.type | none
  pure { r, t, argK, fK, specK, cv, pf, m₁, m₂, body }

private def matchesStatement (pins : Pins) (r t : EnvReading) (i : Inputs) : Bool :=
  decide (r.keyAt pins.target = some i.fK) &&
  (r.kenv.find? i.fK).isSome &&
  (r.kenv.find? boolTrueName).isSome &&
  indexedSubReadingB r t &&
  verifierRecordsB t.kenv boolName boolTrueName i.fK (.succ .zero) &&
  decide (t.keyAt pins.spec = some i.specK) &&
  (t.kenv.find? i.specK == some (.thmInfo i.cv i.pf)) &&
  decide (i.cv.type = i.statement)

/-- Validate the two pinned environments separately from the machine-code check.
The type of the theorem argument is linked to the actual ABI by `verify`. -/
def verifyClosures (pins : Pins) (bin thm : ByteArray)
    (limits theoremLimits : Admission.Limits) : Option Inputs := do
  guard (Ixon.Address.blake3Pure thm = pins.theoremDigest)
  let env ← (Recheck.decodeEnvAt bin limits).toOption
  guard (env.root = pins.env)
  let r ← (readEnv env limits).toOption
  let envT ← (decodeTheorem theoremLimits thm).toOption
  let acc ← (Src.KernelFront.accept envT theoremLimits).toOption
  let t := EnvReading.ofAccepted acc
  let i ← readStatement pins r t
  guard (matchesStatement pins r t i)
  pure { i with r, t }

theorem verifyClosures_sound {pins : Pins} {bin thm : ByteArray}
    {limits theoremLimits : Admission.Limits} {i : Inputs}
    (h : verifyClosures pins bin thm limits theoremLimits = some i) :
    Ixon.Address.blake3Pure thm = pins.theoremDigest ∧
    (∃ env, Recheck.decodeEnvAt bin limits = .ok env ∧ env.root = pins.env ∧
      readEnv env limits = .ok i.r) ∧
    (∃ env acc, decodeTheorem theoremLimits thm = .ok env ∧
      Src.KernelFront.accept env theoremLimits = .ok acc ∧ i.t = EnvReading.ofAccepted acc) ∧
    i.r.keyAt pins.target = some i.fK ∧ Closure.HeldIn i.r.kenv i.fK ∧
    Closure.HeldIn i.r.kenv boolTrueName ∧ SubReading i.r i.t ∧
    VerifierRecords i.t.kenv boolName boolTrueName i.fK (.succ .zero) ∧
    i.t.keyAt pins.spec = some i.specK ∧
    i.t.kenv.find? i.specK = some (.thmInfo i.cv i.pf) ∧
    i.cv.type = i.statement ∧ HasModel.{w} i.t.kenv := by
  simp only [verifyClosures, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, guard] at h
  obtain ⟨_, hp, env, hd, _, he, r, hr, envT, hdT, acc, ha, d, _, _, hc, rfl⟩ := h
  split at hp
  case isFalse => cases hp
  rename_i hpin
  split at he
  case isFalse => cases he
  rename_i henv
  split at hc
  case isFalse => cases hc
  rename_i checks
  simp only [matchesStatement, indexedSubReadingB_eq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, and_assoc] at checks
  obtain ⟨hf, hf', ht', hsub, hrec, hs, hT, hty⟩ := checks
  exact ⟨hpin, ⟨env, ok_of_some hd, henv, ok_of_some hr⟩,
    ⟨envT, acc, ok_of_some hdT, ok_of_some ha, rfl⟩, hf, Closure.heldIn_of_find hf',
    Closure.heldIn_of_find ht', subReading_of_B hsub, verifierRecords_of_B hrec,
    hs, hT, hty, accepted_hasModel.{w} acc⟩

private def check (pins : Pins) (vg : Exe.Cert.VerifiedExeGrounded) (i : Inputs)
    (d : Witness) : Bool :=
  decide (vg.verified.certLevel = .grounded) &&
  decide (vg.verified.claim.target = pins.target) &&
  decide (vg.verified.claim.env = pins.env) &&
  decide (vg.verified.claim.roleTable = some d.role) &&
  decide (vg.abi.convention = .stdinBytes d.bytes) &&
  decide (vg.abi.result = .enum [d.aF, d.aT]) &&
  decide (i.r.keyAt d.aF = some boolFalseName) &&
  decide (i.r.keyAt d.aT = some boolTrueName) &&
  bytesHeldB d.bytes i.r &&
  bytesKeysStoredB i.t.kenv d.bk &&
  bytesKeysMatchB d.bytes i.r.keyAt d.bk &&
  decide (i.argK = d.bk.baInd)

/-- Result of checking an ELF, its committed closure and the pinned theorem closure. -/
structure Checked extends Inputs where
  vg : Exe.Cert.VerifiedExeGrounded
  d : Witness

/-- Run the shipped verifier and IxCK and decide the remaining Route D premises. -/
def verify (pins : Pins) (exe bin thm : ByteArray) (eqs : Option ByteArray)
    (limits theoremLimits : Admission.Limits) : Option Checked := do
  let vg ← (Exe.Cert.verifyExeBytesGroundedBytes exe (some bin) eqs limits).toOption
  let i ← verifyClosures pins bin thm limits theoremLimits
  let d ← discover vg i.r i.t
  guard (check pins vg i d)
  pure ⟨i, vg, d⟩

/-- The single success equation fixes the actual file, the target and environment, and
the theorem applied at the literal of the standard input consumed by the trace. -/
theorem verify_sound {pins : Pins} {exe bin thm : ByteArray} {eqs : Option ByteArray}
    {limits theoremLimits : Admission.Limits} {out : Checked}
    (h : verify pins exe bin thm eqs limits theoremLimits = some out) :
    let claim := shippedStdinClaim out.vg out.d.role limits
    Ixon.Address.blake3Pure thm = pins.theoremDigest ∧
    claim.target = pins.target ∧ claim.env = pins.env ∧
    (∃ env acc, decodeTheorem theoremLimits thm = .ok env ∧
      Src.KernelFront.accept env theoremLimits = .ok acc ∧ out.t = EnvReading.ofAccepted acc) ∧
    out.t.keyAt pins.spec = some out.specK ∧
    out.t.kenv.find? out.specK = some (.thmInfo out.cv out.pf) ∧
    out.cv.type = out.statement ∧ out.argK = out.d.bk.baInd ∧
    ReadsClaim claim bin out.r ∧ LayoutIs claim exe ∧ Tier2 claim exe ∧
    HasModel.{w} out.t.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ → ∀ σ, FileTrace exe s₀ σ →
      exitStatus σ = some 0 → stdout σ = [35, 49, 10] →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm out.d.bytes out.r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V out.t.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval out.t.kenv φ ρ arg X ∧
            Denotes N.cval out.t.kenv φ (push pt (push X ρ)) out.body S ∧ z ∈ˢ S := by
  simp only [verify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, guard] at h
  obtain ⟨vg, hv, i, hi, d, _, _, hc, rfl⟩ := h
  split at hc
  case isFalse => cases hc
  rename_i checks
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checks
  obtain ⟨_, htarget, henv, hrole, hconv, hres, _, ht, hbytes, hst, hm, harg⟩ := checks
  obtain ⟨hpin, ⟨env, hd, _, hr⟩, hacc, hf, hheldF, hheldT, hsub, hrec,
    hspec, hT, hty, hmodel⟩ := verifyClosures_sound.{w} hi
  obtain ⟨bin', bytes, r', hb, hconv', hread, hlay, h1, h2⟩ :=
    correctGroundedShippedStdin_reading.{w} (ok_of_some hv) hrole
  have heq := hb bin rfl
  subst bin'
  have hbytesEq := Convention.stdinBytes.inj (hconv'.symm.trans hconv)
  subst bytes
  have hreadCopy := hread
  obtain ⟨env', hd', _, _, hr'⟩ := hreadCopy
  have henvEq := Except.ok.inj (hd'.symm.trans hd)
  subst env'
  have hrEq := Except.ok.inj (hr'.symm.trans hr)
  subst r'
  refine ⟨hpin, htarget, henv, hacc, hspec, hT, hty, harg, hread, hlay, h2, ?_⟩
  rw [← htarget] at hf
  unfold Inputs.statement at hty
  rw [harg] at hty
  have hbridge := endToEnd_bytes_of.{w} h1 hread hres hsub hmodel hf ht hheldF hheldT
    (bytesHeld_of_B hbytes) hrec (List.mem_of_find?_eq_some hT) hty
    (bytesArg_of_stored.{w} hst hm)
  refine ⟨hbridge.1, fun args ha s hl σ hσ hex hout =>
    hbridge.2 args ha s hl σ hσ hex (hout.trans ?_)⟩
  change [35, 49, 10] = vg.abi.render (.node 1 [])
  simp only [Abi.render, Abi.resultKind, hres]
  rfl

/-! ## Mode `0x03` Counted-Cells `--stdin` Route D Verifier & Unified Entry Point -/

/-- Untrusted discovery for a Mode `0x03` counted-cells `--stdin` artifact (`checkCells`
revalidates every field). -/
private def discoverCells (vg : Exe.Cert.VerifiedCellsExeGroundedBytes) (r t : EnvReading) :
    Option Witness := do
  let role ← vg.claim.roleTable
  let .stdinBytes bytes := vg.abi.convention | none
  let .enum [aF, aT] := vg.abi.result | none
  let baMk ← r.keyAt bytes.byteArrayMk
  let arrMk ← r.keyAt bytes.arrayMk
  let listNil ← r.keyAt bytes.listNil
  let listCons ← r.keyAt bytes.listCons
  let u8Ind ← r.keyAt bytes.uint8
  let u8OfNat ← r.keyAt bytes.uint8OfNat
  let ba ← t.kenv.find? baMk
  let arr ← t.kenv.find? arrMk
  let .forallE (.app (.const arrInd _) _) (.const baInd _) _ := ba.toConstantVal.type | none
  let .forallE _ (.forallE (.app (.const listInd _) _) _ _) _ := arr.toConstantVal.type | none
  let bk := { baInd, baMk, arrInd, arrMk, listInd, listNil, listCons, u8Ind, u8OfNat : BytesKeys }
  pure { role, bytes, aF, aT, bk }

private def checkCells (pins : Pins) (vg : Exe.Cert.VerifiedCellsExeGroundedBytes) (i : Inputs)
    (d : Witness) : Bool :=
  decide (vg.claim.target = pins.target) &&
  decide (vg.claim.env = pins.env) &&
  decide (vg.claim.roleTable = some d.role) &&
  decide (vg.abi.convention = .stdinBytes d.bytes) &&
  decide (vg.abi.result = .enum [d.aF, d.aT]) &&
  decide (i.r.keyAt d.aF = some boolFalseName) &&
  decide (i.r.keyAt d.aT = some boolTrueName) &&
  bytesHeldB d.bytes i.r &&
  bytesKeysStoredB i.t.kenv d.bk &&
  bytesKeysMatchB d.bytes i.r.keyAt d.bk &&
  decide (i.argK = d.bk.baInd)

/-- Result of checking a Mode `0x03` counted-cells stdin ELF, its committed closure, and the
pinned theorem closure. -/
structure CheckedCells extends Inputs where
  vg : Exe.Cert.VerifiedCellsExeGroundedBytes
  d : Witness

/-- Run the Mode `0x03` counted-cells stdin verifier and IxCK and decide all Route D premises. -/
def verifyCells (pins : Pins) (exe bin thm : ByteArray) (eqs : Option ByteArray)
    (limits theoremLimits : Admission.Limits)
    (ll : Rt.Rc.Array.ListLayout := {}) : Option CheckedCells := do
  let vg ← (Exe.Cert.verifyCellsExeBytesGroundedBytes exe (some bin) eqs limits ll).toOption
  let i ← verifyClosures pins bin thm limits theoremLimits
  let d ← discoverCells vg i.r i.t
  guard (checkCells pins vg i d)
  pure ⟨i, vg, d⟩

/-- **Route D soundness for Mode `0x03` counted-cells `--stdin` executables**: identical
end-to-end theorem conclusion to `verify_sound`, transferring exit `0` + `#1\n` on the shipped
Mode `0x03` ELF directly to the pinned theorem's conclusion on the consumed stdin bytes. -/
theorem verifyCells_sound (V₀ : Type w) [SetTheory V₀] {pins : Pins} {exe bin thm : ByteArray}
    {eqs : Option ByteArray} {limits theoremLimits : Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {out : CheckedCells}
    (h : verifyCells pins exe bin thm eqs limits theoremLimits ll = some out) :
    let claim := cellsGroundedStdinClaim out.vg out.d.role limits
    Ixon.Address.blake3Pure thm = pins.theoremDigest ∧
    claim.target = pins.target ∧ claim.env = pins.env ∧
    (∃ env acc, decodeTheorem theoremLimits thm = .ok env ∧
      Src.KernelFront.accept env theoremLimits = .ok acc ∧ out.t = EnvReading.ofAccepted acc) ∧
    out.t.keyAt pins.spec = some out.specK ∧
    out.t.kenv.find? out.specK = some (.thmInfo out.cv out.pf) ∧
    out.cv.type = out.statement ∧ out.argK = out.d.bk.baInd ∧
    ReadsClaim claim bin out.r ∧ LayoutIs claim exe ∧ Tier2 claim exe ∧
    HasModel.{w} out.t.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ → ∀ σ, FileTrace exe s₀ σ →
      exitStatus σ = some 0 → stdout σ = [35, 49, 10] →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm out.d.bytes out.r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V out.t.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval out.t.kenv φ ρ arg X ∧
            Denotes N.cval out.t.kenv φ (push pt (push X ρ)) out.body S ∧ z ∈ˢ S := by
  simp only [verifyCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, guard] at h
  obtain ⟨vg, hv, i, hi, d, _, _, hc, rfl⟩ := h
  split at hc
  case isFalse => cases hc
  rename_i checks
  simp only [checkCells, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checks
  obtain ⟨htarget, henv, hrole, hconv, hres, _, ht, hbytes, hst, hm, harg⟩ := checks
  obtain ⟨hpin, ⟨env, hd, _, hr⟩, hacc, hf, hheldF, hheldT, hsub, hrec,
    hspec, hT, hty, hmodel⟩ := verifyClosures_sound.{w} hi
  obtain ⟨bin', bytes, r', hb, hconv', hread, hlay, h1, h2⟩ :=
    correctCellsGroundedShippedStdin_reading V₀ (ok_of_some hv) hrole
  have heq := hb bin rfl
  subst bin'
  have hbytesEq := Convention.stdinBytes.inj (hconv'.symm.trans hconv)
  subst bytes
  have hreadCopy := hread
  obtain ⟨env', hd', _, _, hr'⟩ := hreadCopy
  have henvEq := Except.ok.inj (hd'.symm.trans hd)
  subst env'
  have hrEq := Except.ok.inj (hr'.symm.trans hr)
  subst r'
  refine ⟨hpin, htarget, henv, hacc, hspec, hT, hty, harg, hread, hlay, h2, ?_⟩
  rw [← htarget] at hf
  unfold Inputs.statement at hty
  rw [harg] at hty
  have hbridge := endToEnd_bytes_of.{w} h1 hread hres hsub hmodel hf ht hheldF hheldT
    (bytesHeld_of_B hbytes) hrec (List.mem_of_find?_eq_some hT) hty
    (bytesArg_of_stored.{w} hst hm)
  refine ⟨hbridge.1, fun args ha s hl σ hσ hex hout =>
    hbridge.2 args ha s hl σ hσ hex (hout.trans ?_)⟩
  change [35, 49, 10] = vg.abi.render (.node 1 [])
  simp only [Abi.render, Abi.resultKind, hres]
  rfl

/-- Unified Route D result covering BOTH legacy Mode `0x01`/`0x02` (`Checked`) and unified
Mode `0x03` counted-cells (`CheckedCells`) stdin ELFs. -/
inductive CheckedUnified where
  | legacy (c : Checked)
  | cells (c : CheckedCells)

/-- Underlying Route D `Inputs` of a `CheckedUnified` witness. -/
def CheckedUnified.inputs : CheckedUnified → Inputs
  | .legacy c => c.toInputs
  | .cells c => c.toInputs

/-- Underlying byte-ABI `Witness` of a `CheckedUnified` witness. -/
def CheckedUnified.d : CheckedUnified → Witness
  | .legacy c => c.d
  | .cells c => c.d

/-- Public `Claim` verified by a `CheckedUnified` witness. -/
def CheckedUnified.claim (out : CheckedUnified) (limits : Admission.Limits) : Claim :=
  match out with
  | .legacy c => shippedStdinClaim c.vg c.d.role limits
  | .cells c => cellsGroundedStdinClaim c.vg c.d.role limits

/-- **Unified Route D verifier** covering all shipped `.ix.cert` stdin ELF modes: dispatches
Mode `0x03` (`modeCellsGrounded`) executables to `verifyCells`, and Mode `0x01`/`0x02`
executables to `verify`. -/
def verifyUnified (pins : Pins) (exe bin thm : ByteArray) (eqs : Option ByteArray)
    (limits theoremLimits : Admission.Limits)
    (ll : Rt.Rc.Array.ListLayout := {}) : Option CheckedUnified :=
  match Exe.Cert.peekCellsGroundedPayload? exe with
  | some _ => (verifyCells pins exe bin thm eqs limits theoremLimits ll).map .cells
  | none => (verify pins exe bin thm eqs limits theoremLimits).map .legacy

/-- **Unified Route D soundness theorem** covering Mode `0x01`, Mode `0x02`, and Mode `0x03`
shipped stdin ELFs under one conclusion. -/
theorem verifyUnified_sound (V₀ : Type w) [SetTheory V₀] {pins : Pins} {exe bin thm : ByteArray}
    {eqs : Option ByteArray} {limits theoremLimits : Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {out : CheckedUnified}
    (h : verifyUnified pins exe bin thm eqs limits theoremLimits ll = some out) :
    let claim := out.claim limits
    let i := out.inputs
    let d := out.d
    Ixon.Address.blake3Pure thm = pins.theoremDigest ∧
    claim.target = pins.target ∧ claim.env = pins.env ∧
    (∃ env acc, decodeTheorem theoremLimits thm = .ok env ∧
      Src.KernelFront.accept env theoremLimits = .ok acc ∧ i.t = EnvReading.ofAccepted acc) ∧
    i.t.keyAt pins.spec = some i.specK ∧
    i.t.kenv.find? i.specK = some (.thmInfo i.cv i.pf) ∧
    i.cv.type = i.statement ∧ i.argK = d.bk.baInd ∧
    ReadsClaim claim bin i.r ∧ LayoutIs claim exe ∧ Tier2 claim exe ∧
    HasModel.{w} i.t.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ → ∀ σ, FileTrace exe s₀ σ →
      exitStatus σ = some 0 → stdout σ = [35, 49, 10] →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm d.bytes i.r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V i.t.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval i.t.kenv φ ρ arg X ∧
            Denotes N.cval i.t.kenv φ (push pt (push X ρ)) i.body S ∧ z ∈ˢ S := by
  unfold verifyUnified at h
  cases hpeek : Exe.Cert.peekCellsGroundedPayload? exe with
  | some p =>
    rw [hpeek] at h
    cases hv : verifyCells pins exe bin thm eqs limits theoremLimits ll with
    | none => rw [hv] at h; cases h
    | some c =>
      rw [hv] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact verifyCells_sound V₀ hv
  | none =>
    rw [hpeek] at h
    cases hv : verify pins exe bin thm eqs limits theoremLimits with
    | none => rw [hv] at h; cases h
    | some c =>
      rw [hv] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact verify_sound.{w} hv

end IxCC.Correct.Ep1Bridge

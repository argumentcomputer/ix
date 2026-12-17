import IxCCCorrect.Ep1Bridge.Shipped
import IxCCCorrect.CellsBytesSound

/-!
# Route D on the shipped counted-cells `--stdin` ELF (`Mode 0x03`)

Mirrors `IxCCCorrect.Ep1Bridge.Shipped` against `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`
and `IxCC.Correct.cellsBytesGrounded_shipped_sound_reading`. The external binary closure fixes the
kernel reading of the bytes consumed by the Mode `0x03` verifier, and the separate theorem closure
is pinned by its BLAKE3 digest.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge.Cells

open IxCC.X86.Exe.Process
open Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Grounding (KEnv KKey KExpr)
open IxCC.Correct.Ep1Bridge (Pins Witness Inputs decodeTheorem verifyClosures verifyClosures_sound
  endToEnd_bytes_of bytesHeld_of_B bytesArg_of_stored)

universe w

private theorem ok_of_some {α ε : Type} {x : Except ε α} {a : α}
    (h : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

private def discover (vg : Exe.Cert.VerifiedCellsBytesExeGrounded)
    (r t : EnvReading) : Option Witness := do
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

private def check (pins : Pins) (vg : Exe.Cert.VerifiedCellsBytesExeGrounded) (i : Inputs)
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

/-- Result of checking a Mode `0x03` `--stdin` counted-cells ELF, its committed closure, and the
pinned theorem closure. -/
structure Checked extends Inputs where
  vg : Exe.Cert.VerifiedCellsBytesExeGrounded
  d : Witness

/-- Run `verifyCellsExeBytesGroundedBytes` and IxCK and decide the remaining Route D premises. -/
def verify (pins : Pins) (exe bin thm : ByteArray) (eqs : Option ByteArray)
    (limits theoremLimits : Admission.Limits) : Option Checked := do
  let vg ← (Exe.Cert.verifyCellsExeBytesGroundedBytes exe (some bin) eqs limits).toOption
  let i ← verifyClosures pins bin thm limits theoremLimits
  let d ← discover vg i.r i.t
  guard (check pins vg i d)
  pure ⟨i, vg, d⟩

/-- End-to-end Route D soundness for a shipped Mode `0x03` `--stdin` counted-cells ELF. -/
theorem verify_sound (V₀ : Type w) [SetTheory V₀]
    {pins : Pins} {exe bin thm : ByteArray} {eqs : Option ByteArray}
    {limits theoremLimits : Admission.Limits} {out : Checked}
    (h : verify pins exe bin thm eqs limits theoremLimits = some out) :
    let claim := cellsBytesGroundedClaim out.vg out.d.role limits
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
  obtain ⟨htarget, henv, hrole, hconv, hres, _, ht, hbytes, hst, hm, harg⟩ := checks
  obtain ⟨hpin, ⟨env, hd, _, hr⟩, hacc, hf, hheldF, hheldT, hsub, hrec,
    hspec, hT, hty, hmodel⟩ := verifyClosures_sound.{w} hi
  obtain ⟨bin', bytes, r', hb, hconv', hread, hlay, h1, h2⟩ :=
    cellsBytesGrounded_shipped_sound_reading.{w} V₀ (ok_of_some hv) hrole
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

/-- info: 'IxCC.Correct.Ep1Bridge.Cells.verify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.Cells.verify_sound

end IxCC.Correct.Ep1Bridge.Cells

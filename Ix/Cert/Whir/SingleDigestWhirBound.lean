import Ix.Cert.Whir.SingleDigestWhirAir

/-! # One recorded execution of the bound AIR and WHIR callbacks

Both wrappers run the AIR verifier first. Each opening verifier gets
the evaluation point, targets and mask returned by that same AIR run.
All the original layout, root and configuration guards remain in place.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

open Cryptix.CertiWHIR.Hop4Air
open Ix.Cert.Whir.BoundVerifier

def plainCost (p : WhirParams) := airCost p + transparentCost p

def hidingCost (p : WhirParams) := airZkCost p + weightedCost p

def boundPlainProgram (cfg : WhirVerConfig) (p : WhirParams)
    (vk cl h3 : Digest64) (body : ByteArray) (h4a : Option Digest64) :
    Program (plainCost p) (fun G =>
      verifyBoundHop4TransparentForWhirVerWith (whir G) cfg p vk cl h3 body h4a) := by
  unfold verifyBoundHop4TransparentForWhirVerWith plainCost
  apply Program.map (g := Option.isSome)
  apply Program.guard
  apply Program.read
  rintro ⟨data, proof⟩
  apply Program.bind (airProgram _ _ _ _ _)
  intro outer
  apply Program.read
  intro root
  apply Program.guard
  exact (transparentProgram p outer.zWhir outer.targets proof).map fun ok =>
    if !ok then failure else some ()

theorem bound_plain (H : Oracle) (cfg : WhirVerConfig) (p : WhirParams)
    (vk cl h3 : Digest64) (body : ByteArray) (h4a : Option Digest64) :
    Recorded H (plainCost p) (fun G =>
      verifyBoundHop4TransparentForWhirVerWith (whir G) cfg p vk cl h3 body h4a) :=
  (boundPlainProgram cfg p vk cl h3 body h4a).recorded H

def boundHidingProgram (cfg : WhirVerConfig) (p : WhirParams)
    (vk cl h3 : Digest64) (body : ByteArray) (h4a : Option Digest64) :
    Program (hidingCost p) (fun G =>
      verifyBoundHop4ZkForWhirVerWith (whir G) cfg p vk cl h3 body h4a) := by
  unfold verifyBoundHop4ZkForWhirVerWith hidingCost
  apply Program.map (g := Option.isSome)
  apply Program.guard
  apply Program.read
  intro layout
  apply Program.read
  rintro ⟨data, proof⟩
  apply Program.bind (airZkProgram _ _ _ _ _ _)
  intro outer
  apply Program.bind (m := 0) (weightedProgram p outer.zWhir outer.targetsExt outer.extraMask proof)
  intro _
  exact Program.const _ _

theorem bound_hiding (H : Oracle) (cfg : WhirVerConfig) (p : WhirParams)
    (vk cl h3 : Digest64) (body : ByteArray) (h4a : Option Digest64) :
    Recorded H (hidingCost p) (fun G =>
      verifyBoundHop4ZkForWhirVerWith (whir G) cfg p vk cl h3 body h4a) :=
  (boundHidingProgram cfg p vk cl h3 body h4a).recorded H

abbrev Header := Ix.Cert.Whir.WhirEnvelopeHeaderV2

def callCost (hdr : Header) : Nat :=
  let p := hop4WhirParamsForHeader hdr
  if hdr.zk then hidingCost p else plainCost p

/-- Bounds for the production M23 and M24 schedules. Count repeated
calls, all sampler attempts and both phases of pruned path verification. -/
theorem schedules :
    plainCost (hop4ProdWhirParams .v7J false) = 47052 ∧
    plainCost (hop4ProdWhirParams .cdhz25 false) = 48048 ∧
    plainCost (hop4M24WhirParams .v7J) = 50106 ∧
    plainCost (hop4M24WhirParams .cdhz25) = 50927 ∧
    hidingCost (hop4ProdWhirParams .v7J true) = 50291 ∧
    hidingCost (hop4ProdWhirParams .cdhz25 true) = 50449 := by
  decide +kernel

theorem call_limit (hdr : Header) : callCost hdr ≤ 50927 := by
  obtain ⟨a, b, c, d, e, f⟩ := schedules
  unfold callCost hop4WhirParamsForHeader
  cases hdr.zk <;> cases hdr.preset <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, e, f]
  all_goals first | omega | split <;> omega

def dispatch (H : Oracle) (hdr : Header) (vk cl h3 : Digest64) (body : ByteArray)
    (h4a : Option Digest64) :=
  let params := hop4WhirParamsForHeader hdr
  let tier := toCryptixHop3Tier hdr.hop3Tier
  let preset := toCryptixHop4Preset hdr.preset
  if hdr.zk then verifyBoundHop4ZkWith (whir H) tier preset params vk cl h3 body h4a
  else verifyBoundHop4TransparentWith (whir H) tier preset params vk cl h3 body h4a

def dispatchProgram (hdr : Header) (vk cl h3 : Digest64) (body : ByteArray)
    (h4a : Option Digest64) :
    Program (callCost hdr) (fun G => dispatch G hdr vk cl h3 body h4a) := by
  unfold callCost dispatch
  by_cases zk : hdr.zk
  · simp only [zk, ↓reduceIte, verifyBoundHop4ZkWith]
    apply boundHidingProgram
  · simp only [zk, verifyBoundHop4TransparentWith]
    apply boundPlainProgram

theorem dispatch_recorded (H : Oracle) (hdr : Header) (vk cl h3 : Digest64) (body : ByteArray)
    (h4a : Option Digest64) :
    Recorded H (callCost hdr) (fun G => dispatch G hdr vk cl h3 body h4a) :=
  (dispatchProgram hdr vk cl h3 body h4a).recorded H

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_plain

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_hiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_hiding

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.schedules' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms schedules

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.call_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call_limit

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.dispatch_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dispatch_recorded

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR

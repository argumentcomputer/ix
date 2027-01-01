import Ix.Cert.Whir.V7System
import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3MessagePayload

/-! # The pinned observations and lookup challenges of the installed Hop 3 batch verifier

Carry the checked system, public digest buffers and decoded rows on the
same accepting tape through the call that observes the pinned openings.
Retain the bounded sampler's explicit failure and both upstream error
events. After the lookup draws, the message accumulator reaches PC 7687
with the inverse constant in RAM cell 42 preserved from initialization. -/

set_option autoImplicit false

namespace Ix.Cert.Whir.V7Pinned

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3Rom
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64 toCryptixHop3Tier)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.Whir.V7ClaimLink (hop3Ctx ClaimMismatch)
open Ix.Cert.Whir.V7Rom (startHandle)

variable {prog : Array VmInstr} {key claim : Digest64}

def check (prog : Array VmInstr) : Bool :=
  V7System.check prog && ProductionRom.checkMessageAccumulator prog

private theorem enough {m : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (input : Hop3Phase1MemInv m sys vkMeta)
    (bound : (m Ram.B2_NEXT_H).c0.toNat ≤ startHandle + First.handleBudget sys.circuits.size) :
    8*((m Ram.B2_NEXT_H).c0.toNat + 99320)+8 < Goldilocks.order := by
  have cap := input.ncirc_le
  have le : First.handleBudget sys.circuits.size ≤ First.handleBudget Hop3ProdRam.maxCirc := by
    unfold First.handleBudget Shape.handleBudget ObserveVk.handleBudget
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 28000) 141934)
      (Nat.mul_le_mul_left 1456 cap)) _
  have total := Nat.add_le_add_right (bound.trans (Nat.add_le_add_left le startHandle)) 99320
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 total) 8) (by decide)

/-- The array seen by the verifier and the contiguous RAM table belong to
one sample and one tape. The observed state includes the exact pending bytes. -/
def Outcome (prog : Array VmInstr) (key claim : Digest64) (t : VmTape) (fuel : Nat) (s : VmState)
    (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) : Prop :=
  let before := Sample.beforeSample sys pre d
  ((before.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt before).2.ok = false) ∨
    ∃ (next : V7Challenger) (z : GoldilocksExt5) (f : Nat) (u : VmState) (pins : Pins.Batch),
      before.inner.sampleExt5Aux 64 = (next,some z) ∧
      v7BatchChallenger.sampleExt before = (z,⟨next,true⟩) ∧
      f < fuel ∧ s.step < u.step ∧ u.pc = 7482 ∧
      Pins.Observed t s.mem u.mem sys pre next z Ram.CALL_STACK_BASE pins ∧
      DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk key ∧
      DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claim ∧
      DigestLimbsAt u.mem Hop3ProdRam.v7VkDig d ∧
      runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t f u = some true ∧
      MessageAcc.Completed prog (hop3PubIoMap key claim) t f u s.mem sys pre next z
        Ram.CALL_STACK_BASE pins

def Reached (prog : Array VmInstr) (key claim : Digest64)
    (wire : ByteArray) (row : Array Goldilocks) : Prop :=
  ∃ (t : VmTape) (steps fuel : Nat) (s : VmState) (sys : System Goldilocks Digest64)
    (vkMeta : V7VkDigestMeta) (pre : BatchPreamble Goldilocks Digest64),
    runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (steps+1) t = some true ∧
    fuel < steps+1 ∧ VmState.init.step < s.step ∧ s.pc = 7263 ∧
    First.Tables s.mem sys vkMeta pre ∧
    Admissible.fixedActiveOk sys pre = true ∧
    v7VkAuthDigest64 sys vkMeta = key ∧
    v7ClaimDigest64 (flattenShardClaims pre.headers) = claim ∧
    (ClaimMismatch (flattenShardClaims pre.headers) row ∨
      (flattenShardClaims pre.headers = #[row] ∧ wire = encodeClaims (flattenShardClaims pre.headers))) ∧
    runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t fuel s = some true ∧
    Outcome prog key claim t fuel s sys pre (v7VkDigest64 sys vkMeta)

theorem reached {wire : ByteArray} {row : Array Goldilocks}
    (ok : check prog = true) (start : V7Rom.Started prog key claim)
    (hrow : decodeClaims wire = some #[row])
    (claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]) :
    Reached prog key claim wire row := by
  obtain ⟨first,decoder⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨t,n,f,s,fri,run,hf,hs,pc,init,cont⟩ := start
  obtain ⟨g,u,hg,hu,pu,⟨⟨sys,vkMeta,_,input,sp,counter,iv,cv⟩,one⟩,ru⟩ :=
    ProductionRom.decode_system_with_one (start := startHandle) (key := key)
      (claim := claim) (fri := fri) decoder f s pc init cont
  have seen := V7Rom.observe_decoded first run (hg.trans hf) (hs.trans hu) pu
    input sp counter iv cv ru hrow claimEq
  rw [one.1] at seen
  obtain ⟨t,n,f,s,sys,vkMeta,pre,run,hf,hs,pc,constant,tables,active,auth,dig,iv,cv,vk,
    stack,state,bound,link,cont⟩ := seen
  refine ⟨t,n,f,s,sys,vkMeta,pre,run,hf,hs,pc,tables,active,auth,dig,link,cont,?_⟩
  rcases Sample.first_ext_cases sys pre (v7VkDigest64 sys vkMeta) with
    ⟨next,z,sample,installed⟩ | failed
  · have accum := (Bool.and_eq_true_iff.mp ok).2
    have call := (MessageAcc.checked accum).lookup
    have entry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp call).1).1
    have room := enough tables.phase1 bound
    have first : 8*((s.mem Ram.B2_NEXT_H).c0.toNat + 63128)+8 < Goldilocks.order :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8
        (Nat.add_le_add_left (show 63128 ≤ 99320 by decide) _)) 8) room
    obtain ⟨g,u,hg,hu,pu,⟨pins,out⟩,ru⟩ :=
      ProductionRom.observe_pinned (sys := sys) (pre := pre) (vkMeta := vkMeta)
        (d := v7VkDigest64 sys vkMeta) (sp := Ram.CALL_STACK_BASE)
        entry (by decide) (by decide) sample f s pc
        ⟨tables.phase1,tables.phase2,stack,state,first⟩ cont
    exact .inr ⟨next,z,g,u,pins,sample,installed,hg,hu,pu,out,
      Pins.keep_digest out.keep (by decide) (by decide) iv,
      Pins.keep_digest out.keep (by decide) (by decide) cv,
      Pins.keep_digest out.keep (by decide) (by decide) vk,ru,
      ProductionRom.message_payload_preserved accum (by decide) (by decide) tables constant
        (ProductionRom.lookup_payload call (by decide) (by decide) pu out room ru)⟩
  · exact .inl failed

/-- Both the installed and database-oracle checks remain explicit. The
program check supplies the full system decoder and the observation loop. -/
theorem accepted_pinned {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {row : Array Goldilocks} {D : WhirQromX → Option WhirQromY}
    (ok : check prog = true) (installed : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (hrow : decodeClaims wire = some #[row])
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) hop3Cdhz25ProdConfig
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (V7Rom.Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ Reached prog k c wire row) := by
  have checked := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨pin,extracted⟩ :=
    V7Rom.accepted_start (Bool.and_eq_true_iff.mp checked).1 installed accept
  obtain ⟨_,_,_,⟨rows,hrows,hclaim⟩,_⟩ := BoundVerifier.accepted_v2_dispatch installed
  rw [Option.some.inj (hrows.symm.trans hrow)] at hclaim
  exact ⟨pin,extracted.imp_right fun start =>
    reached ok start hrow (Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes? hclaim)⟩

/-- info: 'Ix.Cert.Whir.V7Pinned.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reached

/-- info: 'Ix.Cert.Whir.V7Pinned.accepted_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_pinned

end Ix.Cert.Whir.V7Pinned

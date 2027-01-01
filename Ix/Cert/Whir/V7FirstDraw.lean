import Ix.Cert.Whir.V7Rom
import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Word

/-! # First circuit and first batch challenge on the production path

The initial circuit header and bounds follow from startup. The remaining
decoder work starts at the first node. Given that refinement, the first
sample either exhausts the pure verifier's per-limb budget, or the guest
stores exactly the verifier's extension element and resumes at PC 7270.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Whir.V7FirstDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3Rom
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64 toCryptixHop3Tier)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.Whir.V7ClaimLink (hop3Ctx ClaimMismatch)
open Ix.Cert.Whir.V7Rom (startHandle)

variable {prog : Array VmInstr} {key claim : Digest64} {tape : VmTape}

def check (prog : Array VmInstr) : Bool :=
  V7Rom.check prog && ProductionRom.checkEntry prog

/-- A continuation at the first node with the parsed header, cursor
bounds and the same public digest buffers as at startup. -/
def FirstCircuit (prog : Array VmInstr) (key claim : Digest64) : Prop :=
  ∃ (t : VmTape) (steps fuel : Nat) (s : VmState) (fri : FriParams) (count : Nat) (h : P1CircHeaderRes),
    runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (steps+1) t = some true ∧
    fuel < steps+1 ∧ VmState.init.step < s.step ∧ s.pc = 1791 ∧
    Entry.First s.mem startHandle key claim fri count h ∧
    runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t fuel s = some true

theorem first_circuit (ok : check prog = true) (input : V7Rom.Started prog key claim) :
    FirstCircuit prog key claim := by
  obtain ⟨t,n,f,s,fri,run,hf,hs,pc,init,cont⟩ := input
  obtain ⟨g,u,hg,hu,pu,⟨count,h,ready,_⟩,ru⟩ :=
    ProductionRom.first_circuit (romB2Start := startHandle) (innerVk := key)
      (claimDig := claim) (fri := fri) (Bool.and_eq_true_iff.mp ok).2 f s pc init cont
  exact ⟨t,n,g,u,fri,count,h,run,hg.trans hf,hs.trans hu,pu,ready,ru⟩

/-- Contract for the remaining nodes, lookup tables and circuits. The
entry proof has supplied the first header and the public input binding. -/
def DecoderTail (prog : Array VmInstr) (key claim : Digest64) : Prop :=
  ∀ (t : VmTape) (fri : FriParams) (count : Nat) (h : P1CircHeaderRes),
    ExecLeadsP prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t 1791 3624
      (fun s => Entry.First s.mem startHandle key claim fri count h)
      (fun _ u =>
        ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta),
          sys.fri = fri ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE) ∧
          u.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat startHandle) ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk key ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claim)

theorem decoder (ok : check prog = true) (tail : DecoderTail prog key claim) :
    V7Rom.Decoder prog key claim := by
  intro t fri f s pc init cont
  obtain ⟨g,u,hg,hu,pu,⟨count,h,ready,_⟩,ru⟩ :=
    ProductionRom.first_circuit (romB2Start := startHandle) (innerVk := key)
      (claimDig := claim) (fri := fri) (Bool.and_eq_true_iff.mp ok).2 f s pc init cont
  obtain ⟨i,w,hw,hi,pw,out,rw'⟩ := tail t fri count h g u pu ready ru
  exact ⟨i,w,hw.trans hg,hu.trans hi,pw,out,rw'⟩

private theorem enough {m : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (input : Hop3Phase1MemInv m sys vkMeta)
    (bound : (m Ram.B2_NEXT_H).c0.toNat ≤ startHandle + First.handleBudget sys.circuits.size) :
    8*((m Ram.B2_NEXT_H).c0.toNat + 16640)+8 < Goldilocks.order := by
  have cap := input.ncirc_le
  have le : First.handleBudget sys.circuits.size ≤ First.handleBudget Hop3ProdRam.maxCirc := by
    unfold First.handleBudget Shape.handleBudget ObserveVk.handleBudget
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 28000) 141934)
      (Nat.mul_le_mul_left 1456 cap)) _
  have total := Nat.add_le_add_right (bound.trans (Nat.add_le_add_left le startHandle)) 16640
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 total) 8) (by decide)

/-- There are two distinct results at the first challenge. Bounded
exhaustion is recorded as a failure of the installed pure checker. In the
success case the actual extension value and following state are both fixed. -/
def Outcome (prog : Array VmInstr) (key claim : Digest64) (t : VmTape) (fuel : Nat) (s : VmState)
    (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) : Prop :=
  let before := Sample.beforeSample sys pre d
  ((before.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt before).2.ok = false) ∨
    ∃ (next : V7Challenger) (x : GoldilocksExt5) (f : Nat) (u : VmState),
      before.inner.sampleExt5Aux 64 = (next,some x) ∧
      v7BatchChallenger.sampleExt before = (x,⟨next,true⟩) ∧
      f < fuel ∧ s.step < u.step ∧ u.pc = 7270 ∧
      u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE) ∧
      u.mem Hop3ProdRam.z0 = x ∧ Sample.AfterDraw t u.mem next ∧
      next.squeezeCtr.toNat ≤ 320 ∧
      (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 16640 ∧
      MemAgreeOn (Sample.firstFrame Ram.CALL_STACK_BASE) s.mem u.mem ∧
      runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t f u = some true

theorem draw {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    {pre : BatchPreamble Goldilocks Digest64} {fuel : Nat} {s : VmState}
    (ok : check prog = true) (pc : s.pc = 7263)
    (stack : s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE))
    (tables : First.Tables s.mem sys vkMeta pre)
    (state : Hop3Phase3Absorbing tape s.mem sys.fri
      (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)).inner.pending.data.toList)
    (bound : (s.mem Ram.B2_NEXT_H).c0.toNat ≤ startHandle + First.handleBudget sys.circuits.size)
    (cont : runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize tape
      fuel s = some true) :
    Outcome prog key claim tape fuel s sys pre (v7VkDigest64 sys vkMeta) := by
  rcases Sample.first_ext_cases sys pre (v7VkDigest64 sys vkMeta) with ⟨next,x,sample,installed⟩ | failed
  · obtain ⟨_,_,_,_,checked,_⟩ := V7Rom.checked (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨f,u,hf,hu,pu,⟨sp,value,word,ctr,cost,app⟩,ru⟩ :=
      ProductionRom.sample_first (sp := Ram.CALL_STACK_BASE) checked (by decide) (by decide)
        sample fuel s pc ⟨stack,state,enough tables.phase1 bound⟩ cont
    exact .inr ⟨next,x,f,u,sample,installed,hf,hu,pu,sp,value,word.sampled sample,ctr,cost,app,ru⟩
  · exact .inl failed

/-- Recover the complete authenticated preamble with a collision on distinct
claim encodings or the exact original wire, and the result of the first draw
on the same accepting tape. -/
def Reached (prog : Array VmInstr) (key claim : Digest64)
    (wire : ByteArray) (row : Array Goldilocks) : Prop :=
  ∃ (t : VmTape) (steps fuel : Nat) (s : VmState) (sys : System Goldilocks Digest64)
    (vkMeta : V7VkDigestMeta) (pre : BatchPreamble Goldilocks Digest64),
    runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (steps+1) t = some true ∧
    fuel < steps+1 ∧ VmState.init.step < s.step ∧ s.pc = 7263 ∧
    First.Tables s.mem sys vkMeta pre ∧
    v7VkAuthDigest64 sys vkMeta = key ∧
    v7ClaimDigest64 (flattenShardClaims pre.headers) = claim ∧
    DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk key ∧
    DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claim ∧
    DigestLimbsAt s.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
    (ClaimMismatch (flattenShardClaims pre.headers) row ∨
      (flattenShardClaims pre.headers = #[row] ∧ wire = encodeClaims (flattenShardClaims pre.headers))) ∧
    runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t fuel s = some true ∧
    Outcome prog key claim t fuel s sys pre (v7VkDigest64 sys vkMeta)

theorem reached {wire : ByteArray} {row : Array Goldilocks}
    (ok : check prog = true) (input : V7Rom.Observed prog key claim wire row) :
    Reached prog key claim wire row := by
  obtain ⟨_, _, t, n, f, s, sys, vkMeta, pre, run, hf, hs, pc, _, _, tables, _, auth, dig,
    iv, cv, vk, stack, state, bound, link, cont⟩ := input
  exact ⟨t,n,f,s,sys,vkMeta,pre,run,hf,hs,pc,tables,auth,dig,iv,cv,vk,link,cont,
    draw ok pc stack tables state bound cont⟩

/-- Even without the remaining decoder the checked program has the
first parsed circuit and actual public inputs, up to the same two events. -/
theorem accepted_first_circuit {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {D : WhirQromX → Option WhirQromY}
    (ok : check prog = true) (installed : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) hop3Cdhz25ProdConfig
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (V7Rom.Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ FirstCircuit prog k c) := by
  obtain ⟨pin,extracted⟩ := V7Rom.accepted_start (Bool.and_eq_true_iff.mp ok).1 installed accept
  exact ⟨pin,extracted.imp_right (first_circuit ok)⟩

/-- The deployed key, public claim and first challenge for a single
program and execution. The decoder tail, the separate oracle check and
all failure outcomes stay visible in the statement. -/
theorem accepted_draw {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {row : Array Goldilocks} {D : WhirQromX → Option WhirQromY}
    (ok : check prog = true) (installed : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (hrow : decodeClaims wire = some #[row])
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) hop3Cdhz25ProdConfig
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true)
    (tail : DecoderTail prog (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (V7Rom.Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ Reached prog k c wire row) := by
  obtain ⟨pin,extracted⟩ :=
    V7Rom.accepted_first (Bool.and_eq_true_iff.mp ok).1 installed hrow accept (decoder ok tail)
  exact ⟨pin,extracted.imp_right (reached ok)⟩

/-- info: 'Ix.Cert.Whir.V7FirstDraw.first_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_circuit

/-- info: 'Ix.Cert.Whir.V7FirstDraw.decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoder

/-- info: 'Ix.Cert.Whir.V7FirstDraw.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms draw

/-- info: 'Ix.Cert.Whir.V7FirstDraw.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reached

/-- info: 'Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_first_circuit

/-- info: 'Ix.Cert.Whir.V7FirstDraw.accepted_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_draw

end Ix.Cert.Whir.V7FirstDraw

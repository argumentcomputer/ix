import Ix.Cert.Whir.V7FirstDraw
import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Composed

/-! # First verified circuit of the installed Hop 3 program

Trace extraction fixes the actual key and claim before the system
decoder runs. Construct the first circuit and prove the memory layout
used by key hashing from the checked program. Keep the degree audit,
other circuits and preprocessing commitment as the remaining contract.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Whir.V7Circuit

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3Rom
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64 toCryptixHop3Tier)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.Whir.V7ClaimLink (hop3Ctx)
open Ix.Cert.Whir.V7Rom (startHandle)

variable {prog : Array VmInstr} {key claim : Digest64}

def check (prog : Array VmInstr) : Bool :=
  V7Rom.check prog && ProductionRom.checkWidths prog

theorem checks_entry (ok : check prog = true) : V7FirstDraw.check prog = true := by
  simp only [check,ProductionRom.checkWidths,ProductionRom.checkLookups,ProductionRom.checkZeros,
    ProductionRom.checkNodes,Bool.and_eq_true] at ok
  exact Bool.and_eq_true_iff.mpr ⟨ok.1,ok.2.1.1.1.1⟩

/-- An accepting suffix at the start of the lookup-degree audit. In
particular the circuit already satisfies the exact node, zero and lookup
predicates required by the VK hash. The computed degree must still be
checked by the following code. -/
def Scanned (prog : Array VmInstr) (key claim : Digest64) : Prop :=
  ∃ (t : VmTape) (steps fuel : Nat) (s : VmState) (fri : FriParams)
      (count : Nat) (h : P1CircHeaderRes) (xs : Array (Node Goldilocks))
      (n : Nat) (zs : Array Nat) (user : Nat) (ls : Array Lookup) (last : Nat),
    runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (steps+1) t = some true ∧
    fuel < steps+1 ∧ VmState.init.step < s.step ∧ s.pc = 3022 ∧
    Tables.Scanned s.mem startHandle key claim fri count h xs n zs user ls last ∧
    runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t fuel s = some true

theorem scanned (ok : check prog = true) (input : V7Rom.Started prog key claim) :
    Scanned prog key claim := by
  obtain ⟨t,n,f,s,fri,run,hf,hs,pc,init,cont⟩ := input
  obtain ⟨g,u,hg,hu,pu,⟨count,h,xs,c,zs,user,ls,last,ready⟩,ru⟩ :=
    ProductionRom.first_scanned (start := startHandle) (key := key) (claim := claim)
      (fri := fri) (Bool.and_eq_true_iff.mp ok).2 f s pc init cont
  exact ⟨t,n,g,u,fri,count,h,xs,c,zs,user,ls,last,run,hg.trans hf,hs.trans hu,pu,ready,ru⟩

/-- Every witness below is obtained from the same extracted tape. -/
theorem first_layout (accepted : Scanned prog key claim) :
    ∃ (t : VmTape) (fuel : Nat) (s : VmState) (fri : FriParams) (count : Nat)
      (c : Circuit Goldilocks) (idx : Option Nat) (pref user : Nat),
      s.pc = 3022 ∧ Entry.Live s.mem startHandle key claim fri count ∧
      Hop3CircuitRamInv s.mem fri 0 c idx pref user ∧
      runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t fuel s = some true := by
  obtain ⟨t,_,fuel,s,fri,k,h,xs,_,zs,user,ls,_,_,_,_,pc,state,run⟩ := accepted
  exact ⟨t,fuel,s,fri,k,Tables.circuit h xs zs ls,h.prepIdxOpt,h.lkpPrefRaw.toNat,user,
    pc,state.live,state.verified,run⟩

/-- What remains between the first circuit scan and key hashing. -/
def DecoderRest (prog : Array VmInstr) (key claim : Digest64) : Prop :=
  ∀ (t : VmTape) (fri : FriParams) (count : Nat) (h : P1CircHeaderRes)
      (xs : Array (Node Goldilocks)) (n : Nat) (zs : Array Nat) (user : Nat)
      (ls : Array Lookup) (last : Nat),
    ExecLeadsP prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t 3022 3624
      (fun s => Tables.Scanned s.mem startHandle key claim fri count h xs n zs user ls last)
      (fun _ u =>
        ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta),
          sys.fri = fri ∧ sys.circuits.size = count ∧
          sys.circuits[0]? = some (Tables.circuit h xs zs ls) ∧
          Hop3Phase1MemInv u.mem sys vkMeta ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE) ∧
          u.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat startHandle) ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk key ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claim)

theorem decoder (ok : check prog = true) (tail : DecoderRest prog key claim) :
    V7Rom.Decoder prog key claim := by
  intro t fri f s pc init cont
  obtain ⟨g,u,hg,hu,pu,⟨count,h,xs,c,zs,user,ls,last,ready⟩,ru⟩ :=
    ProductionRom.first_scanned (start := startHandle) (key := key) (claim := claim)
      (fri := fri) (Bool.and_eq_true_iff.mp ok).2 f s pc init cont
  obtain ⟨i,w,hw,hi,pw,⟨sys,vk,friOk,_,_,data⟩,rw'⟩ := tail t fri count h xs c zs user ls last g u pu ready ru
  exact ⟨i,w,hw.trans hg,hu.trans hi,pw,⟨sys,vk,friOk,data⟩,rw'⟩

/-- Even without the remaining decoder the checked program has the
verified circuit layout and actual public inputs, up to the same two events. -/
theorem accepted_scan {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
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
      (V7Rom.Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ Scanned prog k c) := by
  obtain ⟨pin,extracted⟩ := V7Rom.accepted_start (Bool.and_eq_true_iff.mp ok).1 installed accept
  exact ⟨pin,extracted.imp_right (scanned ok)⟩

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
    (tail : DecoderRest prog (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (V7Rom.Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ V7FirstDraw.Reached prog k c wire row) := by
  obtain ⟨pin,extracted⟩ :=
    V7Rom.accepted_first (Bool.and_eq_true_iff.mp ok).1 installed hrow accept (decoder ok tail)
  exact ⟨pin,extracted.imp_right (V7FirstDraw.reached (checks_entry ok))⟩

/-- info: 'Ix.Cert.Whir.V7Circuit.checks_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_entry

/-- info: 'Ix.Cert.Whir.V7Circuit.scanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scanned

/-- info: 'Ix.Cert.Whir.V7Circuit.first_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_layout

/-- info: 'Ix.Cert.Whir.V7Circuit.decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoder

/-- info: 'Ix.Cert.Whir.V7Circuit.accepted_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_scan

/-- info: 'Ix.Cert.Whir.V7Circuit.accepted_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_draw

end Ix.Cert.Whir.V7Circuit

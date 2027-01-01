import Ix.Cert.Whir.V7ClaimLink
import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3First
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1ParseCore

/-! # The executable Hop 3 prefix for the installed WHIR verifier

The ROM checker fixes the deployment configuration and instruction bytes
used by trace extraction, startup, key authentication and the first batch
transcript. The system decoder and the remaining verifier are independent
refinement obligations. The ideal-oracle acceptance premise and the WHIR
and AIR error events remain explicit.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Whir.V7Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.Exec.TraceExtract
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound
open Cryptix.CertiWHIR.Exec.Hop3Rom
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64 toCryptixHop3Tier accepted_v2_dispatch)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.Whir.V7ClaimLink (hop3Ctx ClaimMismatch accepted_hop3_pin wire_eq_or_mismatch)
open private ctx_ok ctx_params from Ix.Cert.Whir.V7ClaimLink

/-- Each group of eight instructions consumes 26 handles before execution. -/
def startHandle := 26 * (hop3Cdhz25ProdConfig.romLen / 8)

def startup := emitStartupPubIoAndFri startHandle
  ProductionRom.addresses.assertU32LtPc ProductionRom.addresses.failPc

/-- The two instruction-specific side conditions in `coreProgOk`. -/
def operands (ins : VmInstr) : Bool :=
  decide ((ins.op = 6 → ins.a1 < 2 ∧ ins.a2 < 2) ∧
    (ins.op = 25 → ins.a1 = 1 ∨ ins.a1 = 2 ∨ ins.a1 = 3))

def check (prog : Array VmInstr) : Bool :=
  ProductionRom.checkFirst prog && ProductionRom.checkSample prog &&
    ProductionRom.checkAt prog 0 startup && prog.all operands

variable {prog : Array VmInstr} {key claim : Digest64} {tape : VmTape}

theorem checked (ok : check prog = true) :
    coreProgOk prog ∧ hop3Cdhz25ProdConfig.romLen = prog.size ∧
      hop3Cdhz25ProdConfig.progRomDigest64 = progRomDigest64 prog ∧
      ProductionRom.checkFirst prog = true ∧ ProductionRom.checkSample prog = true ∧
      CodeAt prog 0 startup ∧ Hop3Phase2SubsCode prog ProductionRom.addresses := by
  simp only [check,Bool.and_eq_true,ProductionRom.checkAt_iff] at ok
  obtain ⟨⟨⟨first,sample⟩,entry⟩,ops⟩ := ok
  have b := first
  simp only [ProductionRom.checkFirst,ProductionRom.checkHeader,ProductionRom.checkShape,
    ProductionRom.checkVkAuth,ProductionRom.checkVk,ProductionRom.checkObserve,Bool.and_eq_true] at b
  obtain ⟨sz,dig,formed,subs,_⟩ := ProductionRom.checked b.1.1.1.1.1.1.1.1.1.1.1.1
  have each (i : Nat) (hi : i < prog.size) := of_decide_eq_true ((Array.all_eq_true.mp ops) i hi)
  exact ⟨⟨formed,fun i hi => (each i hi).1,fun i hi => (each i hi).2⟩,
    sz.symm,dig.symm,first,sample,entry,subs⟩

/-- The initial FRI parameters and both public digests are decoded from
the program and public input map on the extracted accepting execution. -/
theorem start (ok : check prog = true) :
    ExecLeadsP prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize tape 0 1160
      (fun _ => True)
      (fun _ s => ∃ fri, Hop3StartupRamInv s.mem startHandle key claim fri) := by
  obtain ⟨_,_,_,_,_,code,sub⟩ := checked ok
  exact exec_emitStartupPubIoAndFri sub.failTrap sub.assertOrd sub.cAssertU32Lt code

/-- The two failure events of trace extraction, indexed by the exact
installed key and claim. No numerical estimate is assumed here. -/
def Failure (prog : Array VmInstr) (ctx : WhirQromGenCtx)
    (D : WhirQromX → Option WhirQromY) (key claim : Digest64) : Prop :=
  (∃ (body : ByteArray) (outer : OuterAirTransparentResult),
    WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
      (fun _ : Unit => body) ((), D)) ∨
  (∃ (outer : OuterAirTransparentResult)
    (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
    (wit : AirSectionTransWitness (whirOracleOfDbFor ctx.numRounds D)
      evalCoreBankedAirResidual evalCore16LogupLeaves ctx.p
      (hop3PubIoBytes key claim) (hop3SignedPubEntries hop3Cdhz25ProdConfig key claim) outer)
    (den0 : GoldilocksExt5)
    (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
      #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
    BadCoreAirTransTranscript prog W wit den0 chain)

/-- Keep the original accepting execution as well as the continuation
after startup. In particular the public input map cannot be reselected. -/
def Started (prog : Array VmInstr) (key claim : Digest64) : Prop :=
  ∃ (tape : VmTape) (steps fuel : Nat) (s : VmState) (fri : FriParams),
    runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (steps+1) tape = some true ∧
    fuel < steps+1 ∧ VmState.init.step < s.step ∧ s.pc = 1160 ∧
    Hop3StartupRamInv s.mem startHandle key claim fri ∧
    runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize tape fuel s = some true

private theorem extract {ctx : WhirQromGenCtx} {D : WhirQromX → Option WhirQromY}
    {env : ByteArray} (hctx : ctx.OK) (hm : ctx.p.logNumRows ≤ 27)
    (ok : check prog = true)
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor ctx.numRounds D) hop3Cdhz25ProdConfig ctx.p key claim env = true) :
    Failure prog ctx D key claim ∨ Started prog key claim := by
  obtain ⟨well,len,dig,_⟩ := checked ok
  obtain ⟨_,_,_,_,_,body,outer,unpack,air,root,whir⟩ :=
    verifyBoundHop3TransparentForProgWith_binds_root0_and_whir _ _ _ _ _ _ accept
  by_cases valid : ExistsValidWhirOpeningTransparent D ctx.p (ctx.rcAt 0)
      outer.zWhir outer.targets outer.root0
  · have opening : ∀ (a b : ByteArray) (out : OuterAirTransparentResult),
        unpackAirEnvelope env .transparent = some (a,b) →
        verifyAirSectionTransparentWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
          (hop3PubIoBytes key claim) (hop3SignedPubEntries hop3Cdhz25ProdConfig key claim) a = some out →
        extractWhirRoot0 b = some out.root0 →
        verifyTransparentMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
          out.zWhir out.targets b = true →
        ExistsValidWhirOpeningTransparent D ctx.p (ctx.rcAt 0) out.zWhir out.targets out.root0 := by
      intro a b out hu ha _ _
      rcases Prod.mk.inj (Option.some.inj (hu.symm.trans unpack)) with ⟨rfl,rfl⟩
      have eq : out = outer := Option.some.inj (ha.symm.trans air)
      exact eq.symm ▸ valid
    rcases verifyBoundHop3_implies_runMicroVm prog hm (whirQromGenCtx_d0_le_thrLo hctx)
        well len dig accept opening with bad | ⟨t,steps,run⟩
    · exact .inl (.inr bad)
    obtain ⟨f,s,hf,hs,pc,⟨fri,inv⟩,cont⟩ :=
      start (key := key) (claim := claim) (tape := t) ok (steps+1) VmState.init rfl trivial run
    exact .inr ⟨t,steps,f,s,fri,run,hf,hs,pc,inv,cont⟩
  · exact .inl (.inl ⟨body,outer,outer.root0,extractWhirRoot0_implies_proofRoot0 root,whir,valid⟩)

/-- Obtain the startup continuation without assuming guest-program soundness.
The database-oracle Hop 3 verification and the concrete envelope acceptance
are distinct hypotheses, sharing the installed key, claim and tier. -/
theorem accepted_start {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {D : WhirQromX → Option WhirQromY} (ok : check prog = true)
    (installed : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) hop3Cdhz25ProdConfig
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ Started prog k c) := by
  have hm : (hop3Ctx hdr.hop3Tier).p.logNumRows ≤ 27 := by
    rw [ctx_params]
    cases hdr.hop3Tier <;> decide
  rw [← ctx_params] at accept
  exact ⟨accepted_hop3_pin installed,extract (ctx_ok hdr.hop3Tier) hm ok accept⟩

/-- The remaining Phase 1 decoding obligation. Its input is precisely the
startup invariant. It must preserve the actual public input and handles,
load the system and metadata and restore the stack before key hashing. -/
def Decoder (prog : Array VmInstr) (key claim : Digest64) : Prop :=
  ∀ (t : VmTape) (fri : FriParams),
    ExecLeadsP prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t 1160 3624
      (fun s => Hop3StartupRamInv s.mem startHandle key claim fri)
      (fun _ u =>
        ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta),
          sys.fri = fri ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE) ∧
          u.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat startHandle) ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk key ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claim)

private theorem handle_room {m : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (input : Hop3Phase1MemInv m sys vkMeta)
    (counter : m Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat startHandle)) :
    8*((m Ram.B2_NEXT_H).c0.toNat + First.handleBudget sys.circuits.size)+8 < Goldilocks.order := by
  have cap := input.ncirc_le
  have le : First.handleBudget sys.circuits.size ≤ First.handleBudget Hop3ProdRam.maxCirc := by
    unfold First.handleBudget Shape.handleBudget ObserveVk.handleBudget
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 28000) 141934)
      (Nat.mul_le_mul_left 1456 cap)) _
  rw [counter]
  change 8*((Goldilocks.ofNat startHandle).toNat + _) + 8 < _
  rw [Cryptix.CertiWHIR.Exec.Hop4AirSound.gl_toNat_ofNat_of_lt (by decide)]
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.add_le_add_left le startHandle)) 8)
    (by decide)

/-- Keep the exact wire or an explicit collision on distinct claim encodings.
The remaining continuation starts at the first sample instruction. -/
def ObservedAt (prog : Array VmInstr) (key claim : Digest64)
    (wire : ByteArray) (row : Array Goldilocks) (oneCell invShift : GoldilocksExt5) : Prop :=
  ∃ (tape : VmTape) (steps fuel : Nat) (s : VmState)
    (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64),
    runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (steps+1) tape = some true ∧
    fuel < steps+1 ∧ VmState.init.step < s.step ∧ s.pc = 7263 ∧
    s.mem Ram.CONST_ONE = oneCell ∧
    s.mem Hop3ProdRam.constInv7 = invShift ∧
    First.Tables s.mem sys vkMeta pre ∧
    Admissible.fixedActiveOk sys pre = true ∧
    v7VkAuthDigest64 sys vkMeta = key ∧
    v7ClaimDigest64 (flattenShardClaims pre.headers) = claim ∧
    DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk key ∧
    DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claim ∧
    DigestLimbsAt s.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
    s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE) ∧
    Hop3Phase3Absorbing tape s.mem sys.fri
      (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)).inner.pending.data.toList ∧
    (s.mem Ram.B2_NEXT_H).c0.toNat ≤ startHandle + First.handleBudget sys.circuits.size ∧
    (ClaimMismatch (flattenShardClaims pre.headers) row ∨
      (flattenShardClaims pre.headers = #[row] ∧ wire = encodeClaims (flattenShardClaims pre.headers))) ∧
    runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize tape fuel s = some true

/-- Partial decoders can leave both arithmetic constants unspecified. -/
def Observed (prog : Array VmInstr) (key claim : Digest64)
    (wire : ByteArray) (row : Array Goldilocks) : Prop :=
  ∃ value shift, ObservedAt prog key claim wire row value shift

/-- Carry both cells from the system decoder through key authentication,
shard and message decoding, and the first challenger transcript. -/
theorem observe_decoded {wire : ByteArray} {row : Array Goldilocks}
    {t : VmTape} {n g : Nat} {u : VmState} {sys : System Goldilocks Digest64}
    {vkMeta : V7VkDigestMeta}
    (ok : check prog = true)
    (run : runMicroVm prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize (n+1) t = some true)
    (hg : g < n+1) (hu : VmState.init.step < u.step) (pu : u.pc = 3624)
    (input : Hop3Phase1MemInv u.mem sys vkMeta)
    (sp : u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat Ram.CALL_STACK_BASE))
    (counter : u.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (Goldilocks.ofNat startHandle))
    (iv : DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk key)
    (cv : DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claim)
    (ru : runMicroVmFuel prog (hop3PubIoMap key claim) hop3Cdhz25ProdConfig.memSize t g u = some true)
    (hrow : decodeClaims wire = some #[row])
    (claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]) :
    ObservedAt prog key claim wire row (u.mem Ram.CONST_ONE) (u.mem Hop3ProdRam.constInv7) := by
  obtain ⟨_,_,_,first,_⟩ := checked ok
  obtain ⟨l,w,hl,hw,pw,⟨pre,tables,active,auth,digest,kbuf,cbuf,vbuf,stack,absorb,cost,keep⟩,rw'⟩ :=
    ProductionRom.through_first (sys := sys) (vkMeta := vkMeta) (innerVk := key)
      (claimDig := claim) (sp := Ram.CALL_STACK_BASE) first le_rfl (by decide) g u pu
      ⟨sp,handle_room input counter,input,iv,cv⟩ ru
  refine ⟨t,n,l,w,sys,vkMeta,pre,run,hl.trans hg,hu.trans hw,pw,
    keep _ (by unfold ObserveVk.authFrame ObserveVk.frame phase3SeedFrame; decide),
    keep _ (by unfold ObserveVk.authFrame ObserveVk.frame phase3SeedFrame; decide),
    tables,active,auth,digest,kbuf,cbuf,vbuf,stack,absorb,?_,wire_eq_or_mismatch hrow ?_,rw'⟩
  · rw [counter] at cost
    change _ ≤ (Goldilocks.ofNat startHandle).toNat + _ at cost
    rwa [Cryptix.CertiWHIR.Exec.Hop4AirSound.gl_toNat_ofNat_of_lt (by decide)] at cost
  · change (v7ClaimDigest64 (flattenShardClaims pre.headers)).toBytes = _
    rw [digest]
    exact claimEq

theorem observe {wire : ByteArray} {row : Array Goldilocks}
    (ok : check prog = true)
    (parse : Decoder prog key claim)
    (startOk : Started prog key claim)
    (hrow : decodeClaims wire = some #[row])
    (claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]) :
    Observed prog key claim wire row := by
  obtain ⟨t,n,f,s,fri,run,hf,hs,pc,init,cont⟩ := startOk
  obtain ⟨g,u,hg,hu,pu,⟨sys,vkMeta,_,input,sp,counter,iv,cv⟩,ru⟩ := parse t fri f s pc init cont
  exact ⟨_,_,observe_decoded ok run (hg.trans hf) (hs.trans hu) pu input sp counter iv cv ru hrow claimEq⟩

/-- Full-width claim binding through the first transcript. The system
decoder remains explicit. This result makes no assertion about the
unexecuted opening checks in the continuation. -/
theorem accepted_first {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {row : Array Goldilocks} {D : WhirQromX → Option WhirQromY}
    (ok : check prog = true) (installed : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (hrow : decodeClaims wire = some #[row])
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) hop3Cdhz25ProdConfig
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true)
    (parse : Decoder prog (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ Observed prog k c wire row) := by
  obtain ⟨pin,extracted⟩ := accepted_start ok installed accept
  refine ⟨pin,extracted.imp_right fun startupOk => observe ok parse startupOk hrow ?_⟩
  obtain ⟨_,_,_,⟨rows,hrows,hclaim⟩,_⟩ := accepted_v2_dispatch installed
  rw [Option.some.inj (hrows.symm.trans hrow)] at hclaim
  exact Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes? hclaim

/-- info: 'Ix.Cert.Whir.V7Rom.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked

/-- info: 'Ix.Cert.Whir.V7Rom.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms start

/-- info: 'Ix.Cert.Whir.V7Rom.accepted_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_start

/-- info: 'Ix.Cert.Whir.V7Rom.observe_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observe_decoded

/-- info: 'Ix.Cert.Whir.V7Rom.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observe

/-- info: 'Ix.Cert.Whir.V7Rom.accepted_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_first

end Ix.Cert.Whir.V7Rom

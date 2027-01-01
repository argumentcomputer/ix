import Ix.Cert.Aggr.V7ChildSource
import MultiStark.FixedIxvmKeyV7
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.Whir.FixedHopV7FullSound

/-! # Shared Interfaces for `FixedHopV7Full` / `FixedIxvmKeyV7` Soundness

Value and heap representation predicates over `Aiur.Generic.SourceSemantics` for
Protocol `v7` (`GoldilocksExt5` + `BLAKE2b-512` + Stage-1 pinning), together with
the five module-boundary contracts separating narrow primitive overrides, fixed-key
tables and policy parity, OOD/batch policy checks, PCS/challenger verification,
and root composition.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.Hop25

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 PrunedPaths)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark (baseToFp)
open _root_.MultiStark.FixedIxvmKey
  (ParsedIxvmKey SysNodeData SysLookupData SysCircuitData LookupSpan CircuitSpan
   FlatIxvmTables digestWords circuitHasUnsegmentedRom)
open _root_.MultiStark.V7.PureVerifierV7 (DecodedV7Key V7RomPolicy v7MaxLogDegree)

abbrev F := _root_.MultiStark.F
abbrev Val := SourceValue F
abbrev Calls := List (Call F)
abbrev W (s : Source F) := s.world
abbrev P3Digest64 := Cryptix.CertiFRI.P3.Digest64
abbrev B2Digest64 := Cryptix.CertiBlake2b.Digest64
abbrev B2Block := Cryptix.CertiBlake2b.Block
abbrev PrunedPath64 := PrunedPaths P3Digest64
abbrev V7Batch := Cryptix.CertiFRI.Stark.PinnedBatchProof Goldilocks GoldilocksExt5 P3Digest64 PrunedPath64 PrunedPath64
abbrev V7ShardHeader := Cryptix.CertiFRI.Stark.ShardHeader Goldilocks P3Digest64
abbrev V7BatchMessage := Cryptix.CertiFRI.Stark.BatchMessage Goldilocks
abbrev V7ShardProof := Cryptix.CertiFRI.Stark.Proof Goldilocks GoldilocksExt5 P3Digest64 PrunedPath64 PrunedPath64
abbrev V7FriProof := Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt5 P3Digest64 PrunedPath64 PrunedPath64
abbrev V7BatchOpening := Cryptix.CertiFRI.BatchOpening Goldilocks PrunedPath64
abbrev V7CommitStep := Cryptix.CertiFRI.CommitPhaseStep GoldilocksExt5 PrunedPath64

/-! ## 1. Aiur Generic Types and Representation Predicates -/

def listTy (ty : Generic.Ty) : Generic.Ty := .ptr (.named "Lists::Node" [ty])
def listNodeSym (ty : Generic.Ty) : String := (Instance.mk "Lists::Node" [ty]).symbol

abbrev u64Ty : Generic.Ty := .array .field 8
abbrev u64pTy : Generic.Ty := .array .field 2
abbrev ext5Ty : Generic.Ty := .array .field 5
abbrev digest64Ty : Generic.Ty := .array u64Ty 8
abbrev digest64PTy : Generic.Ty := .ptr digest64Ty
abbrev merkleCap64Ty : Generic.Ty := listTy digest64PTy
abbrev shardHeaderTy : Generic.Ty := .named "ProofDeserializeV7::ShardHeaderV7" []
abbrev batchMessageTy : Generic.Ty := .named "ProofDeserializeV7::BatchMessageV7" []
abbrev batchOpeningTy : Generic.Ty := .named "ProofDeserializeV7::BatchMultiOpeningV7" []
abbrev commitStepTy : Generic.Ty := .named "ProofDeserializeV7::CommitPhaseMultiStepV7" []
abbrev proofV7Ty : Generic.Ty := .named "ProofDeserializeV7::ProofV7" []
abbrev optIdxTy : Generic.Ty := .named "SystemDeserializeV7::OptIdxV7" []

inductive RepList {α : Type} (ty : Generic.Ty) (R : Heap F → α → Val → Prop) (h : Heap F) :
    List α → Val → Prop
  | nil {v : Val} (hld : loadValue h v = .ok (.construct (listNodeSym ty) "Nil" [])) :
      RepList ty R h [] v
  | cons {v xw tail : Val} {x : α} {xs : List α}
      (hld : loadValue h v = .ok (.construct (listNodeSym ty) "Cons" [xw, tail]))
      (hhead : R h x xw) (htail : RepList ty R h xs tail) :
      RepList ty R h (x :: xs) v

theorem RepList.mono {α : Type} {ty : Generic.Ty} {R : Heap F → α → Val → Prop}
    {h h' : Heap F} {xs : List α} {v : Val} (hext : Heap.Extends h h')
    (hR : ∀ {x u}, R h x u → R h' x u) (rep : RepList ty R h xs v) :
    RepList ty R h' xs v := by
  induction rep with
  | nil hld => exact .nil (hext.loadValue_eq hld)
  | cons hld hh _ ih => exact .cons (hext.loadValue_eq hld) (hR hh) ih

def u64Byte (w : UInt64) (i : Nat) : Val := .field ((w.toNat / 256 ^ i % 256 : Nat) : F)

def u64Val (w : UInt64) : Val :=
  .tuple [u64Byte w 0, u64Byte w 1, u64Byte w 2, u64Byte w 3,
          u64Byte w 4, u64Byte w 5, u64Byte w 6, u64Byte w 7]

def wordPVal (w : UInt64) : Val :=
  .tuple [.field ((w.toNat % 4294967296 : Nat) : F), .field ((w.toNat / 4294967296 : Nat) : F)]

def block128PVal (b : B2Block) : Val :=
  .tuple [wordPVal b.m0, wordPVal b.m1, wordPVal b.m2, wordPVal b.m3,
          wordPVal b.m4, wordPVal b.m5, wordPVal b.m6, wordPVal b.m7,
          wordPVal b.m8, wordPVal b.m9, wordPVal b.m10, wordPVal b.m11,
          wordPVal b.m12, wordPVal b.m13, wordPVal b.m14, wordPVal b.m15]

def ext5Val (e : GoldilocksExt5) : Val :=
  .tuple [.field (baseToFp e.c0), .field (baseToFp e.c1), .field (baseToFp e.c2),
          .field (baseToFp e.c3), .field (baseToFp e.c4)]

/-- In-memory `Digest64`, definitionally aligned with `FixedHopV7FullSound.digest64`. -/
def digest64Val (d : P3Digest64) : Val := FixedHopV7FullSound.digest64 d.toBytes

def addr64Val (d : ByteArray) : Val :=
  .tuple (List.ofFn fun i : Fin 64 => .field ((d.data.getD i.val 0).toNat : F))

def sysNodeVal : SysNodeData → Val
  | .const c => .construct "SystemDeserializeV7::SysNodeV7" "Const" [.field (c : F)]
  | .var s o c => .construct "SystemDeserializeV7::SysNodeV7" "Var" [.field (s : F), .field (o : F), .field (c : F)]
  | .publicInput idx => .construct "SystemDeserializeV7::SysNodeV7" "Public" [.field (idx : F)]
  | .isFirstRow => .construct "SystemDeserializeV7::SysNodeV7" "IsFirstRow" []
  | .isLastRow => .construct "SystemDeserializeV7::SysNodeV7" "IsLastRow" []
  | .isTransition => .construct "SystemDeserializeV7::SysNodeV7" "IsTransition" []
  | .add a b => .construct "SystemDeserializeV7::SysNodeV7" "Add" [.field (a : F), .field (b : F)]
  | .sub a b => .construct "SystemDeserializeV7::SysNodeV7" "Sub" [.field (a : F), .field (b : F)]
  | .mul a b => .construct "SystemDeserializeV7::SysNodeV7" "Mul" [.field (a : F), .field (b : F)]
  | .neg a => .construct "SystemDeserializeV7::SysNodeV7" "Neg" [.field (a : F)]

def circuitMetaVal (c : SysCircuitData) (span : CircuitSpan) (prepOpt : Option Nat) : Val :=
  .tuple [.field (span.nodeBase : F), .field (c.nodes.size : F),
          .field (span.zeroBase : F), .field (c.zeros.size : F),
          .field (c.maxConstraintDegree : F), .field (span.lookupBase : F),
          .field (c.lookups.size : F), .field (c.lookupGroupSize : F),
          .field (c.mainWidth : F), .field (c.preprocessedWidth : F),
          .field (c.preprocessedHeight : F), .field (c.stage2WidthV7 : F),
          .field ((match prepOpt with | none => 0 | some idx => idx + 1 : Nat) : F)]

def lookupMetaVal (lk : LookupSpan) : Val :=
  .tuple [.field (lk.multiplicity : F), .field (lk.argBase : F), .field (lk.argCount : F)]

def optIdxVal : Option Nat → Val
  | none => .construct "SystemDeserializeV7::OptIdxV7" "NoIdx" []
  | some idx => .construct "SystemDeserializeV7::OptIdxV7" "SomeIdx" [.field (idx : F)]

def RepU8 (b : UInt8) (v : Val) : Prop := v = .field (b.toNat : F)
def RepBool (b : Bool) (v : Val) : Prop := v = .field (if b then 1 else 0)
def RepU8Nat (n : Nat) (v : Val) : Prop := n < 256 ∧ v = .field (n : F)
def RepU64 (w : UInt64) (v : Val) : Prop := v = u64Val w
def RepWordP (w : UInt64) (v : Val) : Prop := v = wordPVal w
def RepU64p (x : Goldilocks) (v : Val) : Prop := v = wordPVal x.val
def RepBlock128P (b : B2Block) (v : Val) : Prop := v = block128PVal b
def RepField (x : Goldilocks) (v : Val) : Prop := v = .field (baseToFp x)
def RepExt5 (e : GoldilocksExt5) (v : Val) : Prop := v = ext5Val e
def RepDigest64 (d : P3Digest64) (v : Val) : Prop := v = digest64Val d
def RepDigest64P (h : Heap F) (d : P3Digest64) (v : Val) : Prop := loadValue h v = .ok (digest64Val d)
def RepAddr64Ref (h : Heap F) (d : ByteArray) (v : Val) : Prop := d.size = 64 ∧ loadValue h v = .ok (addr64Val d)
def RepMerkleCap64 (h : Heap F) (d : P3Digest64) (v : Val) : Prop := RepList digest64PTy RepDigest64P h [d] v
def RepOptMerkleCap64 (h : Heap F) (od : Option P3Digest64) (v : Val) : Prop := RepList digest64PTy RepDigest64P h od.toList v
def RepBytes (h : Heap F) (bs : ByteArray) (v : Val) : Prop := RepList .field (fun _ b u => RepU8 b u) h bs.data.toList v
def RepClaimRowV7 (h : Heap F) (row : Array Goldilocks) (v : Val) : Prop := RepList u64Ty (fun _ x u => RepU64 x.val u) h row.toList v
def RepClaimsV7 (h : Heap F) (claims : Array (Array Goldilocks)) (v : Val) : Prop := RepList (listTy u64Ty) RepClaimRowV7 h claims.toList v
def RepBoolList (h : Heap F) (bs : Array Bool) (v : Val) : Prop := RepList .field (fun _ b u => RepBool b u) h bs.toList v
def RepLogDegrees (h : Heap F) (lds : Array Nat) (v : Val) : Prop := RepList .field (fun _ n u => RepU8Nat n u) h lds.toList v
def RepU64pList (h : Heap F) (xs : Array Goldilocks) (v : Val) : Prop := RepList u64pTy (fun _ x u => RepU64p x u) h xs.toList v
def RepExt5List (h : Heap F) (xs : Array GoldilocksExt5) (v : Val) : Prop := RepList ext5Ty (fun _ e u => RepExt5 e u) h xs.toList v
def RepExt5Matrix (h : Heap F) (m : Array (Array GoldilocksExt5)) (v : Val) : Prop := RepList (listTy ext5Ty) RepExt5List h m.toList v
def RepOpenedRound5 (h : Heap F) (r : Array (Array (Array GoldilocksExt5))) (v : Val) : Prop := RepList (listTy (listTy ext5Ty)) RepExt5Matrix h r.toList v
def RepSysNodeV7 (nd : SysNodeData) (v : Val) : Prop := v = sysNodeVal nd
def RepCircuitMetaV7 (c : SysCircuitData) (span : CircuitSpan) (prepOpt : Option Nat) (v : Val) : Prop := v = circuitMetaVal c span prepOpt
def RepLookupMetaV7 (lk : LookupSpan) (v : Val) : Prop := v = lookupMetaVal lk
def RepOptIdxV7 (oi : Option Nat) (v : Val) : Prop := v = optIdxVal oi

def RepPreprocessedOptV7 (h : Heap F) (prep : Array (Array (Array GoldilocksExt5))) (v : Val) : Prop :=
  (prep.isEmpty ∧ v = .construct "ProofDeserializeV7::PreprocessedOptV7" "NoPreprocessed" []) ∨
  (∃ rv, v = .construct "ProofDeserializeV7::PreprocessedOptV7" "SomePreprocessed" [rv] ∧ RepOpenedRound5 h prep rv)

def RepShardHeaderV7 (h : Heap F) (hdr : V7ShardHeader) (v : Val) : Prop :=
  ∃ vAct vCap vLds vClaims,
    v = .construct "ProofDeserializeV7::ShardHeaderV7" "Mk" [vAct, vCap, vLds, vClaims] ∧
    RepBoolList h hdr.active vAct ∧ RepMerkleCap64 h hdr.stage1Commit vCap ∧
    RepLogDegrees h hdr.logDegrees vLds ∧ RepClaimsV7 h hdr.claims vClaims

def RepBatchMessageV7 (h : Heap F) (msg : V7BatchMessage) (v : Val) : Prop :=
  ∃ vArgs vMult,
    v = .construct "ProofDeserializeV7::BatchMessageV7" "Mk" [vArgs, vMult] ∧
    RepClaimRowV7 h msg.args vArgs ∧ RepU64 msg.multiplicity.val vMult

def RepCommitmentsV7 (h : Heap F) (s1 s2 q : P3Digest64) (v : Val) : Prop :=
  ∃ v1 v2 vq,
    v = .construct "ProofDeserializeV7::CommitmentsV7" "Mk" [v1, v2, vq] ∧
    RepMerkleCap64 h s1 v1 ∧ RepMerkleCap64 h s2 v2 ∧ RepMerkleCap64 h q vq

def RepBatchOpeningV7 (h : Heap F) (op : V7BatchOpening) (v : Val) : Prop :=
  ∃ vVals vProof,
    v = .construct "ProofDeserializeV7::BatchMultiOpeningV7" "Mk" [vVals, vProof] ∧
    RepList (listTy (listTy u64pTy))
      (fun h m u => RepList (listTy u64pTy) RepU64pList h m.toList u)
      h op.openedValues.toList vVals ∧
    RepList digest64PTy RepDigest64P h op.openingProof.siblingHashes.toList vProof

def RepCommitStepV7 (h : Heap F) (step : V7CommitStep) (v : Val) : Prop :=
  ∃ vLa vSibs vProof,
    v = .construct "ProofDeserializeV7::CommitPhaseMultiStepV7" "Mk" [vLa, vSibs, vProof] ∧
    RepU8Nat step.logArity vLa ∧ RepExt5Matrix h step.siblingValues vSibs ∧
    RepList digest64PTy RepDigest64P h step.openingProof.siblingHashes.toList vProof

def RepFriProofV7 (h : Heap F) (fp : V7FriProof) (v : Val) : Prop :=
  ∃ vComms vCpow vIn vSteps vFinal vQpow,
    v = .construct "ProofDeserializeV7::FriProofV7" "Mk" [vComms, vCpow, vIn, vSteps, vFinal, vQpow] ∧
    RepList merkleCap64Ty RepMerkleCap64 h fp.commitPhaseCommits.toList vComms ∧
    RepClaimRowV7 h fp.commitPowWitnesses vCpow ∧
    RepList batchOpeningTy RepBatchOpeningV7 h fp.inputOpenings.toList vIn ∧
    RepList commitStepTy RepCommitStepV7 h fp.commitPhaseOpenings.toList vSteps ∧
    RepExt5List h fp.finalPoly vFinal ∧ RepU64 fp.queryPowWitness.val vQpow

def RepShardProofV7 (h : Heap F) (p : V7ShardProof) (v : Val) : Prop :=
  ∃ vAct vComms vAccs vLds vOpen vQ vPrep vS1 vS2,
    v = .construct "ProofDeserializeV7::ProofV7" "Mk" [vAct, vComms, vAccs, vLds, vOpen, vQ, vPrep, vS1, vS2] ∧
    RepBoolList h p.active vAct ∧
    RepCommitmentsV7 h p.stage1Commit p.stage2Commit p.quotientCommit vComms ∧
    RepExt5List h p.intermediateAccumulators vAccs ∧ RepLogDegrees h p.logDegrees vLds ∧
    RepFriProofV7 h p.openingProof vOpen ∧ RepOpenedRound5 h p.quotientOpened vQ ∧
    RepPreprocessedOptV7 h p.preprocessedOpened vPrep ∧
    RepOpenedRound5 h p.stage1Opened vS1 ∧ RepOpenedRound5 h p.stage2Opened vS2

def RepBatchV7 (h : Heap F) (pb : V7Batch) (v : Val) : Prop :=
  ∃ vHdrs vMsgs vProofs vPinned,
    v = .construct "ProofDeserializeV7::BatchV7" "Mk" [vHdrs, vMsgs, vProofs, vPinned] ∧
    RepList shardHeaderTy RepShardHeaderV7 h pb.batch.preamble.headers.toList vHdrs ∧
    RepList batchMessageTy RepBatchMessageV7 h pb.batch.preamble.messages.toList vMsgs ∧
    RepList proofV7Ty RepShardProofV7 h pb.batch.proofs.toList vProofs ∧
    RepOpenedRound5 h pb.pinned vPinned

def RepChallengerV7 (h : Heap F) (ch : Cryptix.CertiFRI.P3.V7.V7Challenger) (v : Val) : Prop :=
  ch.absorbDomain = .v7TranscriptAbsorbBatch ∧
  ch.squeezeDomain = .v7TranscriptSqueezeBatch ∧
  ch.outPos ≤ 8 ∧ ch.outWords.size ≤ 8 ∧
  ∃ vRound vState vPending vSqzCtr vSqzBuf bufD,
    v = .construct "ChallengerV7::V7Ch" "Mk"
      [vRound, vState, vPending, .field (if ch.pending.size == 0 then 0 else 1),
       vSqzCtr, vSqzBuf, .field (ch.outPos : F)] ∧
    RepU64 ch.round vRound ∧ RepDigest64P h ch.state vState ∧
    RepBytes h ch.pending vPending ∧ RepU64 ch.squeezeCtr vSqzCtr ∧
    RepDigest64P h bufD vSqzBuf ∧
    (ch.outPos < 8 → ch.outWords = Cryptix.CertiFRI.P3.V7.digest64Words bufD)

theorem RepDigest64P.mono {h h' : Heap F} {d : P3Digest64} {v : Val}
    (hext : Heap.Extends h h') (rep : RepDigest64P h d v) : RepDigest64P h' d v :=
  hext.loadValue_eq rep

/-! ## 2. Trace Sampling and Cursor-Arithmetic Bounds -/

def isNonCanonGlLtPCall (c : Call F) : Prop :=
  c.name = "Goldilocks::gl_lt_p" ∧ ¬ ∃ x : Goldilocks, c.args = [u64Val x.val]

/-- Every contiguous run of non-canonical `Goldilocks::gl_lt_p` calls in `calls` has length
strictly below `fuel`, matching `V7Challenger.sampleExt5Aux fuel`. -/
def SampleBoundV7 (fuel : Nat) (calls : Calls) : Prop :=
  ∀ (pfx run sfx : Calls),
    calls.filter (fun c => c.name == "Goldilocks::gl_lt_p") = pfx ++ run ++ sfx →
    (∀ c ∈ run, isNonCanonGlLtPCall c) → run.length < fuel

theorem SampleBoundV7.append_left {fuel : Nat} {a b : Calls} (h : SampleBoundV7 fuel (a ++ b)) :
    SampleBoundV7 fuel a := fun pfx run sfx heq hrun =>
  h pfx run (sfx ++ b.filter (fun c => c.name == "Goldilocks::gl_lt_p"))
    (by simp only [List.filter_append, heq, List.append_assoc]) hrun

theorem SampleBoundV7.append_right {fuel : Nat} {a b : Calls} (h : SampleBoundV7 fuel (a ++ b)) :
    SampleBoundV7 fuel b := fun pfx run sfx heq hrun =>
  h (a.filter (fun c => c.name == "Goldilocks::gl_lt_p") ++ pfx) run sfx
    (by simp only [List.filter_append, heq, List.append_assoc]) hrun

theorem SampleBoundV7.of_cons {fuel : Nat} {c : Call F} {cs : Calls} (h : SampleBoundV7 fuel (c :: cs)) :
    SampleBoundV7 fuel cs := SampleBoundV7.append_right (a := [c]) h

/-- Bounds total call count and cursor/length `.field` arguments of IO, deserialization,
and stream-hashing calls below `bound` (leaving field challenges unconstrained). -/
def FieldArgsBoundedV7 (calls : Calls) (bound : Nat) : Prop :=
  calls.length < bound ∧
  ∀ c ∈ calls,
    (c.name.startsWith "ProofDeserializeV7::read_" ∨
     c.name = "StarkIO::read_byte_stream" ∨
     c.name = "ChallengerV7::hash_stream_loop" ∨
     c.name = "ChallengerV7::hash_ext5_loop" ∨
     c.name = "ChallengerV7::hash_ext5_tail") →
    ∀ x : F, Value.field x ∈ c.args → x.val < bound

theorem FieldArgsBoundedV7.append_left {a b : Calls} {bound : Nat}
    (h : FieldArgsBoundedV7 (a ++ b) bound) : FieldArgsBoundedV7 a bound :=
  ⟨Nat.lt_of_le_of_lt (by simp) h.1, fun c hc => h.2 c (List.mem_append_left b hc)⟩

theorem FieldArgsBoundedV7.append_right {a b : Calls} {bound : Nat}
    (h : FieldArgsBoundedV7 (a ++ b) bound) : FieldArgsBoundedV7 b bound :=
  ⟨Nat.lt_of_le_of_lt (by simp) h.1, fun c hc => h.2 c (List.mem_append_right a hc)⟩

theorem FieldArgsBoundedV7.of_cons {c : Call F} {cs : Calls} {bound : Nat}
    (h : FieldArgsBoundedV7 (c :: cs) bound) : FieldArgsBoundedV7 cs bound :=
  FieldArgsBoundedV7.append_right (a := [c]) h

/-! ## 3. The Five Module-Boundary Contracts -/

/-- Interface 1: `MmcsV7::b2_compress_p` refines `Cryptix.CertiBlake2b.compress`
(covering both wide `MmcsV7` and narrow `FixedHopV7Full` overrides). -/
def B2CompressSpec (s : Source F) : Prop :=
  ∀ {h h' : Heap F} {hState : B2Digest64} {blk : B2Block} {tLo isLast : F}
    {vh vm r : Val} {calls : Calls},
    RepDigest64 (toP3Digest hState) vh → RepBlock128P blk vm →
    ObsFn (W s) "MmcsV7::b2_compress_p" [vh, vm, .field tLo, .field isLast] h r h' calls →
    tLo.val < 4294967296 ∧
    RepDigest64 (toP3Digest (Cryptix.CertiBlake2b.compress hState blk
      (UInt64.ofNat tLo.val) 0 (decide (isLast ≠ 0)))) r ∧
    Heap.Extends h h' ∧ (∀ c ∈ calls, c.name ≠ "Goldilocks::gl_lt_p")

/-- Exact base-by-extension dot product `acc + Σ x_j · w_j` in `GoldilocksExt5`. -/
def dotBaseExt5 : List Goldilocks → List GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, w :: ws, acc => dotBaseExt5 xs ws (acc.add ((GoldilocksExt5.embed x).mul w))

/-- Interface 2: `PcsV7::ro_dot_base8` refines `dotBaseExt5`
(covering both the 8-way `PcsV7` and 1-step `FixedHopV7Full` overrides). -/
def RoDotBase8Spec (s : Source F) : Prop :=
  ∀ {h h' : Heap F} {xs : List Goldilocks} {ws : List GoldilocksExt5} {acc : GoldilocksExt5}
    {len : F} {vxs vws vacc r : Val} {calls : Calls},
    RepList u64pTy (fun _ x u => RepU64p x u) h xs vxs →
    RepList ext5Ty (fun _ w u => RepExt5 w u) h ws vws → RepExt5 acc vacc →
    ObsFn (W s) "PcsV7::ro_dot_base8" [vxs, vws, vacc, .field len] h r h' calls →
    xs.length ≤ ws.length ∧
    r = .tuple [ext5Val (dotBaseExt5 xs ws acc), .field (len + (xs.length : F))] ∧ h' = h

/-- Interface 3: `ProofDeserializeV7::read_u64p_vec_n` reads `n` canonical `U64P` elements
and advances the byte offset by `8 * n` (covering both 4-way and 1-step overrides). -/
def ReadU64pVecNSpec (s : Source F) : Prop :=
  ∀ {h h' : Heap F} {i : F} {n : Nat} {r : Val} {calls : Calls},
    n < 4294967296 →
    ObsFn (W s) "ProofDeserializeV7::read_u64p_vec_n" [.field i, .field (n : F)] h r h' calls →
    ∃ (xs : Array Goldilocks) (vxs : Val),
      xs.size = n ∧ r = .tuple [vxs, .field (i + ((8 * n : Nat) : F))] ∧
      RepU64pList h' xs vxs ∧ Heap.Extends h h'

def flatTables (pk : ParsedIxvmKey) : FlatIxvmTables :=
  FlatIxvmTables.ofParsedV7 pk ByteArray.empty

def sysNodeToCertiNode : SysNodeData → Cryptix.CertiFRI.Stark.Node Goldilocks
  | .const c => .const (Goldilocks.ofNat c)
  | .var src off col =>
      .var ⟨match src with | 0 => .preprocessed | 1 => .main | _ => .stage2, off != 0, col⟩
  | .publicInput idx => .pub idx
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

def sysCircuitToCertiCircuit (c : SysCircuitData) : Cryptix.CertiFRI.Stark.Circuit Goldilocks where
  graph := ⟨c.nodes.map sysNodeToCertiNode, c.zeros, c.lookups.map fun lk => ⟨lk.multiplicity, lk.args⟩⟩
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := c.stage2WidthV7
  lookupGroupSize := c.lookupGroupSize
  constraintCount := c.constraintCountV7
  maxConstraintDegree := c.maxConstraintDegree

def bytes8ToU64 (row : Array Nat) : UInt64 :=
  UInt64.ofNat (
    row.getD 0 0 + 256 * row.getD 1 0 + 65536 * row.getD 2 0 + 16777216 * row.getD 3 0 +
    4294967296 * row.getD 4 0 + 1099511627776 * row.getD 5 0 +
    281474976710656 * row.getD 6 0 + 72057594037927936 * row.getD 7 0)

/-- Interface 4a: structural correspondence between `ParsedIxvmKey` and `DecodedV7Key`. -/
structure KeyMatchesDecoded (pk : ParsedIxvmKey) (k : DecodedV7Key) : Prop where
  vkDigest : pk.vkDigestBytes = k.vkDigest64.toBytes
  fri : k.sys.fri = ⟨pk.params.logBlowup, pk.params.logFinalPolyLen, pk.params.maxLogArity,
    pk.params.numQueries, pk.params.commitPowBits, pk.params.queryPowBits⟩
  capHeight : pk.params.capHeight = 0
  maxLogDegree : k.sys.maxLogDegree = v7MaxLogDegree pk.params.logBlowup false
  circuits : k.sys.circuits = pk.circuits.map sysCircuitToCertiCircuit
  prepCommit : pk.preprocessedCommit = k.sys.preprocessedCommit.map Cryptix.CertiFRI.P3.Digest64.toBytes
  prepIndices : pk.preprocessedIndices = k.sys.preprocessedIndices
  seed : k.seed =
    "multi-stark/v7".toUTF8 ++
      ⟨(Cryptix.CertiFRI.P3.Wire.encU8 1 ++ Cryptix.CertiFRI.P3.Wire.encU64 5 ++
        Cryptix.CertiFRI.P3.Wire.encU8 1 ++ Cryptix.CertiFRI.P3.Wire.encU64 3 ++
        Cryptix.CertiFRI.P3.Wire.encU8 1 ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.logBlowup ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.capHeight ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.logFinalPolyLen ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.maxLogArity ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.numQueries ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.commitPowBits ++
        Cryptix.CertiFRI.P3.Wire.encU64 pk.params.queryPowBits).toArray⟩
  nodesWf : ∀ c ∈ pk.circuits,
    (∀ i (hi : i < c.nodes.size), match c.nodes[i] with
      | .const v => v < Goldilocks.order
      | .var src off _ => src ≤ 2 ∧ off ≤ 1
      | .add a b | .sub a b | .mul a b => a < i ∧ b < i
      | .neg a => a < i
      | _ => True) ∧
    (∀ z ∈ c.zeros, z < c.nodes.size) ∧
    (∀ lk ∈ c.lookups, lk.multiplicity < c.nodes.size ∧ ∀ a ∈ lk.args, a < c.nodes.size)

/-- Exact `FixedIxvmKeyV7::DIGEST_0..15` constant bindings for a 64-byte B2M16 digest. -/
def FixedDigestSpec (s : Source F) (digestBytes : ByteArray) : Prop :=
  digestBytes.size = 64 ∧
  ∀ i : Fin 16,
    s.world.constant s!"FixedIxvmKeyV7::DIGEST_{i.val}" .field =
      .ok (.literal (((digestWords digestBytes).getD i.val 0 : Nat) : F))

/-- Interface 4b: lookup and constant contract of the populated `FixedIxvmKeyV7` module. -/
structure FixedTablesSpec (s : Source F) (pk : ParsedIxvmKey) : Prop where
  nodesSize : (flatTables pk).nodes.size < 67108864
  idsSize : (flatTables pk).ids.size < 33554432
  lookupsSize : (flatTables pk).lookups.size < 4294967296
  circuitsSize : pk.circuits.size < 65536
  tlimbsSize : (flatTables pk).tlimbs.size < 4294967296
  getNode : ∀ {h h' : Heap F} {idx : Nat} {r : Val} {calls : Calls} (hi : idx < (flatTables pk).nodes.size),
    ObsFn (W s) "FixedIxvmKeyV7::get_node" [.field (idx : F)] h r h' calls →
    RepSysNodeV7 (flatTables pk).nodes[idx] r ∧ h' = h
  getId : ∀ {h h' : Heap F} {idx : Nat} {r : Val} {calls : Calls} (hi : idx < (flatTables pk).ids.size),
    ObsFn (W s) "FixedIxvmKeyV7::get_id" [.field (idx : F)] h r h' calls →
    r = .field ((flatTables pk).ids[idx] : F) ∧ h' = h
  keyCircuit : ∀ {h h' : Heap F} {ci : Nat} {r : Val} {calls : Calls} (hc : ci < pk.circuits.size),
    ObsFn (W s) "FixedIxvmKeyV7::key_circuit" [.field (ci : F)] h r h' calls →
    RepCircuitMetaV7 pk.circuits[ci] ((flatTables pk).circuitSpans.getD ci default)
      (pk.preprocessedIndices.getD ci none) r ∧ h' = h
  keyLookup : ∀ {h h' : Heap F} {idx : Nat} {r : Val} {calls : Calls} (hl : idx < (flatTables pk).lookups.size),
    ObsFn (W s) "FixedIxvmKeyV7::key_lookup" [.field (idx : F)] h r h' calls →
    RepLookupMetaV7 (flatTables pk).lookups[idx] r ∧ h' = h
  fixedTlimbs : ∀ {h h' : Heap F} {i rem : Nat} {r : Val} {calls : Calls},
    i + rem ≤ (flatTables pk).tlimbs.size →
    ObsFn (W s) "FixedIxvmKeyV7::fixed_tlimbs" [.field (i : F), .field (rem : F)] h r h' calls →
    RepList u64Ty (fun _ w u => RepU64 w u) h'
      ((((flatTables pk).tlimbs.toList.drop i).take rem).map bytes8ToU64) r ∧ Heap.Extends h h'
  fixedPrepCap : ∀ {h h' : Heap F} {r : Val} {calls : Calls},
    ObsFn (W s) "FixedIxvmKeyV7::fixed_prep_cap" [] h r h' calls →
    (match pk.preprocessedCommit with
     | none => RepOptMerkleCap64 h' none r
     | some cap => ∀ d : P3Digest64, d.toBytes = cap → RepOptMerkleCap64 h' (some d) r) ∧
    Heap.Extends h h'
  constCircuits : s.world.constant "FixedIxvmKeyV7::CIRCUITS" .field = .ok (.literal (pk.circuits.size : F))
  constTlimbs : s.world.constant "FixedIxvmKeyV7::TLIMBS" .field = .ok (.literal ((flatTables pk).tlimbs.size : F))
  constHasCommit : s.world.constant "FixedIxvmKeyV7::HAS_COMMIT" .field = .ok (.literal ((flatTables pk).hasCommit : F))
  constHasUnsegRom : s.world.constant "FixedIxvmKeyV7::HAS_UNSEG_ROM" .field =
    .ok (.literal (if pk.circuits.any circuitHasUnsegmentedRom then 1 else 0))
  constMsgLen : s.world.constant "FixedIxvmKeyV7::MSG_LEN" .field =
    .ok (.literal ((pk.circuits.foldl (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3 : Nat) : F))
  constParams0 : s.world.constant "FixedIxvmKeyV7::PARAMS_0" .field = .ok (.literal (pk.params.logBlowup : F))
  constParams1 : s.world.constant "FixedIxvmKeyV7::PARAMS_1" .field = .ok (.literal (pk.params.capHeight : F))
  constParams2 : s.world.constant "FixedIxvmKeyV7::PARAMS_2" .field = .ok (.literal (pk.params.logFinalPolyLen : F))
  constParams3 : s.world.constant "FixedIxvmKeyV7::PARAMS_3" .field = .ok (.literal (pk.params.maxLogArity : F))
  constParams4 : s.world.constant "FixedIxvmKeyV7::PARAMS_4" .field = .ok (.literal (pk.params.numQueries : F))
  constParams5 : s.world.constant "FixedIxvmKeyV7::PARAMS_5" .field = .ok (.literal (pk.params.commitPowBits : F))
  constParams6 : s.world.constant "FixedIxvmKeyV7::PARAMS_6" .field = .ok (.literal (pk.params.queryPowBits : F))
  constDigest : ∃ d : ByteArray, FixedDigestSpec s d

def fixedCircuitMemsegWidth? (c : SysCircuitData) : Option Nat :=
  c.lookups.findSome? fun lk =>
    if lk.args.size == 3 then
      match c.nodes[lk.args.getD 0 0]?, c.nodes[lk.args.getD 1 0]? with
      | some (SysNodeData.const 16), some (SysNodeData.const w) => some w
      | _, _ => none
    else none

def fixedSystemRomWidths (cs : Array SysCircuitData) : List Nat :=
  cs.toList.foldr (fun c tail =>
    match fixedCircuitMemsegWidth? c with
    | some w => if tail.contains w then tail else w :: tail
    | none => tail) []

def fixedNodeIsNegMainCur (c : SysCircuitData) (id : Nat) : Bool :=
  match c.nodes[id]? with
  | some (.neg inner) => match c.nodes[inner]? with | some (.var 1 0 _) => true | _ => false
  | _ => false

def fixedCircuitCallPulls (c : SysCircuitData) : Nat :=
  c.lookups.foldl (fun acc lk =>
    if lk.args.size > 0 && fixedNodeIsNegMainCur c lk.multiplicity then
      match c.nodes[lk.args.getD 0 0]? with
      | some (.const 1) | some (.const 2) => acc + 1
      | _ => acc
    else acc) 0

def fixedLookupRomPullWidth? (c : SysCircuitData) (lk : SysLookupData) : Option Nat :=
  let isNeg := match c.nodes[lk.multiplicity]? with
    | some (.neg _) => true
    | some (.sub z _) => match c.nodes[z]? with | some (.const 0) => true | _ => false
    | _ => false
  if isNeg && lk.args.size ≥ 3 then
    match c.nodes[lk.args.getD 0 0]?, c.nodes[lk.args.getD 1 0]? with
    | some (.const 2), some (.const w) => if w + 3 == lk.args.size then some w else none
    | _, _ => none
  else none

def fixedCircuitUnsegRomWidth? (c : SysCircuitData) : Option Nat :=
  match c.lookups[0]? with
  | none => none
  | some lk0 =>
      match fixedLookupRomPullWidth? c lk0 with
      | none => none
      | some w => if c.lookups.all (fun lk => fixedLookupRomPullWidth? c lk == some w) then some w else none

def fixedRomLanes (w : Nat) : Nat := if w ≤ 4 then 8 else if w ≤ 12 then 4 else 1

def fixedCallPullWeight (pulls : Nat) : Nat := if pulls == 0 then 1 else if pulls ≤ 16 then pulls else 0

def fixedCircuitRowWeight (c : SysCircuitData) : Nat :=
  match fixedCircuitMemsegWidth? c with
  | some w =>
      let k := fixedRomLanes w
      if c.lookups.size == k + 2 && c.mainWidth == 1 + k * (w + 2) then k else 1
  | none =>
      let wFn := fixedCallPullWeight (fixedCircuitCallPulls c)
      if c.preprocessedHeight == 0 then
        match fixedCircuitUnsegRomWidth? c with
        | some wRom =>
            let k := fixedRomLanes wRom
            if c.lookups.size == k && c.mainWidth == 1 + k * (wRom + 2) then max k wFn else wFn
        | none => wFn
      else wFn

/-- Interface 5: policy parity between `FixedIxvmKeyV7`'s fixed-table admission checks on `pk`
and a host `V7RomPolicy` `pol` on the decoded key `k`. -/
structure KeyPolicyParity (pk : ParsedIxvmKey) (k : DecodedV7Key) (pol : V7RomPolicy) : Prop where
  rowWeight : ∀ (i : Nat) (hpk : i < pk.circuits.size) (hk : i < k.sys.circuits.size),
    max 1 (pol.circuitRowWeight k.sys.circuits[i]) ≤ fixedCircuitRowWeight pk.circuits[i]
  romWidthsSub : ∀ w : Nat,
    w ∈ fixedSystemRomWidths pk.circuits → (pol.romWidths k.sys.circuits).contains w = true
  romWidthsLen : (fixedSystemRomWidths pk.circuits).length ≤ (pol.romWidths k.sys.circuits).size
  unsegRom : pol.hasUnsegmentedRom k.sys.circuits = true →
    pk.circuits.any circuitHasUnsegmentedRom = true
  noForbiddenMemseg : pol.hasForbiddenMemseg k.sys.circuits = false

end Ix.Cert.Whir.Hop25

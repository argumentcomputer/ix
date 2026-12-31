import IxCCAiur.Compression.Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
import Ix.Cert.ProgramBridge.OuterPinnedSourceSound
import Ix.Cert.ProgramBridge.SegOuterPinnedSourceSound
import Ix.Cert.ProgramBridge.SegOuterLinkKey
import Ix.Cert.MultiStark.Ep1Claim

/-!
# Multi-hop composition with a wide pinned first hop (`Refine.EndToEnd.WideFirstHopMultiHopE2E`)

The shipped `lean-tiling2-v1` ladder (`tools/ep1-tiling2/manifest.json`, `"hops": 4`) is

* hop 1: `CompressWrap::verify_root` of the WIDE `MultiStark.compressWrapProgram`, proved at the
  compact multi-arity FRI profile under a key with stage-1 pinning (`outer-meta.json`,
  `hop_pins[0]`, no tiling2 claim shape). The Rust wrapper builds it as a SEGMENTED one-shard
  batch backend with the FRI-aware lookup grouping
  (`crates/stark-verifier/src/compress_wrap.rs`, `Wrapper::new_with_fri_and_entry`), and every
  proof carries two memory-segment boundary messages per ROM width;
* hops 2 and 3: tiling2 `FixedHop(prev_vk)` hops under pinned keys;
* hop 4: the tiling2 `FixedHop(hop3_vk)` outer hop.

Every constructor of `CompressWrapNarrowHop` carries a tiling2 link, so the multi-hop combinators
of `CompressWrapMultiHopE2E` have no instance whose first hop has the 18-word claim of hop 1. This
file adds hops with that claim and the combinator over ladders that contain them:

* `CompressWrapWidePinnedHop`: a one-shard pinned multi-arity hop whose link is the wide
  `OuterLink` of an entry with two `[Field; 8]` parameters. Its per-hop soundness is
  `Ix.Cert.ProgramBridge.outerVerify_pinned_source_sound_bits_124` (124 bits, the same CertiFRI
  theorems and the same key checker as the tiling2 pinned hops). **This is not the shipped
  hop 1**: `OuterLink` is the UNSEGMENTED wide lowering (`lowerFullSystem … false …`, the 1-hop
  shrinker's shape) and the hop takes `hM0 : Pf.bounds.messages = 0`, so its verifier accepts no
  proof with boundary messages. It has the claim shape and the entry of the shipped hop 1, not
  its circuits.
* `WideStatedHop`: a hop with the same 18-word claim and mirror statement, given by its outer
  specification and its per-hop soundness. This is the slot for the segmented hop 1.
* `CompressWrapWideSegmentedPinnedHop`: the segmented counterpart of `CompressWrapWidePinnedHop`,
  replacing `OuterLink`, `hS1`, and `hM0` with `SegOuterLink` and `hS16 : Pf.bounds.shards ≤ 2 ^ 16`
  (allowing `Pf.bounds.messages > 0` with segmented ROM boundary messages), discharged at 124 bits
  by `Ix.Cert.ProgramBridge.segOuterVerify_pinned_source_sound_bits_124` and instantiated from the
  shipped hop-1 digest-pinned checks via `CompressWrapWideSegmentedPinnedHop.ofShippedHop1Checks`
  (`OuterTiling2ShippedLink.shippedHop1_segOuterLink_of_checks`).
* `WideStatedHopSegmented`: packages a `WideStatedHop` with its segmented multi-arity profile,
  key, and acceptance equivalence (`Pinned.proofMessagesBytes` + `segPreamblePolicyOk`), coercing
  to `LadderHop.stated` without modifying `LadderHop`'s constructors.
* `LadderHop`: a wide pinned hop, a stated hop or any `CompressWrapNarrowHop`, with
  `LadderHop.toBound`.
* `ladder_threeStage_multihop_heterogeneous_pcd_compose`: the heterogeneous three-stage
  combinator of `compressWrap_threeStage_multihop_heterogeneous_pcd_compose` over any
  `Fin (m + 1) → LadderHop`, with the same adversary model, the same `ChildKnowledgeAfter`
  assumption and the same bound shape (`workO / 2 ^ 123.7 + workI / 2 ^ 123 + ∑ κ`).
* `ladder_threeStage_multihop_heterogeneous_pcd_compose_segmented`,
  `shipped_wideSegmentedFirst_threeStage_multihop_heterogeneous_pcd_compose`,
  `shipped_wideSegmentedFirst_threeStage_4hop_heterogeneous_pcd_compose`, and
  `shipped_hop1_segmented_4hop_pcd_compose_of_checks`: the segmented Hop-1 multi-hop combinators
  composing a `WideStatedHopSegmented` / `CompressWrapWideSegmentedPinnedHop` (including the
  `836727cf...` digest-pinned hop-1 check bridge) with arbitrary or shipped tiling2 tails.
* `firstLadder h0 tail`: any first hop followed by shipped hops; the combinator applies to it
  as it stands.
* `shipped_wideFirst_threeStage_multihop_heterogeneous_pcd_compose` and its four-hop instance:
  the ladder shape (wide, shipped pinned or terminal hops …).

## The provider field, and where it is proved

`WideStatementRootMirrorProvider source entry retained` is the source refinement of the wide
`CompressWrap::verify_root` to `CompressWrapMirrorLenient`: the wide counterpart of
`StatementRootMirrorProvider`, which `ShippedOuterProgram.provider` discharges for the two NARROW
shipped programs (`StarkShrinkNarrowCompressWrapRefines`, `StarkShrinkNarrowFixedHopRefines`). It
is a statement about source execution only (no probability, no oracle). A
`CompressWrapWidePinnedHop` carries it as the field `prov`, for any source and entry. For the
shipped program it is proved in `Refine.EndToEnd.ShippedWideFirstHopE2E`
(`wideStatementRootMirrorProvider_of_matches`, from
`Refine.Outer.verify_root_compressWrap_wide_lenient`), and `ShippedWidePinnedHop` there is the hop
package without the field: use that file's combinators for the shipped ladder.

## The other fields of a wide hop are hypotheses too

As for every hop package of `CompressWrapMultiHopE2E`, the remaining fields of
`CompressWrapWidePinnedHop` (the link `LO`, `hdec`, `hsys`, `hkc`) are hypotheses on a key.
`Scripts/CheckWideHopPins.lean` evaluates their Boolean form on the pinned compact key Lean
derives for the wide `CompressWrap::verify_root` (`outerKeyOfCertOf`, the derivation
`outerLink_formalKey_of_checks` has a link for) and compares that key with
`hop_pins[0].vk_digest`: every Boolean holds and the digest differs. The difference is expected:
that derivation is unsegmented with the plain lookup regrouping, and the shipped key is segmented
with the FRI-aware one. The pinned hop-1 key is the key of no `OuterLink`.

What this file does not do. The four-stage and frontend variants are not restated. The lifting
to the live claim chain is in `ShippedWideFirstHopLiveClaimE2E`. As in
`CompressWrapMultiHopHeterogeneousPcdConclusion`, the hop specifications are bound existentially
in `LadderHeterogeneousPcdConclusion`, with their query counts and statements exposed and their
acceptance predicates not.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.WideFirstHopMultiHopE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
open Refine.EndToEnd.FrontendMultiHopE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

/-! ## The wide statement-root mirror and its provider -/

/-- **The refinement of a wide statement-root entry to its mirror** (see the module docstring;
proved for the shipped wide program by
`Refine.EndToEnd.ShippedWideFirstHopE2E.wideStatementRootMirrorProvider_of_matches`).
Every observed derivation of `entry [reserved, stmtDig]` from the empty heap in the
world of `source`, whose calls satisfy the field-argument bound on `retained`, satisfies
`CompressWrapMirrorLenient reserved stmtDig`. -/
structure WideStatementRootMirrorProvider (source : Aiur.Generic.Source Fp) (entry : String)
    (retained : String → Prop) : Prop where
  refines :
    ∀ {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp}
      {calls : List (Call Fp)},
      ObsFn source.world entry
        [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] []
        value heap calls →
      FieldArgsBoundedOn retained calls (2 ^ 39) →
      CompressWrapMirrorLenient reserved stmtDig

/-- **The statement-root mirror statement of a wide outer preamble**: for every two digests whose
18-word claim (`1`, the entry index, the words of `reserved`, the words of `stmtDig`) is the one
claim of the preamble, `CompressWrapMirrorLenient reserved stmtDig`. The wide counterpart of
`OuterTiling2CompressWrapMirrorLenientHolds`. -/
def OuterWideCompressWrapMirrorLenientHolds (idx : ℕ) (pre : BatchPreamble Goldilocks Digest) :
    Prop :=
  ∀ reserved stmtDig : Digest8,
    batchClaimsFp pre = [(1 : Fp) :: (idx : Fp) :: (List.ofFn reserved ++ List.ofFn stmtDig)] →
    CompressWrapMirrorLenient reserved stmtDig

/-- The source statement of a wide outer preamble and the provider give its mirror statement. -/
theorem outerSourceHolds_to_compressWrap_wide_lenient
    {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : OuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (prov : WideStatementRootMirrorProvider source entry L.cert.compiled.Retained)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) :
    OuterWideCompressWrapMirrorLenientHolds idx pre := by
  intro reserved stmtDig hclaims
  obtain ⟨value, heap, calls, hobs, -, hfb⟩ := h reserved stmtDig hclaims
  exact prov.refines hobs hfb

/-! ## The wide pinned hop -/

/-- **A one-shard pinned multi-arity hop with a wide link** (`stage1Pinning = true`,
`key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`, one shard, no messages). It has
the entry and the claim of hop 1 of the shipped ladder and not its circuits: `OuterLink` is the
unsegmented wide lowering, and the shipped hop 1 is a segmented batch whose proofs carry
boundary messages, which `hM0` excludes (see the module docstring; `WideStatedHop` is the slot
for that hop). The fields are those of `CompressWrapSinglePinnedHop` with the wide `OuterLink`
and `WideStatementRootMirrorProvider` in place of the tiling2 link, its retention check and
`StatementRootMirrorProvider`. -/
structure CompressWrapWidePinnedHop where
  source : Aiur.Generic.Source Fp
  entry : String
  idx : ℕ
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
    (tupleWords (widths := [8, 8]))
  prov : WideStatementRootMirrorProvider source entry LO.cert.compiled.Retained
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

private theorem div_pow124_le_rpow123_7' {x : ℝ} (hx : 0 ≤ x) :
    x / (2 : ℝ) ^ (124 : ℕ) ≤ x / (2 : ℝ) ^ (123.7 : ℝ) := by
  have hpow : (2 : ℝ) ^ (123.7 : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 124]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos (by norm_num) _) hpow

/-! ## A hop with the wide claim, given by its per-hop soundness -/

/-- **A statement-root hop with the wide 18-word claim, given by its outer specification and its
per-hop soundness.** The slot for a hop whose circuits are not those of `OuterLink`, such as the
segmented batch that is hop 1 of the shipped ladder.

* `idx` is the entry's callable number (word 1 of the claim), `vkBytes` the hop's key bytes
  (the next hop's target digest is their BLAKE3 hash);
* `spec` is the hop's outer specification (key setup, verifier, acceptance predicate), with the
  query counts `setupQueries` and `verifyQueries`, and its statement is the wide mirror statement
  `OuterWideCompressWrapMirrorLenientHolds idx` on the preamble of the pinned batch decoded from
  the proof bytes (`stmt_eq`);
* `load` is the per-query transcript load the hop's bounds are stated under, with `loadCap` a
  bound on it. A one-shard hop has `outerHopLoad` and `2`; a hop whose verifier admits up to `S`
  shards has a load that dominates `transcriptLoad .v6Batch (S + 1)` and the cap `S + 1`;
* `sound_124_of_transparent` and `sound_123_7` are the two per-hop bounds of `LadderHop.Bound`,
  in the experiment and with the work term of every other hop, for an adversary whose cost
  under `load` is at most `W`.

`WideStatedHop.ofSound124` builds one from the 124-bit bound alone. -/
structure WideStatedHop where
  idx : ℕ
  vkBytes : ByteArray
  AttO : Type
  setupQueries : ℕ
  verifyQueries : ℕ
  isTransparent : Bool
  load : DomainSep.KeyedInput → ℕ
  loadCap : ℕ
  load_le : ∀ x, load x ≤ loadCap
  spec : ThreeStageOuterSpec Digest AttO
  setupQ_eq : spec.queryBoundSetupO = setupQueries
  verifyQ_eq : spec.queryBoundVerifyO = verifyQueries
  stmt_eq : spec.OuterStmt = fun _ cp =>
    OuterWideCompressWrapMirrorLenientHolds idx (pinnedBatchOf cp.2).batch.preamble
  sound_124_of_transparent :
    isTransparent = true →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost load W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((setupQueries + Q) + verifyQueries + W : ℕ) : ℝ) / 2 ^ 124
  sound_123_7 :
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost load W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((setupQueries + Q) + verifyQueries +
            (if isTransparent then W else 0) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

/-- **A stated hop from its 124-bit bound** (a transparent hop): the 123.7-bit bound follows. -/
def WideStatedHop.ofSound124 (idx : ℕ) (vkBytes : ByteArray) {AttO : Type}
    (setupQueries verifyQueries : ℕ) (load : DomainSep.KeyedInput → ℕ) (loadCap : ℕ)
    (load_le : ∀ x, load x ≤ loadCap) (spec : ThreeStageOuterSpec Digest AttO)
    (setupQ_eq : spec.queryBoundSetupO = setupQueries)
    (verifyQ_eq : spec.queryBoundVerifyO = verifyQueries)
    (stmt_eq : spec.OuterStmt = fun _ cp =>
      OuterWideCompressWrapMirrorLenientHolds idx (pinnedBatchOf cp.2).batch.preamble)
    (h124 : ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost load W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((setupQueries + Q) + verifyQueries + W : ℕ) : ℝ) / 2 ^ 124) :
    WideStatedHop where
  idx := idx
  vkBytes := vkBytes
  AttO := AttO
  setupQueries := setupQueries
  verifyQueries := verifyQueries
  isTransparent := true
  load := load
  loadCap := loadCap
  load_le := load_le
  spec := spec
  setupQ_eq := setupQ_eq
  verifyQ_eq := verifyQ_eq
  stmt_eq := stmt_eq
  sound_124_of_transparent := fun _ => h124
  sound_123_7 := fun A adv Q W hQ hW output =>
    le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7' (Nat.cast_nonneg _))

/-- **A hop of a ladder**: a wide pinned hop, a stated hop with the wide claim, or any hop of
`CompressWrapNarrowHop`. -/
inductive LadderHop where
  | wide (h : CompressWrapWidePinnedHop)
  | stated (h : WideStatedHop)
  | narrow (h : CompressWrapNarrowHop)

namespace LadderHop

def vkBytes : LadderHop → ByteArray
  | .wide h => h.vkBytes
  | .stated h => h.vkBytes
  | .narrow h => h.vkBytes

def AttO : LadderHop → Type
  | .wide _ => Digest × PinnedBatch
  | .stated h => h.AttO
  | .narrow h => h.AttO

def preambleOf : LadderHop → ByteArray × ByteArray → BatchPreamble Goldilocks Digest
  | .wide _, cp => (pinnedBatchOf cp.2).batch.preamble
  | .stated _, cp => (pinnedBatchOf cp.2).batch.preamble
  | .narrow h, cp => h.preambleOf cp

noncomputable def setupQueries : LadderHop → ℕ
  | .wide h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .stated h => h.setupQueries
  | .narrow h => h.setupQueries

noncomputable def verifyQueries : LadderHop → ℕ
  | .wide h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .stated h => h.verifyQueries
  | .narrow h => h.verifyQueries

def isTransparent : LadderHop → Bool
  | .wide _ => true
  | .stated h => h.isTransparent
  | .narrow h => h.isTransparent

/-- The per-query transcript load a hop's bounds are stated under: `outerHopLoad` for the one-shard
hops, a stated hop's own. -/
def load : LadderHop → DomainSep.KeyedInput → ℕ
  | .wide _ => outerHopLoad
  | .stated h => h.load
  | .narrow _ => outerHopLoad

/-- A bound on `LadderHop.load`: what one query of another party is charged in the hop's work
term. -/
def loadCap : LadderHop → ℕ
  | .wide _ => 2
  | .stated h => h.loadCap
  | .narrow _ => 2

theorem load_le : (h : LadderHop) → ∀ x, h.load x ≤ h.loadCap
  | .wide _ => outerHopLoad_le
  | .stated h => h.load_le
  | .narrow _ => outerHopLoad_le

/-- The mirror statement of a hop on the preamble of its proof. -/
def Stmt : LadderHop → BatchPreamble Goldilocks Digest → Prop
  | .wide h, pre => OuterWideCompressWrapMirrorLenientHolds h.idx pre
  | .stated h, pre => OuterWideCompressWrapMirrorLenientHolds h.idx pre
  | .narrow h, pre => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.base pre

/-- **The entry's callable number of a hop with the wide 18-word claim** (`none` for a tiling2
hop). A hop with `wideIdx? = some idx` has the statement
`OuterWideCompressWrapMirrorLenientHolds idx` on the preamble of the pinned batch decoded from
its proof bytes (`stmt_of_wideIdx`, `preambleOf_of_wideIdx`). -/
def wideIdx? : LadderHop → Option ℕ
  | .wide h => some h.idx
  | .stated h => some h.idx
  | .narrow _ => none

theorem preambleOf_of_wideIdx {h : LadderHop} {idx : ℕ} (hw : h.wideIdx? = some idx)
    (cp : ByteArray × ByteArray) : h.preambleOf cp = (pinnedBatchOf cp.2).batch.preamble := by
  cases h with
  | wide h => rfl
  | stated h => rfl
  | narrow h => cases hw

theorem stmt_of_wideIdx {h : LadderHop} {idx : ℕ} (hw : h.wideIdx? = some idx)
    (pre : BatchPreamble Goldilocks Digest) :
    h.Stmt pre = OuterWideCompressWrapMirrorLenientHolds idx pre := by
  cases h with
  | wide h => cases hw; rfl
  | stated h => cases hw; rfl
  | narrow h => cases hw

/-- The outer specification and per-hop soundness of a ladder hop: `CompressWrapNarrowHop.Bound`
with the statement `LadderHop.Stmt` and the load `LadderHop.load`. -/
structure Bound (h : LadderHop) where
  spec : ThreeStageOuterSpec Digest h.AttO
  setupQ_eq : spec.queryBoundSetupO = h.setupQueries
  verifyQ_eq : spec.queryBoundVerifyO = h.verifyQueries
  stmt_eq : spec.OuterStmt = fun _ cp => h.Stmt (h.preambleOf cp)
  sound_124_of_transparent :
    h.isTransparent = true →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost h.load W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((h.setupQueries + Q) + h.verifyQueries + W : ℕ) : ℝ) / 2 ^ 124
  sound_123_7 :
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost h.load W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((h.setupQueries + Q) + h.verifyQueries +
            (if h.isTransparent then W else 0) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

/-- **Per-hop discharge for a wide pinned hop**: 124 bits, from
`outerVerify_pinned_source_sound_bits_124` and the hop's `WideStatementRootMirrorProvider`. -/
theorem toBound_wide (h : CompressWrapWidePinnedHop) : Nonempty (Bound (.wide h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_pinned_source_sound_bits_124 h.hpre h.hS1 h.hM0 h.LO h.hdec h.hsys h.hkc
  let specO := (outerPinnedImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterWideCompressWrapMirrorLenientHolds h.idx
      (pinnedBatchOf cp.2).batch.preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.wide h) + Q) + verifyQueries (.wide h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W := fun vk =>
      (hW vk).of_le fun x => transcriptLoad_v6Batch_le_outerHopLoad x
    dsimp only [specO, outerPinnedImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ hW' output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerSourceHolds_to_compressWrap_wide_lenient h.LO h.prov hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7' (Nat.cast_nonneg _))
  }⟩

/-- Every ladder hop has its bound: a wide hop by `toBound_wide`, a stated hop by its fields, a
narrow hop by `CompressWrapNarrowHop.toBound`. -/
theorem toBound : (h : LadderHop) → Nonempty (Bound h)
  | .wide h => toBound_wide h
  | .stated h => ⟨{
      spec := h.spec
      setupQ_eq := h.setupQ_eq
      verifyQ_eq := h.verifyQ_eq
      stmt_eq := h.stmt_eq
      sound_124_of_transparent := h.sound_124_of_transparent
      sound_123_7 := h.sound_123_7
    }⟩
  | .narrow h => by
    obtain ⟨b⟩ := CompressWrapNarrowHop.toBound h
    exact ⟨{
      spec := b.spec
      setupQ_eq := b.setupQ_eq
      verifyQ_eq := b.verifyQ_eq
      stmt_eq := b.stmt_eq
      sound_124_of_transparent := b.sound_124_of_transparent
      sound_123_7 := b.sound_123_7
    }⟩

end LadderHop

/-! ## The combinator -/

/-- **The mirror statements of a ladder**: every hop's `LadderHop.Stmt` on its preamble. On a
ladder of narrow hops this is `CompressWrapMultiHopMirrorHolds` (`ladderMirrorHolds_narrow`). -/
def LadderMirrorHolds {k : ℕ} (hops : Fin k → LadderHop)
    (pres : Fin k → BatchPreamble Goldilocks Digest) : Prop :=
  ∀ i : Fin k, (hops i).Stmt (pres i)

theorem ladderMirrorHolds_narrow {k : ℕ} (hops : Fin k → CompressWrapNarrowHop)
    (pres : Fin k → BatchPreamble Goldilocks Digest) :
    LadderMirrorHolds (fun i => .narrow (hops i)) pres ↔
      CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base) pres :=
  Iff.rfl

/-- The cost of the adversary of hop `j` under a load `load` bounded by `cap`: the setups of the
other parties at `cap` per query, and the cost of `adv` under `load`. -/
private theorem multiHopOuterAdv_queryCost_load {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type} (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {load : DomainSep.KeyedInput → ℕ} {cap : ℕ} (hcap : ∀ x, load x ≤ cap)
    {adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost load WO) (vkj : ByteArray) :
    (multiHopOuterAdv j setupAV specs adv vkj).QueryCost load
      ((NSAV + ∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) * cap + WO) := by
  unfold multiHopOuterAdv
  have hRest := (runFinComp_queryBound (fun i : Fin m =>
    (specs (j.succAbove i)).setupO_queryBound)).queryCost hcap
  refine ((hSAV.queryCost hcap).bind fun kAV =>
    hRest.bind fun ksRest =>
      (hWO _).bind fun _ => queryCost_pure _ 0).mono ?_
  rw [Nat.add_mul]
  omega

/-- **The heterogeneous three-stage conclusion over a ladder**:
`CompressWrapMultiHopHeterogeneousPcdConclusion` with `LadderHop` in place of
`CompressWrapNarrowHop` and `LadderMirrorHolds` in place of `CompressWrapMultiHopMirrorHolds`.
The experiment (`multiHopJointExp`: one shared oracle, every hop's proof output by the adversary
and accepted natively), the assumption (`ChildKnowledgeAfter` with free `κ`) and the three bounds
are unchanged, except that the adversary's transcript cost is measured per hop: `WO j` bounds its
cost under `(hops j).load`, and in the work term of hop `j` every setup query of another party is
charged `(hops j).loadCap`. On a ladder of wide pinned and narrow hops every load is
`outerHopLoad` and every cap is `2`, which is the accounting of the narrow conclusion with one
`WO` per hop. -/
def LadderHeterogeneousPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp => (hops i).Stmt ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q : ℕ) (WO : Fin (m + 1) → ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ j p, (adv p).QueryCost (hops j).load (WO j)) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ LadderMirrorHolds hops
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

private theorem ladder_prob_union_of_perHop
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    (bounds : (i : Fin (m + 1)) → LadderHop.Bound (hops i))
    {KAV A Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (verI : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → Node)
    (BadI : Node → Log ByteAns → Prop)
    {denom innerBound : ℝ} {workHop : Fin (m + 1) → ℝ}
    (hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
              ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / denom)
    (hInnerProb :
      prob (fun r l => r.2 = true ∧ BadI (rootI r.1) l)
        (experiment verI
          (afterSetup setupAV (multiHopInnerAdv (fun i => (bounds i).spec) adv hopOut))
          rootI) [] ≤ innerBound) :
    prob (fun out l =>
        (∀ i : Fin (m + 1),
          (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧
        (¬ LadderMirrorHolds hops
            (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
          BadI (rootI out.1) l))
      (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
    (∑ j : Fin (m + 1), workHop j) / denom + innerBound := by
  have hOuterSum :
      (∑ j : Fin (m + 1),
        prob (fun out l =>
            (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (bounds j).spec.verifyO
            ((bounds j).spec.setupO.bind fun kj =>
              (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
                ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) []) ≤
      (∑ j : Fin (m + 1), workHop j) / denom := by
    calc _ ≤ ∑ j : Fin (m + 1), workHop j / denom := Finset.sum_le_sum fun j _ => hPerHop j
      _ = (∑ j : Fin (m + 1), workHop j) / denom := (Finset.sum_div _ _ _).symm
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : KAV) (a : A),
      ¬ LadderMirrorHolds hops (fun i => (hops i).preambleOf (hopOut i (kAV, a))) →
      ∃ j : Fin (m + 1), ¬ (bounds j).spec.OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a hNot
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hNot
    refine ⟨j, ?_⟩
    rw [(bounds j).stmt_eq]
    exact hj
  have hMono :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ LadderMirrorHolds hops
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ j : Fin (m + 1),
              ¬ (bounds j).spec.OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] :=
    prob_mono (fun out l ⟨hAcc, hOkI, hOr⟩ =>
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _) id⟩) _ _
  have hU := prob_multiHopJoint_union_le
    setupAV (fun i => (bounds i).spec) adv hopOut verI rootI BadI
  exact (hMono.trans hU).trans (add_le_add hOuterSum hInnerProb)

/-- **The heterogeneous three-stage combinator over a ladder** (wide pinned and narrow hops in
any positions): `compressWrap_threeStage_multihop_heterogeneous_pcd_compose` for
`Fin (m + 1) → LadderHop`. Same adversary model, same named assumption
(`ChildKnowledgeAfter`, inside the conclusion), same bounds; each wide hop adds one term
`workHop j` of the same form as a pinned tiling2 hop. A wide hop's field `prov`
(`WideStatementRootMirrorProvider`) is the only hypothesis this combinator has beyond those of the
narrow one. -/
theorem ladder_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → LadderHop.Bound (hops i) :=
    fun i => Classical.choice (LadderHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WO hQ hWO hopOut rootI
    hCl WI hWI d NS NTO NVO Q_in W_in workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_load j hNS_QB specs (hops j).load_le (hWO j)
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_123_7 ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hHead :
        (hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q) =
          NTO + NS + Q := by
      omega
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
          else 0) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
          else 0) := by
      rw [hHead]
    simpa only [workHop, hWorkEq] using hB
  have hUnion := (ladder_prob_union_of_perHop hops bounds
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    adv hopOut R.verifier rootI (InnerFails ch · d ·) hPerHop hInnerProb).trans_eq
    (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le hWorkO_nn
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-! ## The shipped ladder shape -/

/-- **A ladder with any first hop followed by shipped hops** (`ShippedMultiHop`: pinned
intermediate `FixedHop`/`CompressWrap` tiling2 hops or a terminal unpinned hop). The combinator
`ladder_threeStage_multihop_heterogeneous_pcd_compose` applies to it for every first hop, so a
`WideStatedHop` takes the place of the wide pinned hop with no restatement. -/
def firstLadder {m : ℕ} (h0 : LadderHop)
    (tail : Fin (m + 1) → ShippedMultiHop) : Fin (m + 1 + 1) → LadderHop :=
  Fin.cons h0 fun i => .narrow (tail i).toCompressWrapNarrowHop

theorem firstLadder_zero {m : ℕ} (h0 : LadderHop) (tail : Fin (m + 1) → ShippedMultiHop) :
    firstLadder h0 tail 0 = h0 :=
  Fin.cons_zero _ _

theorem firstLadder_succ {m : ℕ} (h0 : LadderHop) (tail : Fin (m + 1) → ShippedMultiHop)
    (i : Fin (m + 1)) :
    firstLadder h0 tail i.succ = .narrow (tail i).toCompressWrapNarrowHop :=
  Fin.cons_succ _ _ i

/-- **The combinator on a ladder with any first hop and `m + 1` shipped hops.** -/
theorem first_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (h0 : LadderHop) (tail : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (firstLadder h0 tail) kA TA sysA kV TV sysV idxV rowCap
      AggrRel InnerFails :=
  ladder_threeStage_multihop_heterogeneous_pcd_compose (firstLadder h0 tail) hInner

/-- **A ladder with a wide pinned first hop followed by shipped hops**: `firstLadder` at
`.wide h0`. -/
def wideFirstLadder {m : ℕ} (h0 : CompressWrapWidePinnedHop)
    (tail : Fin (m + 1) → ShippedMultiHop) : Fin (m + 1 + 1) → LadderHop :=
  firstLadder (.wide h0) tail

/-- **The combinator on a ladder with a wide pinned first hop and `m + 1` shipped hops.** -/
theorem shipped_wideFirst_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (h0 : CompressWrapWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (wideFirstLadder h0 tail) kA TA sysA kV TV sysV idxV rowCap
      AggrRel InnerFails :=
  ladder_threeStage_multihop_heterogeneous_pcd_compose (wideFirstLadder h0 tail) hInner

/-- **The four-hop shape with a wide pinned first hop**: a wide pinned `CompressWrap` hop, two
pinned tiling2 hops, and the terminal tiling2 outer hop. The shipped ladder
(`tools/ep1-tiling2/manifest.json`, `"hops": 4`) has these claims and entries; its first hop is
a segmented batch, for which the first hop here is to be a `LadderHop.stated`
(`firstLadder (.stated h) ![…]`). -/
def shippedFourHopLadder (h1 : CompressWrapWidePinnedHop) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) : Fin 4 → LadderHop :=
  wideFirstLadder (m := 2) h1 ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4]

/-- **The combinator on the four-hop shape** (wide, tiling2, tiling2, outer). -/
theorem shipped_wideFirst_threeStage_4hop_heterogeneous_pcd_compose
    (h1 : CompressWrapWidePinnedHop) (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (shippedFourHopLadder h1 h2 h3 h4) kA TA sysA kV TV sysV idxV
      rowCap AggrRel InnerFails :=
  ladder_threeStage_multihop_heterogeneous_pcd_compose (shippedFourHopLadder h1 h2 h3 h4) hInner

/-- The first hop of the four-hop shape is the wide hop. -/
theorem shippedFourHopLadder_zero (h1 : CompressWrapWidePinnedHop) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) : shippedFourHopLadder h1 h2 h3 h4 0 = .wide h1 := rfl

/-! ## Segmented Hop-1 variants (`CompressWrapWideSegmentedPinnedHop` / `WideStatedHopSegmented`) -/

/-- Outer specification of a segmented pinned multi-arity batch hop (`stage1Pinning = true`,
`key.toPinnedSystem = some sysO`, any shard bound `≤ 2 ^ 16`, unrestricted `P.bounds.messages`
admitting segmented ROM boundary messages): runs `P.verifyBytesPinnedOf` on the proof's embedded
messages (`Ix.Cert.MultiStark.Pinned.proofMessagesBytes`) and checks Ix's message and row policies
(`segPreamblePolicyOk`). -/
noncomputable def wideSegmentedOuterPinnedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedCheckOf P kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.pinnedBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) where
  setupO := keygenRoot sysO TO
  queryBoundSetupO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_keygenRootComp .v6Batch sysO TO
  vkBytesO := fun dO => encodeKey (keyWith kO dO)
  attemptO := fun dO cp => (dO, pinnedBatchOf cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueries GoldilocksExt3.starkModel sysO TO +
      ByteQueries.pinnedBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyBytesPinnedOf G (encodeKey (keyWith kO dO)) cp.1
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes cp.2) cp.2 = true) ∧
    segPreamblePolicyOk kO (pinnedBatchOf cp.2).batch.preamble = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨⟨G, hG, hacc⟩, hpol⟩
    · exact ⟨⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩, hpol⟩
    · exact ⟨⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩, hpol⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨⟨G, hG, hacc⟩, hpol⟩ =>
    ⟨⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩, hpol⟩
  OuterStmt := fun _ cp =>
    BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod
      P.bounds (pinnedBatchOf cp.2).batch.preamble

/-- Lift `SegOuterSourceHolds` and a `WideStatementRootMirrorProvider` to the wide mirror statement
`OuterWideCompressWrapMirrorLenientHolds`. -/
theorem wideSegmentedSourceHolds_to_compressWrap_wide_lenient
    {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : SegOuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (prov : WideStatementRootMirrorProvider source entry L.cert.compiled.Retained)
    {pre : BatchPreamble Goldilocks Digest} (h : SegOuterSourceHolds L pre) :
    OuterWideCompressWrapMirrorLenientHolds idx pre := by
  intro reserved stmtDig hclaims
  obtain ⟨value, heap, calls, hobs, -, hfb⟩ := h reserved stmtDig hclaims
  exact prov.refines hobs hfb

/-- **A segmented pinned multi-arity batch hop with a wide `SegOuterLink`** (`stage1Pinning = true`,
`key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`, `Pf.bounds.shards ≤ 2 ^ 16`, with
NO `Pf.bounds.messages = 0` restriction so proofs carrying segmented ROM boundary messages are
admitted). Matches the segmented batch circuits of shipped Hop 1 (`836727cf...`). -/
structure CompressWrapWideSegmentedPinnedHop where
  source : Aiur.Generic.Source Fp
  entry : String
  idx : ℕ
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS16 : Pf.bounds.shards ≤ 2 ^ 16
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : SegOuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
    (tupleWords (widths := [8, 8]))
  prov : WideStatementRootMirrorProvider source entry LO.cert.compiled.Retained
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- **A segmented statement-root hop with the wide 18-word claim**: packages a `WideStatedHop`
together with its segmented multi-arity profile `Pf` (`Pf.bounds.shards ≤ 2 ^ 16`, unrestricted
`Pf.bounds.messages` allowing segmented ROM boundary messages), key `key`, and explicit acceptance
characterization (`Pinned.proofMessagesBytes` + `segPreamblePolicyOk`). Embeds into `LadderHop` via
`LadderHop.stated` without modifying `LadderHop`'s constructors. -/
structure WideStatedHopSegmented where
  Pf : Profile
  hS16 : Pf.bounds.shards ≤ 2 ^ 16
  key : Key
  hop : WideStatedHop
  load_eq : hop.load = transcriptLoad .v6Batch (Pf.bounds.shards + 1)
  loadCap_eq : hop.loadCap = Pf.bounds.shards + 1
  isTransparent_eq : hop.isTransparent = true
  outerAccepts_iff : ∀ (dO : Digest) (cp : ByteArray × ByteArray) (l : Log ByteAns),
    hop.spec.OuterAccepts dO cp l ↔
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        Pf.verifyBytesPinnedOf G (encodeKey (keyWith key dO)) cp.1
          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes cp.2) cp.2 = true) ∧
      segPreamblePolicyOk key (pinnedBatchOf cp.2).batch.preamble = true

namespace WideStatedHopSegmented

/-- Underlying `WideStatedHop`. -/
def toWideStatedHop (h : WideStatedHopSegmented) : WideStatedHop := h.hop

/-- Embed as a `LadderHop` (`LadderHop.stated h.hop`). -/
def toLadderHop (h : WideStatedHopSegmented) : LadderHop := .stated h.hop

theorem toLadderHop_wideIdx (h : WideStatedHopSegmented) :
    h.toLadderHop.wideIdx? = some h.hop.idx := rfl

theorem toLadderHop_vkBytes (h : WideStatedHopSegmented) :
    h.toLadderHop.vkBytes = h.hop.vkBytes := rfl

theorem toLadderHop_isTransparent (h : WideStatedHopSegmented) :
    h.toLadderHop.isTransparent = true := h.isTransparent_eq

end WideStatedHopSegmented

namespace CompressWrapWideSegmentedPinnedHop

noncomputable def setupQueries (h : CompressWrapWideSegmentedPinnedHop) : ℕ :=
  fixedRootQueries GoldilocksExt3.starkModel h.sys h.T

noncomputable def verifyQueries (h : CompressWrapWideSegmentedPinnedHop) : ℕ :=
  fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
    ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards

def load (h : CompressWrapWideSegmentedPinnedHop) : DomainSep.KeyedInput → ℕ :=
  transcriptLoad .v6Batch (h.Pf.bounds.shards + 1)

theorem load_le (h : CompressWrapWideSegmentedPinnedHop) (x : DomainSep.KeyedInput) :
    h.load x ≤ h.Pf.bounds.shards + 1 :=
  transcriptLoad_le .v6Batch _ x

noncomputable def specOf (h : CompressWrapWideSegmentedPinnedHop)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedCheckOf h.Pf h.key h.sys h.T)
      (fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) :=
  (wideSegmentedOuterPinnedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterWideCompressWrapMirrorLenientHolds h.idx
      (pinnedBatchOf cp.2).batch.preamble)

def Sound124 (h : CompressWrapWideSegmentedPinnedHop)
    (spec : ThreeStageOuterSpec Digest (Digest × PinnedBatch)) : Prop :=
  ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
    (∀ vk, (adv vk).QueryBound Q) →
    (∀ vk, (adv vk).QueryCost h.load W) →
    ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ spec.OuterStmt out.1.1 (output out.1.2))
        (byteExperiment spec.verifyO
          (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => spec.attemptO p.1 (output p.2))) [] ≤
        (((h.setupQueries + Q) + h.verifyQueries + W : ℕ) : ℝ) / 2 ^ 124

/-- **124-bit per-hop discharge for a segmented wide pinned hop** via
`Ix.Cert.ProgramBridge.segOuterVerify_pinned_source_sound_bits_124`. -/
theorem exists_sound (h : CompressWrapWideSegmentedPinnedHop) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedCheckOf h.Pf h.key h.sys h.T)
        (fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
          ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) verifyM),
      h.Sound124 (h.specOf hvO) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    segOuterVerify_pinned_source_sound_bits_124 h.hpre h.hS16 h.LO h.hdec h.hsys h.hkc
  refine ⟨vO, hvO, ?_⟩
  intro A adv Q W hQ hW output
  dsimp only [specOf, wideSegmentedOuterPinnedSpec, ThreeStageOuterSpec.withStmt,
    setupQueries, verifyQueries]
  refine le_trans ?_ (hObs A adv Q W hQ hW
    (fun a => ((output a).1, Ix.Cert.MultiStark.Pinned.proofMessagesBytes (output a).2,
      (output a).2)))
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2
      (wideSegmentedSourceHolds_to_compressWrap_wide_lenient h.LO h.prov hsrc)⟩) _ _

noncomputable def verifyM (h : CompressWrapWideSegmentedPinnedHop) :
    Digest × PinnedBatch → OracleComp ByteAns Bool :=
  Classical.choose h.exists_sound

theorem verifyM_computes (h : CompressWrapWideSegmentedPinnedHop) :
    ComputesByteVerifier (fixedCheckOf h.Pf h.key h.sys h.T)
      (fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) h.verifyM :=
  Classical.choose (Classical.choose_spec h.exists_sound)

noncomputable def spec (h : CompressWrapWideSegmentedPinnedHop) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) :=
  h.specOf h.verifyM_computes

theorem sound_124 (h : CompressWrapWideSegmentedPinnedHop) : h.Sound124 h.spec :=
  Classical.choose_spec (Classical.choose_spec h.exists_sound)

/-- Convert a `CompressWrapWideSegmentedPinnedHop` to a `WideStatedHopSegmented` (with 124-bit
per-hop soundness and segmented ROM boundary-message acceptance). -/
noncomputable def toWideStatedHopSegmented (h : CompressWrapWideSegmentedPinnedHop) :
    WideStatedHopSegmented where
  Pf := h.Pf
  hS16 := h.hS16
  key := h.key
  hop := WideStatedHop.ofSound124 h.idx h.vkBytes h.setupQueries h.verifyQueries h.load
    (h.Pf.bounds.shards + 1) h.load_le h.spec rfl rfl rfl h.sound_124
  load_eq := rfl
  loadCap_eq := rfl
  isTransparent_eq := rfl
  outerAccepts_iff := fun _ _ _ => Iff.rfl

/-- Convert directly to a `WideStatedHop`. -/
noncomputable def toWideStatedHop (h : CompressWrapWideSegmentedPinnedHop) : WideStatedHop :=
  h.toWideStatedHopSegmented.hop

/-- Convert directly to a `LadderHop` (`LadderHop.stated`). -/
noncomputable def toLadderHop (h : CompressWrapWideSegmentedPinnedHop) : LadderHop :=
  h.toWideStatedHopSegmented.toLadderHop

/-- **Shipped wide Hop-1 (`836727cf...`) constructor from runnable checks**, matching
`OuterTiling2ShippedLink.shippedHop1_segOuterLink_of_checks` (via
`segOuterLink_formalKey_of_checks_cert` and `Ep1Claim.pinnedTiling2Hop1VkDigest`, avoiding the
unrelated `OuterTiling2PinnedVkBridge` import) for any multi-arity profile `Pf` with
`Pf.bounds.shards ≤ 2 ^ 16` (and unrestricted `Pf.bounds.messages`, admitting segmented ROM
boundary messages). -/
theorem ofShippedHop1Checks
    {src : Aiur.Generic.Source Fp} {groups : List (String × List String)}
    {id : String → Except String ℕ}
    {cert : CompiledCertOf src _root_.MultiStark.compressWrapEntry id}
    {ex : Aiur.Execution.Export Fp} {key1 : Key} {sys1 : System Goldilocks Digest}
    {balance : Bool} {Pf : Profile} {pre : Preset}
    (hb : buildExportedOf src _root_.MultiStark.compressWrapEntry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [_root_.MultiStark.compressWrapEntry] = .ok ex)
    (hk : segOuterKeyOfCertOf OuterProfile.compact.fri cert ex
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry) = .ok key1)
    (hsys : key1.toPinnedSystem = some sys1)
    (hlink : segOuterLinkChecksB OuterProfile.compact.fri (certBytecodeOf cert ex)
      (callableIndexFast (certBytecodeOf cert ex)) cert.plan key1 = true)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry) = true)
    (hdig : Blake3.hash (encodeKey key1) = Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop1VkDigest)
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS16 : Pf.bounds.shards ≤ 2 ^ 16)
    (hkc : Pf.keyChecksPinnedImported pre (encodeKey key1)
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys1
        (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex))) balance true = true)
    (prov : WideStatementRootMirrorProvider src _root_.MultiStark.compressWrapEntry
      cert.compiled.Retained) :
    Blake3.hash (encodeKey key1) = Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop1VkDigest ∧
    ∃ h : CompressWrapWideSegmentedPinnedHop,
      h.source = src ∧
      h.entry = _root_.MultiStark.compressWrapEntry ∧
      h.idx = callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry ∧
      h.vkBytes = encodeKey key1 ∧
      h.key = key1 ∧
      h.sys = sys1 ∧
      h.Pf = Pf ∧
      h.pre = pre := by
  have hlink' := hlink
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hlink'
  obtain ⟨L, hL⟩ := segOuterLink_formalKey_of_checks_cert (widths := [8, 8]) hb hex hk hsys
    hlink' hchk
  have hprovL : WideStatementRootMirrorProvider src _root_.MultiStark.compressWrapEntry
      L.cert.compiled.Retained := by
    have hEq :
        WideStatementRootMirrorProvider src _root_.MultiStark.compressWrapEntry
          L.cert.compiled.Retained =
        WideStatementRootMirrorProvider src _root_.MultiStark.compressWrapEntry
          cert.compiled.Retained :=
      congrArg (fun p : (Σ i : String → Except String ℕ,
          CompiledCertOf src _root_.MultiStark.compressWrapEntry i) =>
        WideStatementRootMirrorProvider src _root_.MultiStark.compressWrapEntry
          p.2.compiled.Retained) hL
    exact hEq ▸ prov
  refine ⟨hdig, {
    source := src
    entry := _root_.MultiStark.compressWrapEntry
    idx := callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry
    balance := balance
    Pf := Pf
    pre := pre
    hpre := hpre
    hS16 := hS16
    vkBytes := encodeKey key1
    key := key1
    sys := sys1
    T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys1
      (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex))
    LO := L
    prov := hprovL
    hdec := segOuterKeyOfCertOf_decode hk
    hsys := hsys
    hkc := hkc
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CompressWrapWideSegmentedPinnedHop

/-- **The heterogeneous three-stage combinator with a segmented wide first hop**
(`WideStatedHopSegmented`, admitting `Pf.bounds.messages > 0` with segmented ROM boundary messages)
followed by any `m + 1` ladder hops. -/
theorem ladder_threeStage_multihop_heterogeneous_pcd_compose_segmented
    {m : ℕ} (h0 : WideStatedHopSegmented) (tail : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (Fin.cons h0.toLadderHop tail) kA TA sysA kV TV sysV idxV
      rowCap AggrRel InnerFails :=
  ladder_threeStage_multihop_heterogeneous_pcd_compose (Fin.cons h0.toLadderHop tail) hInner

/-- **A ladder with a segmented wide first hop followed by shipped tiling2 hops.** -/
def wideSegmentedFirstLadder {m : ℕ} (h0 : WideStatedHopSegmented)
    (tail : Fin (m + 1) → ShippedMultiHop) : Fin (m + 1 + 1) → LadderHop :=
  firstLadder h0.toLadderHop tail

/-- **The combinator on a ladder with a segmented wide first hop and `m + 1` shipped hops.** -/
theorem shipped_wideSegmentedFirst_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (h0 : WideStatedHopSegmented) (tail : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (wideSegmentedFirstLadder h0 tail) kA TA sysA kV TV sysV idxV
      rowCap AggrRel InnerFails :=
  ladder_threeStage_multihop_heterogeneous_pcd_compose_segmented h0
    (fun i => .narrow (tail i).toCompressWrapNarrowHop) hInner

/-- **The shipped 4-hop ladder with a segmented wide Hop 1** (segmented `CompressWrap`, two pinned
tiling2 hops, and the terminal tiling2 outer hop). -/
def shippedFourHopLadderSegmented (h1 : WideStatedHopSegmented) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) : Fin 4 → LadderHop :=
  wideSegmentedFirstLadder (m := 2) h1
    ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4]

theorem shippedFourHopLadderSegmented_zero (h1 : WideStatedHopSegmented) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) :
    shippedFourHopLadderSegmented h1 h2 h3 h4 0 = h1.toLadderHop := rfl

/-- **The combinator on the 4-hop shipped ladder with segmented Hop 1.** -/
theorem shipped_wideSegmentedFirst_threeStage_4hop_heterogeneous_pcd_compose
    (h1 : WideStatedHopSegmented) (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (shippedFourHopLadderSegmented h1 h2 h3 h4) kA TA sysA kV TV
      sysV idxV rowCap AggrRel InnerFails :=
  shipped_wideSegmentedFirst_threeStage_multihop_heterogeneous_pcd_compose h1
    ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] hInner

/-- **End-to-end 4-hop shipped-checks segmented composition**: plugs
`OuterTiling2ShippedLink.shippedHop1_segOuterLink_of_checks` (via
`CompressWrapWideSegmentedPinnedHop.ofShippedHop1Checks`) directly into
`shipped_wideSegmentedFirst_threeStage_4hop_heterogeneous_pcd_compose`, pinning the segmented Hop-1
verifying key digest to `pinnedTiling2Hop1VkDigest` (`836727cf...`) with unrestricted
`Pf.bounds.messages` (admitting segmented ROM boundary messages). -/
theorem shipped_hop1_segmented_4hop_pcd_compose_of_checks
    {src : Aiur.Generic.Source Fp} {groups : List (String × List String)}
    {id : String → Except String ℕ}
    {cert : CompiledCertOf src _root_.MultiStark.compressWrapEntry id}
    {ex : Aiur.Execution.Export Fp} {key1 : Key} {sys1 : System Goldilocks Digest}
    {balance : Bool} {Pf : Profile} {pre : Preset}
    (hb : buildExportedOf src _root_.MultiStark.compressWrapEntry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [_root_.MultiStark.compressWrapEntry] = .ok ex)
    (hk : segOuterKeyOfCertOf OuterProfile.compact.fri cert ex
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry) = .ok key1)
    (hsys : key1.toPinnedSystem = some sys1)
    (hlink : segOuterLinkChecksB OuterProfile.compact.fri (certBytecodeOf cert ex)
      (callableIndexFast (certBytecodeOf cert ex)) cert.plan key1 = true)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry) = true)
    (hdig : Blake3.hash (encodeKey key1) = Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop1VkDigest)
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS16 : Pf.bounds.shards ≤ 2 ^ 16)
    (hkc : Pf.keyChecksPinnedImported pre (encodeKey key1)
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys1
        (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex))) balance true = true)
    (prov : WideStatementRootMirrorProvider src _root_.MultiStark.compressWrapEntry
      cert.compiled.Retained)
    (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    Blake3.hash (encodeKey key1) = Ix.Cert.MultiStark.Ep1Claim.pinnedTiling2Hop1VkDigest ∧
    ∃ h1 : WideStatedHopSegmented,
      h1.Pf = Pf ∧
      h1.key = key1 ∧
      h1.hop.vkBytes = encodeKey key1 ∧
      h1.hop.idx = callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry ∧
      LadderHeterogeneousPcdConclusion (shippedFourHopLadderSegmented h1 h2 h3 h4) kA TA sysA kV TV
        sysV idxV rowCap AggrRel InnerFails := by
  obtain ⟨hpin, hseg, -, -, hidx, hvk, hkey, -, hPf, -⟩ :=
    CompressWrapWideSegmentedPinnedHop.ofShippedHop1Checks hb hex hk hsys hlink hchk hdig
      hpre hS16 hkc prov
  exact ⟨hpin, hseg.toWideStatedHopSegmented, hPf, hkey, hvk, hidx,
    shipped_wideSegmentedFirst_threeStage_4hop_heterogeneous_pcd_compose
      hseg.toWideStatedHopSegmented h2 h3 h4 hInner⟩

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.LadderHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LadderHop.toBound

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.ladder_threeStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_threeStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.shipped_wideFirst_threeStage_4hop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_wideFirst_threeStage_4hop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.CompressWrapWideSegmentedPinnedHop.sound_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapWideSegmentedPinnedHop.sound_124

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.CompressWrapWideSegmentedPinnedHop.ofShippedHop1Checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapWideSegmentedPinnedHop.ofShippedHop1Checks

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.ladder_threeStage_multihop_heterogeneous_pcd_compose_segmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_threeStage_multihop_heterogeneous_pcd_compose_segmented

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.shipped_hop1_segmented_4hop_pcd_compose_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_hop1_segmented_4hop_pcd_compose_of_checks

end Refine.EndToEnd.WideFirstHopMultiHopE2E

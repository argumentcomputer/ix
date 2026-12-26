import IxCCAiur.CompressionIntrinsicsCoreProof
import IxCCAiur.CompressionZeroCopyProof
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # Whole-Program Compression Lowering & Oracle Backward Simulation (`IxCCAiur.CompressionIntrinsicsProof`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsicsProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE entryName)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array3_inv evalExpr_array8_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldBound64 fieldCompatible64_goldilocks
   evalExpr_call3_inv evalExpr_match_lit_wild_inv)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.FieldLower
  (FieldOp fieldAddE fieldSubE fieldMulE fieldNegE fieldIsZeroE fieldEqE
   fieldInvVarE fieldInvE fieldDivVarsE fieldDivE fieldOpExpr fieldOpBody
   goldilocksModulus bn254Modulus bls12381Modulus checkFieldsIsZero)
open IxCC.AiurBackend.FieldLowerProof
  (FieldsIsZeroSpec fieldsIsZeroSpec_of_check
   fieldCompatible64_bn254 fieldCompatible64_bls12381
   zmod_natCast_ne_zero)
open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl evalFn_noControl_inv
   evalExpr_var_eq evalExpr_global_literal_inv evalExpr_project_inv evalExpr_call5_inv
   vecV u64v Stream Blake3LibraryWorld Blake3Contracts
   checkBlake3World blake3LibraryWorld_of_check)
open IxCC.AiurBackend.WitnessIO
  (isValidByteList isValidByteList_ofUInt8List ByteStreamRel KzgInputRel
   WitnessByteContracts WitnessWordContracts StarkIOWorld KzgIOWorld IxVMIOWorld
   checkStarkIOFunctions checkKzgIOFunctions
   starkIOWorld_of_check kzgIOWorld_of_check
   witnessByteContracts_of_blake3 witnessWordContracts_of_blake3
   starkIo_read_byte_stream_sound starkIo_read_channel_sound
   kzgIo_read_stream_sound kzgIo_sized_channel_sound
   ixvmIo_read_claim_sound ixvmIo_read_info_sound
   ixvmIo_read_stream_sound ixvmIo_read_tag_sound
   WitnessChannelKind witnessVarName witnessWrapperBody
   witness_wrapper_sound witness_wrapper_assertOk_sound)
open IxCC.AiurBackend.CompressionIntrinsics

open private evalArgs_length from IxCCAiur.CompressionIntrinsicsCoreProof

/-! ## Section 8: Whole-Program `lowerCompressionProgram_backward` & Relational `OracleBackwardSim` -/

section OracleBackwardSimulation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 8.1 `DigestWords8` & Exact `Blake3.Pure.digest` ↔ `Aiur.Library.Blake3.packDigest` Bridge -/

/-- Generic 8 × 32-bit little-endian BLAKE3 digest words (independent of `IxVM.Wire`,
bridged isomorphically to `IxVM.Wire.DigestWords` in `IxCCAiur.IxVM.Soundness`). -/
structure DigestWords8 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All 8 words of a `DigestWords8` fit strictly below `2^32`. -/
def DigestWords8.allLt32 (d : DigestWords8) : Prop :=
  d.w0 < 2 ^ 32 ∧ d.w1 < 2 ^ 32 ∧ d.w2 < 2 ^ 32 ∧ d.w3 < 2 ^ 32 ∧
  d.w4 < 2 ^ 32 ∧ d.w5 < 2 ^ 32 ∧ d.w6 < 2 ^ 32 ∧ d.w7 < 2 ^ 32

/-- List view of the 8 words of a `DigestWords8`. -/
def DigestWords8.toList (d : DigestWords8) : List Nat :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

theorem DigestWords8.toList_length (d : DigestWords8) : d.toList.length = 8 := rfl

theorem DigestWords8.allLt32_iff_mem (d : DigestWords8) :
    d.allLt32 ↔ ∀ w ∈ d.toList, w < 2 ^ 32 := by
  cases d
  simp only [DigestWords8.allLt32, DigestWords8.toList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
           h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

/-- Pack 4 little-endian bytes into one 32-bit word (`< 2^32`). -/
def packWordLE4 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))

theorem packWordLE4_lt_u32 (b0 b1 b2 b3 : UInt8) : packWordLE4 b0 b1 b2 b3 < 2 ^ 32 := by
  unfold packWordLE4
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  omega

/-- Pack a 32-byte `Blake3.Pure.Digest` into 8 little-endian 32-bit words. -/
def digestBytesToWords8 (d : Blake3.Pure.Digest) : DigestWords8 :=
  { w0 := packWordLE4 d[0] d[1] d[2] d[3]
    w1 := packWordLE4 d[4] d[5] d[6] d[7]
    w2 := packWordLE4 d[8] d[9] d[10] d[11]
    w3 := packWordLE4 d[12] d[13] d[14] d[15]
    w4 := packWordLE4 d[16] d[17] d[18] d[19]
    w5 := packWordLE4 d[20] d[21] d[22] d[23]
    w6 := packWordLE4 d[24] d[25] d[26] d[27]
    w7 := packWordLE4 d[28] d[29] d[30] d[31] }

/-- Extract the 8 `Nat` words from a BLAKE3 chaining value `CV`. -/
def cvToDigestWords8 (cv : Blake3.Pure.CV) : DigestWords8 :=
  { w0 := cv[0].toNat, w1 := cv[1].toNat, w2 := cv[2].toNat, w3 := cv[3].toNat
    w4 := cv[4].toNat, w5 := cv[5].toNat, w6 := cv[6].toNat, w7 := cv[7].toNat }

/-- Real pure-Lean BLAKE3 digest of `bs : List UInt8` packed into 8 little-endian u32 words. -/
def blake3PureWords8 (bs : List UInt8) : DigestWords8 :=
  digestBytesToWords8 (Blake3.Pure.digest bs)

theorem blake3PureWords8_allLt32 (bs : List UInt8) : (blake3PureWords8 bs).allLt32 := by
  unfold blake3PureWords8 digestBytesToWords8 DigestWords8.allLt32
  exact ⟨packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _,
         packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _,
         packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _,
         packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _⟩

private theorem packWordLE4_wordBytes (w : UInt32) :
    packWordLE4 (Blake3.Pure.wordBytes w)[0] (Blake3.Pure.wordBytes w)[1]
      (Blake3.Pure.wordBytes w)[2] (Blake3.Pure.wordBytes w)[3] = w.toNat := by
  unfold packWordLE4 Blake3.Pure.wordBytes
  simp only [Vector.getElem_ofFn, UInt8.toNat_ofNat']
  have hw := w.toNat_lt
  omega

/-- Exact word-level identity between a chaining value `cv` and the LE packing of `cvBytes cv`. -/
theorem cvToDigestWords8_eq_digestBytesToWords8 (cv : Blake3.Pure.CV) :
    cvToDigestWords8 cv = digestBytesToWords8 (Blake3.Pure.cvBytes cv) := by
  unfold cvToDigestWords8 digestBytesToWords8 Blake3.Pure.cvBytes
  simp only [Vector.getElem_ofFn]
  congr 1 <;> exact (packWordLE4_wordBytes _).symm

/-- For every `Blake3.Pure.NativeInput bs`, `Aiur.Library.Blake3.packDigest F (hashModel bs)`
equals the exact field-cast of `blake3PureWords8 bs`. -/
theorem packDigest_eq_blake3PureWords8 {bs : List UInt8} (hNat : Blake3.Pure.NativeInput bs) :
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList =
      (blake3PureWords8 bs).toList.map (Nat.cast : Nat → F) := by
  have hdig : Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs :=
    Aiur.Library.Blake3.hash_model_spec bs hNat
  have hwEq : cvToDigestWords8 (Aiur.Library.Blake3.hashModel bs) = blake3PureWords8 bs := by
    rw [cvToDigestWords8_eq_digestBytesToWords8, hdig]; rfl
  rw [← hwEq]
  set cv := Aiur.Library.Blake3.hashModel bs
  have hlen : (Aiur.Library.Blake3.packDigest F cv).toList.length = 8 := Vector.length_toList
  have hget : ∀ i (hi : i < 8),
      (Aiur.Library.Blake3.packDigest F cv).toList[i]'(hlen ▸ hi) = ((cv[i]'hi).toNat : F) := by
    intro i hi
    simp [Aiur.Library.Blake3.packDigest]
  apply List.ext_getElem
  · simp [hlen, DigestWords8.toList]
  · intro i hi1 hi2
    have hi : i < 8 := by simpa [hlen] using hi1
    rw [hget i hi]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | rfl | omega

/-- Under `U32.Compatible F`, if the 8 field elements of `packDigest F (hashModel bs)` equal the
field casts of `expected : DigestWords8` (with `expected.allLt32` and `NativeInput bs`), then
`blake3PureWords8 bs = expected` mathematically in `Nat` (real `Blake3.Pure.digest` binding!). -/
theorem packDigest_eq_expected_implies_blake3PureWords8
    (hc : Aiur.Library.U32.Compatible F)
    {bs : List UInt8} (hNat : Blake3.Pure.NativeInput bs)
    {expected : DigestWords8} (hLt : expected.allLt32)
    (heq : ∀ j (hj : j < 8),
      ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList[j]'(by
        rw [Vector.length_toList]; exact hj)) =
      (((expected.toList[j]'(by simp [DigestWords8.toList]; exact hj)) : Nat) : F)) :
    blake3PureWords8 bs = expected := by
  have hpd := packDigest_eq_blake3PureWords8 (F := F) hNat
  have hLtHash := blake3PureWords8_allLt32 bs
  have hword : ∀ j (hj : j < 8),
      (blake3PureWords8 bs).toList[j]'(by simp [DigestWords8.toList]; exact hj) =
      expected.toList[j]'(by simp [DigestWords8.toList]; exact hj) := by
    intro j hj
    have hjL : j < (blake3PureWords8 bs).toList.length := by simp [DigestWords8.toList]; exact hj
    have hjE : j < expected.toList.length := by simp [DigestWords8.toList]; exact hj
    have h1 := heq j hj
    have h2 : (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList[j]'(by
        rw [Vector.length_toList]; exact hj) =
      (((blake3PureWords8 bs).toList[j]'hjL : Nat) : F) := by
      simp only [hpd, List.getElem_map]
    rw [h2] at h1
    have hlt1 : (blake3PureWords8 bs).toList[j]'hjL < 3 * Aiur.Library.U32.base := by
      have hm := (DigestWords8.allLt32_iff_mem _).mp hLtHash _ (List.getElem_mem hjL)
      unfold Aiur.Library.U32.base; omega
    have hlt2 : expected.toList[j]'hjE < 3 * Aiur.Library.U32.base := by
      have hm := (DigestWords8.allLt32_iff_mem _).mp hLt _ (List.getElem_mem hjE)
      unfold Aiur.Library.U32.base; omega
    exact hc hlt1 hlt2 h1
  cases hb : blake3PureWords8 bs
  cases expected
  have hw0 := hword 0 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_zero] at hw0
  have hw1 := hword 1 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw1
  have hw2 := hword 2 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw2
  have hw3 := hword 3 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw3
  have hw4 := hword 4 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw4
  have hw5 := hword 5 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw5
  have hw6 := hword 6 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw6
  have hw7 := hword 7 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw7
  congr

/-! ### 8.2 Authenticated Oracle Events, Consistency, Collision Extraction & Constructive `IxVMOracleStore` -/

/-- A single authenticated witness-I/O or BLAKE3 oracle observation recorded during an `IxVM`
circuit execution trace. Authenticated reads carry explicit `NativeInput` and
`blake3PureWords8 bs = key` proofs; tag reads carry explicit `< 2^56` bounds. -/
inductive OracleEvent : Type where
  | readClaim (key : DigestWords8) (bs : List UInt8)
  | readAuthClaim (key : DigestWords8) (bs : List UInt8)
      (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = key)
  | readChannel (ch : Nat) (key : DigestWords8) (bs : List UInt8)
  | readAuthChannel (ch : Nat) (key : DigestWords8) (bs : List UInt8)
      (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = key)
  | readTag (ch : Nat) (key : DigestWords8) (tag : Nat) (hLt : tag < 2 ^ 56)
  | readStream (ch idx len : Nat) (bs : List UInt8)
  | blake3Hash (inp : List UInt8) (out : List UInt8)
      (hNat : Blake3.Pure.NativeInput inp) (hOut : out = (Blake3.Pure.digest inp).toList)
  | blake3HashWords (inp : List UInt8) (out : DigestWords8)
      (hNat : Blake3.Pure.NativeInput inp) (hOut : out = blake3PureWords8 inp)

/-- Finite chronologically ordered log of oracle events observed in an `EvalFn` derivation. -/
abbrev OracleLog := List OracleEvent

/-- Key-response projection of an `OracleEvent` onto the 7 `IxVM` logical channels:
- `ch = 0`: claim bytes (`readClaim` / `readAuthClaim` / `readChannel 0` / `readAuthChannel 0`)
- `ch = 1`: assumption trees (`readChannel 1` / `readAuthChannel 1`)
- `ch = 2`: constants (`readChannel 2` / `readAuthChannel 2`)
- `ch = 4`: blobs (`readChannel 4` / `readAuthChannel 4`)
- `ch = 6`: role tables (`readChannel 6` / `readAuthChannel 6`)
- `ch = 7`: model hints (`readChannel 7` / `readAuthChannel 7`). -/
def OracleEvent.byteResp? : OracleEvent → Option (Nat × DigestWords8 × List UInt8)
  | .readClaim k bs => some (0, k, bs)
  | .readAuthClaim k bs _ _ => some (0, k, bs)
  | .readChannel ch k bs => some (ch, k, bs)
  | .readAuthChannel ch k bs _ _ => some (ch, k, bs)
  | .readTag _ _ _ _ | .readStream _ _ _ _ | .blake3Hash _ _ _ _ | .blake3HashWords _ _ _ _ => none

/-- Tag projection of an `OracleEvent` (`ch = 3`). -/
def OracleEvent.tagResp? : OracleEvent → Option (Nat × DigestWords8 × Nat)
  | .readTag ch k t _ => some (ch, k, t)
  | _ => none

/-- Every authenticated event on channels `0, 2, 4, 6` carries a real `blake3PureWords8` proof.
`RawAuthOk L` holds automatically whenever raw (unauthenticated) `readClaim`/`readChannel`
reads on channels `0, 2, 4, 6` are hash-verified (or absent, as when using `readAuthClaim` /
`readAuthChannel`). -/
def OracleLog.RawAuthOk (L : OracleLog) : Prop :=
  ∀ e ∈ L, ∀ ch k bs, e.byteResp? = some (ch, k, bs) →
    (ch = 0 ∨ ch = 2 ∨ ch = 4 ∨ ch = 6) → blake3PureWords8 bs = k

/-- Channel consistency of an oracle log: querying the same `(channel, key)` twice yields the
same byte payload (or tag). Note that on authenticated channels `0, 2, 4, 6`, any inconsistency
constructively exhibits an explicit BLAKE3-256 collision! -/
def OracleLog.ChannelConsistent (L : OracleLog) : Prop :=
  (∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k bs1 bs2,
    e1.byteResp? = some (ch, k, bs1) → e2.byteResp? = some (ch, k, bs2) → bs1 = bs2) ∧
  (∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k t1 t2,
    e1.tagResp? = some (ch, k, t1) → e2.tagResp? = some (ch, k, t2) → t1 = t2)

/-- **Cryptographic Collision Theorem**: if an execution log records two distinct byte payloads
`bs1 ≠ bs2` for the same key `k` on an authenticated channel (`readAuthClaim` or
`readAuthChannel`), they form an explicit BLAKE3-256 collision (`blake3PureWords8 bs1 =
blake3PureWords8 bs2`). -/
theorem OracleLog.authChannel_inconsistent_implies_blake3_collision {L : OracleLog}
    {e1 e2 : OracleEvent} (h1 : e1 ∈ L) (h2 : e2 ∈ L)
    {ch : Nat} {k : DigestWords8} {bs1 bs2 : List UInt8}
    (hAuth : L.RawAuthOk)
    (hch : ch = 0 ∨ ch = 2 ∨ ch = 4 ∨ ch = 6)
    (hr1 : e1.byteResp? = some (ch, k, bs1))
    (hr2 : e2.byteResp? = some (ch, k, bs2))
    (hne : bs1 ≠ bs2) :
    bs1 ≠ bs2 ∧ blake3PureWords8 bs1 = blake3PureWords8 bs2 :=
  ⟨hne, (hAuth e1 h1 ch k bs1 hr1 hch).trans (hAuth e2 h2 ch k bs2 hr2 hch).symm⟩

/-- Finite authenticated oracle store extracted from an `EvalFn` execution trace, carrying
exact `blake3PureWords8` authenticity invariants on all content-addressed channels
(`claim` ch 0, `consts` ch 2, `blobs` ch 4, `roles` ch 6) and the `< 2^56` bound on `tags` (ch 3). -/
structure IxVMOracleStore where
  claim : DigestWords8 → Option (List UInt8)
  trees : DigestWords8 → Option (List UInt8)
  consts : DigestWords8 → Option (List UInt8)
  tags : DigestWords8 → Nat
  blobs : DigestWords8 → Option (List UInt8)
  roles : DigestWords8 → Option (List UInt8)
  models : DigestWords8 → Option (List UInt8)
  claimAuth : ∀ k bs, claim k = some bs → blake3PureWords8 bs = k
  constAuth : ∀ k bs, consts k = some bs → blake3PureWords8 bs = k
  blobAuth : ∀ k bs, blobs k = some bs → blake3PureWords8 bs = k
  roleAuth : ∀ k bs, roles k = some bs → blake3PureWords8 bs = k
  tagBound : ∀ k, tags k < 2 ^ 56

/-- Empty `IxVMOracleStore`. -/
def IxVMOracleStore.empty : IxVMOracleStore where
  claim := fun _ => none
  trees := fun _ => none
  consts := fun _ => none
  tags := fun _ => 0
  blobs := fun _ => none
  roles := fun _ => none
  models := fun _ => none
  claimAuth := fun _ _ h => nomatch h
  constAuth := fun _ _ h => nomatch h
  blobAuth := fun _ _ h => nomatch h
  roleAuth := fun _ _ h => nomatch h
  tagBound := fun _ => by decide

/-- Lookup the first byte response in `L` matching `(ch, k)`. -/
def OracleLog.lookupBytes (L : OracleLog) (ch : Nat) (k : DigestWords8) : Option (List UInt8) :=
  L.findSome? fun e =>
    match e.byteResp? with
    | some (ch', k', bs) => if ch' == ch && k' == k then some bs else none
    | none => none

/-- Lookup the first tag response in `L` matching `(ch, k)` (defaulting to `0`). -/
def OracleLog.lookupTag (L : OracleLog) (ch : Nat) (k : DigestWords8) : Nat :=
  (L.findSome? fun e =>
    match e.tagResp? with
    | some (ch', k', t) => if ch' == ch && k' == k then some t else none
    | none => none).getD 0

private theorem lookupBytes_eq_some_inv {L : OracleLog} {ch : Nat} {k : DigestWords8}
    {bs : List UInt8} (h : L.lookupBytes ch k = some bs) :
    ∃ e ∈ L, e.byteResp? = some (ch, k, bs) := by
  induction L with
  | nil => simp [OracleLog.lookupBytes] at h
  | cons e rest ih =>
    simp only [OracleLog.lookupBytes, List.findSome?_cons] at h
    cases hr : e.byteResp? with
    | none =>
      rw [hr] at h; dsimp only at h
      obtain ⟨e', hm, hr'⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ hm, hr'⟩
    | some p =>
      rcases p with ⟨ch', k', bs'⟩
      rw [hr] at h; dsimp only at h
      by_cases hcond : (ch' == ch && k' == k) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hchEq, hkEq⟩ := hcond
        rw [hchEq, hkEq, h] at hr
        exact ⟨e, List.mem_cons_self, hr⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨e', hm, hr'⟩ := ih h
        exact ⟨e', List.mem_cons_of_mem _ hm, hr'⟩

private theorem lookupBytes_of_mem {L : OracleLog} (hCons : L.ChannelConsistent)
    {e : OracleEvent} (he : e ∈ L) {ch : Nat} {k : DigestWords8} {bs : List UInt8}
    (hr : e.byteResp? = some (ch, k, bs)) :
    L.lookupBytes ch k = some bs := by
  induction L with
  | nil => cases he
  | cons e0 rest ih =>
    simp only [OracleLog.lookupBytes, List.findSome?_cons]
    cases hr0 : e0.byteResp? with
    | none =>
      rcases List.mem_cons.mp he with heEq | htl
      · rw [heEq] at hr; rw [hr] at hr0; cases hr0
      · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                  fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl
    | some p =>
      rcases p with ⟨ch0, k0, bs0⟩
      by_cases hcond : (ch0 == ch && k0 == k) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hchEq, hkEq⟩ := hcond
        rw [hchEq, hkEq] at hr0
        exact hCons.1 e0 List.mem_cons_self e he ch k bs0 bs hr0 hr
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp he with heEq | htl
        · rw [heEq] at hr; rw [hr] at hr0
          injection hr0 with hp; simp only [Prod.mk.injEq] at hp
          obtain ⟨hchEq, hkEq, _⟩ := hp
          rw [hchEq, hkEq] at hcond
          simp at hcond
        · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                    fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl

private theorem lookupTag_lt (L : OracleLog) (ch : Nat) (k : DigestWords8) :
    L.lookupTag ch k < 2 ^ 56 := by
  induction L with
  | nil => unfold OracleLog.lookupTag; norm_num
  | cons e rest ih =>
    unfold OracleLog.lookupTag
    simp only [List.findSome?_cons]
    cases e with
    | readTag ch' k' t hlt =>
      simp only [OracleEvent.tagResp?]
      by_cases hcond : (ch' == ch && k' == k) = true
      · simp only [hcond, ↓reduceIte, Option.getD_some]; exact hlt
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ih
    | _ => simp only [OracleEvent.tagResp?]; exact ih

private theorem lookupTag_of_mem {L : OracleLog} (hCons : L.ChannelConsistent)
    {e : OracleEvent} (he : e ∈ L) {ch : Nat} {k : DigestWords8} {t : Nat}
    (hr : e.tagResp? = some (ch, k, t)) :
    L.lookupTag ch k = t := by
  induction L with
  | nil => cases he
  | cons e0 rest ih =>
    unfold OracleLog.lookupTag
    simp only [List.findSome?_cons]
    cases hr0 : e0.tagResp? with
    | none =>
      rcases List.mem_cons.mp he with heEq | htl
      · rw [heEq] at hr; rw [hr] at hr0; cases hr0
      · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                  fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl
    | some p =>
      rcases p with ⟨ch0, k0, t0⟩
      by_cases hcond : (ch0 == ch && k0 == k) = true
      · simp only [hcond, ↓reduceIte, Option.getD_some]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hchEq, hkEq⟩ := hcond
        rw [hchEq, hkEq] at hr0
        exact hCons.2 e0 List.mem_cons_self e he ch k t0 t hr0 hr
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp he with heEq | htl
        · rw [heEq] at hr; rw [hr] at hr0
          injection hr0 with hp; simp only [Prod.mk.injEq] at hp
          obtain ⟨hchEq, hkEq, _⟩ := hp
          rw [hchEq, hkEq] at hcond
          simp at hcond
        · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                    fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl

/-- Constructive finite `IxVMOracleStore` condensed directly from a `RawAuthOk` oracle log `L`. -/
def IxVMOracleStore.ofLog (L : OracleLog) (hAuth : L.RawAuthOk) : IxVMOracleStore where
  claim := L.lookupBytes 0
  trees := L.lookupBytes 1
  consts := L.lookupBytes 2
  tags := L.lookupTag 3
  blobs := L.lookupBytes 4
  roles := L.lookupBytes 6
  models := L.lookupBytes 7
  claimAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 0 k bs hr (Or.inl rfl)
  constAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 2 k bs hr (Or.inr (Or.inl rfl))
  blobAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 4 k bs hr (Or.inr (Or.inr (Or.inl rfl)))
  roleAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 6 k bs hr (Or.inr (Or.inr (Or.inr rfl)))
  tagBound := fun k => lookupTag_lt L 3 k

/-- Agreement of an `OracleEvent` with an authenticated `IxVMOracleStore`. -/
def OracleEvent.MatchesStore (S : IxVMOracleStore) : OracleEvent → Prop
  | .readClaim k bs => S.claim k = some bs
  | .readAuthClaim k bs _ _ => S.claim k = some bs ∧ blake3PureWords8 bs = k
  | .readChannel ch k bs =>
    (ch = 0 → S.claim k = some bs) ∧
    (ch = 1 → S.trees k = some bs) ∧
    (ch = 2 → S.consts k = some bs) ∧
    (ch = 4 → S.blobs k = some bs) ∧
    (ch = 6 → S.roles k = some bs) ∧
    (ch = 7 → S.models k = some bs)
  | .readAuthChannel ch k bs _ _ =>
    blake3PureWords8 bs = k ∧
    (ch = 0 → S.claim k = some bs) ∧
    (ch = 1 → S.trees k = some bs) ∧
    (ch = 2 → S.consts k = some bs) ∧
    (ch = 4 → S.blobs k = some bs) ∧
    (ch = 6 → S.roles k = some bs) ∧
    (ch = 7 → S.models k = some bs)
  | .readTag ch k t _ => ch = 3 → S.tags k = t
  | .readStream _ _ _ _ => True
  | .blake3Hash inp out _ _ => out = (Blake3.Pure.digest inp).toList
  | .blake3HashWords inp out _ _ => out = blake3PureWords8 inp

/-- **Constructive Finite Store Condensation Theorem**: every channel-consistent, authentic
`OracleLog` condenses to an explicit finite `S : IxVMOracleStore` matching every event in `L`. -/
theorem OracleLog.exists_authStore {L : OracleLog}
    (hCons : L.ChannelConsistent) (hAuth : L.RawAuthOk) :
    ∃ S : IxVMOracleStore, ∀ e ∈ L, e.MatchesStore S := by
  refine ⟨IxVMOracleStore.ofLog L hAuth, fun e he => ?_⟩
  cases e with
  | readClaim k bs =>
    exact lookupBytes_of_mem hCons he (e := .readClaim k bs) rfl
  | readAuthClaim k bs hNat ha =>
    exact ⟨lookupBytes_of_mem hCons he (e := .readAuthClaim k bs hNat ha) rfl, ha⟩
  | readChannel ch k bs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hch <;> subst hch <;>
      exact lookupBytes_of_mem hCons he (e := .readChannel _ k bs) rfl
  | readAuthChannel ch k bs hNat ha =>
    refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hch <;> subst hch <;>
      exact lookupBytes_of_mem hCons he (e := .readAuthChannel _ k bs hNat ha) rfl
  | readTag ch k t hlt =>
    intro hch; subst hch
    exact lookupTag_of_mem hCons he (e := .readTag 3 k t hlt) rfl
  | readStream _ _ _ _ => trivial
  | blake3Hash _ _ _ hout => exact hout
  | blake3HashWords _ _ _ hout => exact hout

/-! #### 8.2.1 Deriving consistency on authenticated channels modulo a run-relative BLAKE3 collision -/

/-- The content-addressed (BLAKE3-authenticated) `IxVM` byte channels: claim `0`, consts `2`,
blobs `4`, roles `6`. -/
def isAuthChannel (ch : Nat) : Prop := ch = 0 ∨ ch = 2 ∨ ch = 4 ∨ ch = 6

/-- Byte payload observed (returned on a byte channel or hashed by a BLAKE3 oracle call) by `ev`. -/
def OracleEvent.observedBytes? : OracleEvent → Option (List UInt8)
  | .readClaim _ bs => some bs
  | .readAuthClaim _ bs _ _ => some bs
  | .readChannel _ _ bs => some bs
  | .readAuthChannel _ _ bs _ _ => some bs
  | .blake3Hash inp _ _ _ => some inp
  | .blake3HashWords inp _ _ _ => some inp
  | .readTag _ _ _ _ | .readStream _ _ _ _ => none

theorem OracleEvent.observedBytes?_of_byteResp? {e : OracleEvent} {ch : Nat}
    {k : DigestWords8} {bs : List UInt8} (h : e.byteResp? = some (ch, k, bs)) :
    e.observedBytes? = some bs := by
  cases e with
  | readClaim _ _ | readAuthClaim _ _ _ _ | readChannel _ _ _ | readAuthChannel _ _ _ _ =>
    simp only [OracleEvent.byteResp?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  | readTag _ _ _ _ | readStream _ _ _ _ | blake3Hash _ _ _ _ | blake3HashWords _ _ _ _ =>
    cases h

/-- A run-relative BLAKE3-256 collision witnessed directly by two events recorded in `L`:
two distinct byte strings `bs1 ≠ bs2` actually observed during the execution producing `L` with
equal `blake3PureWords8` digests. Unlike a global existential over all `List UInt8` (which holds
vacuously by pigeonhole), this predicate is strictly scoped to the finite log `L`. -/
def OracleLog.HasBlake3Collision8 (L : OracleLog) : Prop :=
  ∃ e1 ∈ L, ∃ e2 ∈ L, ∃ bs1 bs2 : List UInt8,
    e1.observedBytes? = some bs1 ∧ e2.observedBytes? = some bs2 ∧
    bs1 ≠ bs2 ∧ blake3PureWords8 bs1 = blake3PureWords8 bs2

theorem OracleLog.not_hasBlake3Collision8_nil : ¬ OracleLog.HasBlake3Collision8 [] := by
  intro h
  obtain ⟨_, h1, _⟩ := h
  cases h1

theorem OracleLog.not_hasBlake3Collision8_singleton (e : OracleEvent) :
    ¬ OracleLog.HasBlake3Collision8 [e] := by
  intro h
  obtain ⟨e1, h1, e2, h2, bs1, bs2, ho1, ho2, hne, _⟩ := h
  simp only [List.mem_singleton] at h1 h2
  subst h1; subst h2
  rw [ho1, Option.some.injEq] at ho2
  exact hne ho2

/-- Byte-response consistency of a log restricted to channels satisfying `P`. -/
def OracleLog.ByteConsistentOn (L : OracleLog) (P : Nat → Prop) : Prop :=
  ∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k bs1 bs2, P ch →
    e1.byteResp? = some (ch, k, bs1) → e2.byteResp? = some (ch, k, bs2) → bs1 = bs2

/-- Tag-response consistency of a log. -/
def OracleLog.TagConsistent (L : OracleLog) : Prop :=
  ∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k t1 t2,
    e1.tagResp? = some (ch, k, t1) → e2.tagResp? = some (ch, k, t2) → t1 = t2

/-- Per-event authenticity: every byte response on an authenticated channel carries
`blake3PureWords8 bs = k`. Holds for every `readAuthClaim` / `readAuthChannel` event and for
every non-byte event; fails only for raw reads on channels `0, 2, 4, 6` with a mismatching key. -/
def OracleEvent.AuthOk (ev : OracleEvent) : Prop :=
  ∀ ch k bs, ev.byteResp? = some (ch, k, bs) → isAuthChannel ch → blake3PureWords8 bs = k

theorem OracleEvent.authOk_readAuthClaim {k : DigestWords8} {bs : List UInt8}
    (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = k) :
    (OracleEvent.readAuthClaim k bs hNat hAuth).AuthOk := by
  intro ch k' bs' hr _
  simp only [OracleEvent.byteResp?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl, rfl⟩ := hr
  exact hAuth

theorem OracleEvent.authOk_readAuthChannel {ch : Nat} {k : DigestWords8} {bs : List UInt8}
    (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = k) :
    (OracleEvent.readAuthChannel ch k bs hNat hAuth).AuthOk := by
  intro ch' k' bs' hr _
  simp only [OracleEvent.byteResp?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl, rfl⟩ := hr
  exact hAuth

theorem OracleLog.rawAuthOk_of_forall_authOk {L : OracleLog}
    (h : ∀ e ∈ L, e.AuthOk) : L.RawAuthOk :=
  fun e he ch k bs hr hch => h e he ch k bs hr hch

/-- **Consistency on authenticated channels, modulo a run-relative BLAKE3 collision**: any
authentic log `L` is byte-consistent on channels `0, 2, 4, 6`, or `L` itself witnesses two
distinct observed byte payloads with equal `blake3PureWords8` digests. -/
theorem OracleLog.authConsistent_or_collision {L : OracleLog} (hAuth : L.RawAuthOk) :
    L.ByteConsistentOn isAuthChannel ∨ L.HasBlake3Collision8 := by
  by_cases hcol : L.HasBlake3Collision8
  · exact Or.inr hcol
  · refine Or.inl fun e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2 => ?_
    by_contra hne
    exact hcol ⟨e1, h1, e2, h2, bs1, bs2,
      OracleEvent.observedBytes?_of_byteResp? hr1,
      OracleEvent.observedBytes?_of_byteResp? hr2,
      hne,
      (hAuth e1 h1 ch k bs1 hr1 hch).trans (hAuth e2 h2 ch k bs2 hr2 hch).symm⟩

theorem OracleLog.channelConsistent_of_parts {L : OracleLog}
    (hA : L.ByteConsistentOn isAuthChannel)
    (hN : L.ByteConsistentOn (fun ch => ¬ isAuthChannel ch))
    (hT : L.TagConsistent) : L.ChannelConsistent := by
  refine ⟨fun e1 h1 e2 h2 ch k bs1 bs2 hr1 hr2 => ?_, hT⟩
  by_cases hch : isAuthChannel ch
  · exact hA e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2
  · exact hN e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2

/-- **Store condensation, modulo a run-relative BLAKE3 collision**: an authentic log `L` that is
consistent on the non-authenticated byte channels and on tags condenses to a finite
`IxVMOracleStore` matching every event, unless `L` itself witnesses a BLAKE3-256 collision. -/
theorem OracleLog.exists_authStore_or_collision {L : OracleLog}
    (hAuth : L.RawAuthOk)
    (hN : L.ByteConsistentOn (fun ch => ¬ isAuthChannel ch))
    (hT : L.TagConsistent) :
    (∃ S : IxVMOracleStore, ∀ e ∈ L, e.MatchesStore S) ∨ L.HasBlake3Collision8 := by
  rcases OracleLog.authConsistent_or_collision hAuth with hA | hcol
  · exact Or.inl (OracleLog.exists_authStore (OracleLog.channelConsistent_of_parts hA hN hT) hAuth)
  · exact Or.inr hcol

/-! ### 8.3 Per-Op Lowered Soundness for All 10 IxVM / BLAKE3 Intrinsics -/

/-- Certified soundness of `ixvm.io.read_auth_claim` (zero-copy `Bytes::Stream` return):
extracts a finite `bs : List UInt8` represented by `r` (`ByteStreamRel h' bs r`) AND, under
`U32.Compatible F` + `NativeInput bs`, proves **`blake3PureWords8 bs = key`**! -/
theorem evalExpr_ixvm_readAuthClaim_stream_sound {world : World F}
    (hc : Aiur.Library.U32.Compatible F)
    (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    {locals : Environment F Nat}
    {wVars : List String} (hlenW : wVars.length = 8)
    {key : DigestWords8} (hKeyLt : key.allLt32)
    (hFindW : ∀ j (hj : j < 8),
      locals.find? (·.1 == wVars[j]'(hlenW ▸ hj)) =
        some (wVars[j]'(hlenW ▸ hj), .field ((key.toList[j]'(by simp [DigestWords8.toList]; exact hj) : Nat) : F)))
    (hNeAuth : ∀ v ∈ wVars, v ≠ "_auth_dig" ∧ v ≠ "_auth_s")
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (authStreamExpr
        (callE "IxVMIO::read_claim" (wVars.map vE))
        (wVars.map vE) (vE "_auth_s"))) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      (Blake3.Pure.NativeInput bs → blake3PureWords8 bs = key) := by
  have hRaw : ∀ vS h1,
      EvalExpr world [] locals (qualifyExprF F (callE "IxVMIO::read_claim" (wVars.map vE))) h vS h1 →
      Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS := by
    intro vS h1 evC
    have hqC : qualifyName "IxVMIO::read_claim" = "IxVMIO::read_claim" := rfl
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqC] at evC
    obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evC
    have hvlen : vals.length = 8 := by
      have := evalArgs_length eva
      simp [hlenW] at this; exact this
    have hextA : Heap.Extends h hm := by
      obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva
      exact evAN.heap_extends
    rcases vals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hvlen
    obtain ⟨hextR, bs, hStream, _⟩ := ixvmIo_read_claim_sound hix hcal
    exact ⟨hextA.trans hextR, bs, hStream⟩
  obtain ⟨ext, bs, hStream, hValid, hWords⟩ := evalExpr_authStream_zeroCopy_sound hb3 hRaw ev
  refine ⟨ext, bs, hStream, hValid, fun hNat => ?_⟩
  refine packDigest_eq_expected_implies_blake3PureWords8 hc hNat hKeyLt fun j hj => ?_
  have hjMap : j < (wVars.map vE).length := by simp [hlenW, hj]
  obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j hjMap
  simp only [List.getElem_map, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at hev
  obtain ⟨hfind, _⟩ := evalExpr_var_inv hev
  have hne := hNeAuth (wVars[j]'(hlenW ▸ hj)) (List.getElem_mem _)
  have hb1 : ("_auth_dig" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.1]
  have hb2 : ("_auth_s" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.2]
  simp only [List.find?_cons, hb1, hb2] at hfind
  rw [hFindW j hj] at hfind
  injection hfind with hp; injection hp with _ hveq
  exact (Value.field.inj hveq).symm

/-- Certified soundness of `ixvm.io.read_auth_channel` (zero-copy `Bytes::Stream` return):
extracts a finite `bs : List UInt8` represented by `r` (`ByteStreamRel h' bs r`) AND, under
`U32.Compatible F` + `NativeInput bs`, proves **`blake3PureWords8 bs = key`**! -/
theorem evalExpr_ixvm_readAuthChannel_stream_sound {world : World F}
    (hc : Aiur.Library.U32.Compatible F)
    (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    {locals : Environment F Nat}
    {chE : Expr} {wVars : List String} (hlenW : wVars.length = 8)
    {key : DigestWords8} (hKeyLt : key.allLt32)
    (hFindW : ∀ j (hj : j < 8),
      locals.find? (·.1 == wVars[j]'(hlenW ▸ hj)) =
        some (wVars[j]'(hlenW ▸ hj), .field ((key.toList[j]'(by simp [DigestWords8.toList]; exact hj) : Nat) : F)))
    (hNeAuth : ∀ v ∈ wVars, v ≠ "_auth_dig" ∧ v ≠ "_auth_s")
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (authStreamExpr
        (callE "IxVMIO::read_info_words" (chE :: wVars.map vE))
        (wVars.map vE) (vE "_auth_s"))) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      (Blake3.Pure.NativeInput bs → blake3PureWords8 bs = key) := by
  have hRaw : ∀ vS h1,
      EvalExpr world [] locals
        (qualifyExprF F (callE "IxVMIO::read_info_words" (chE :: wVars.map vE))) h vS h1 →
      Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS := by
    intro vS h1 evC
    have hqC : qualifyName "IxVMIO::read_info_words" = "IxVMIO::read_info_words" := rfl
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqC] at evC
    obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evC
    have hvlen : vals.length = 9 := by
      have := evalArgs_length eva
      simp [hlenW] at this; exact this
    have hextA : Heap.Extends h hm := by
      obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva
      exact evAN.heap_extends
    rcases vals with _ | ⟨vc, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hvlen
    obtain ⟨hextR, bs, hStream, _⟩ := WitnessIO.ixvmIo_read_info_words_sound hix hcal
    exact ⟨hextA.trans hextR, bs, hStream⟩
  obtain ⟨ext, bs, hStream, hValid, hWords⟩ := evalExpr_authStream_zeroCopy_sound hb3 hRaw ev
  refine ⟨ext, bs, hStream, hValid, fun hNat => ?_⟩
  refine packDigest_eq_expected_implies_blake3PureWords8 hc hNat hKeyLt fun j hj => ?_
  have hjMap : j < (wVars.map vE).length := by simp [hlenW, hj]
  obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j hjMap
  simp only [List.getElem_map, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at hev
  obtain ⟨hfind, _⟩ := evalExpr_var_inv hev
  have hne := hNeAuth (wVars[j]'(hlenW ▸ hj)) (List.getElem_mem _)
  have hb1 : ("_auth_dig" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.1]
  have hb2 : ("_auth_s" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.2]
  simp only [List.find?_cons, hb1, hb2] at hfind
  rw [hFindW j hj] at hfind
  injection hfind with hp; injection hp with _ hveq
  exact (Value.field.inj hveq).symm

/-- Certified soundness of `blake3.hash_words` on `Bytes::Stream` returning `[Field; 8]`:
returns the exact field-cast of `blake3PureWords8 bs` under `NativeInput bs`. -/
theorem evalExpr_blake3_hashWords_stream_sound {world : World F}
    (hb3 : Blake3Contracts world)
    {locals : Environment F Nat} {bsVar : String}
    {bytes : List UInt8} {vBs r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == bsVar) = some (bsVar, vBs))
    (hStream : ByteStreamRel h bytes vBs)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bsVar]])) h r h') :
    Heap.Extends h h' ∧
    r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field) ∧
    (Blake3.Pure.NativeInput bytes →
      r = .tuple (((blake3PureWords8 bytes).toList.map (Nat.cast : Nat → F)).map .field)) := by
  have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqP, hqH] at ev
  obtain ⟨vCv, h1, evHash, hcalP⟩ := evalExpr_call1_inv ev
  obtain ⟨vArg, h0, evVar, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evVar
  rw [hFind] at hl; injection hl with hp; injection hp with _ hEq; subst hEq
  obtain ⟨ext1, rfl⟩ := hb3.hash hStream hcalH
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest hcalP
  exact ⟨ext1, rfl, fun hNat => by rw [packDigest_eq_blake3PureWords8 hNat]⟩

/-- Certified soundness of `ixvm.io.read_claim` (raw `Bytes::Stream` form). -/
theorem evalExpr_ixvm_readClaim_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {argEs : List Expr} (hlen : argEs.length = 8)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (callE "IxVMIO::read_claim" argEs)) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hq : qualifyName "IxVMIO::read_claim" = "IxVMIO::read_claim" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] at ev
  obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
  have hvlen : vals.length = 8 := by
    have := evalArgs_length eva; simp [hlen] at this; exact this
  have hextA : Heap.Extends h hm := by
    obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva; exact evAN.heap_extends
  rcases vals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hvlen
  obtain ⟨hextR, bs, hStream, hVal⟩ := ixvmIo_read_claim_sound hix hcal
  exact ⟨hextA.trans hextR, bs, hStream, hVal⟩

/-- Certified soundness of `ixvm.io.read_channel_words` (raw `Bytes::Stream` form). -/
theorem evalExpr_ixvm_readChannelWords_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {argEs : List Expr} (hlen : argEs.length = 9)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_info_words" argEs)) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hq : qualifyName "IxVMIO::read_info_words" = "IxVMIO::read_info_words" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] at ev
  obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
  have hvlen : vals.length = 9 := by
    have := evalArgs_length eva; simp [hlen] at this; exact this
  have hextA : Heap.Extends h hm := by
    obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva; exact evAN.heap_extends
  rcases vals with _ | ⟨vc, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hvlen
  obtain ⟨hextR, bs, hStream, hVal⟩ := WitnessIO.ixvmIo_read_info_words_sound hix hcal
  exact ⟨hextA.trans hextR, bs, hStream, hVal⟩

/-- Certified soundness of `ixvm.io.read_tag_words` (returning a canonical `< 2^56` field tag). -/
theorem evalExpr_ixvm_readTagWords_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {argEs : List Expr} (hlen : argEs.length = 9)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_tag_words" argEs)) h r h') :
    Heap.Extends h h' ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) := by
  have hq : qualifyName "IxVMIO::read_tag_words" = "IxVMIO::read_tag_words" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] at ev
  obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
  have hvlen : vals.length = 9 := by
    have := evalArgs_length eva; simp [hlen] at this; exact this
  have hextA : Heap.Extends h hm := by
    obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva; exact evAN.heap_extends
  rcases vals with _ | ⟨vc, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hvlen
  obtain ⟨heqH, n, hlt, hr⟩ := WitnessIO.ixvmIo_read_tag_words_sound hix hcal
  subst heqH
  exact ⟨hextA, n, hlt, hr⟩

/-- Certified soundness of `ixvm.io.read_stream` (raw `Bytes::Stream` form). -/
theorem evalExpr_ixvm_readStream_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {eCh eIdx eLen : Expr}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_stream" [eCh, eIdx, eLen])) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hq : qualifyName "IxVMIO::read_stream" = "IxVMIO::read_stream" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
  obtain ⟨v0, v1, v2, h1, h2, h3, e0, e1, e2, hcal⟩ := evalExpr_call3_inv ev
  have ext1 : Heap.Extends h h1 := (Backward.EvalExprN.ofEvalExpr e0).choose_spec.heap_extends
  have ext2 : Heap.Extends h1 h2 := (Backward.EvalExprN.ofEvalExpr e1).choose_spec.heap_extends
  have ext3 : Heap.Extends h2 h3 := (Backward.EvalExprN.ofEvalExpr e2).choose_spec.heap_extends
  obtain ⟨extR, bs, hStream, hVal⟩ := ixvmIo_read_stream_sound hix hcal
  exact ⟨ext1.trans (ext2.trans (ext3.trans extR)), bs, hStream, hVal⟩

/-! ### 8.4 Relational `OracleBackwardSim` (`EvalOracleFn` → Existential `S : IxVMOracleStore`) -/

/-- Oracle-step relation assigning an authenticated `OracleEvent` to each oracle-function call
`(nm, args, h, r, h')` executed in the lowered world. -/
abbrev OracleStepRel (F : Type) :=
  String → List (SourceValue F) → Heap F → SourceValue F → Heap F → OracleEvent → Prop

mutual

/-- Relational oracle-instrumented expression evaluation in `wOrig`: mirrors `EvalExpr wOrig`
step-for-step while delegating oracle-intrinsic calls (`nm ∈ oracleNames`) to `step` and
accumulating the exact chronological `OracleLog` of every oracle/BLAKE3 observation! -/
inductive EvalOracleExpr (wOrig : World F) (step : OracleStepRel F) :
    Aiur.Generic.SourceSemantics.Types → Environment F Nat → Aiur.Generic.Expr F →
    Heap F → SourceValue F → Heap F → OracleLog → Prop where
  | literal {ts loc c h} :
      EvalOracleExpr wOrig step ts loc (.literal c) h (.field c) h []
  | var {ts loc x v h} :
      loc.find? (·.1 == x) = some (x, v) →
      EvalOracleExpr wOrig step ts loc (.var x) h v h []
  | global {ts loc nm type pat body v h h' L} :
      wOrig.constant nm (type.subst ts) = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      EvalOracleExpr wOrig step [] [] body h v h' L →
      EvalOracleExpr wOrig step ts loc (.global nm (some type)) h v h' L
  | tuple {ts loc xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.tuple xs) h (.tuple vs) h' L
  | array {ts loc xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.array xs) h (.tuple vs) h' L
  | «repeat» {ts loc x n v h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      EvalOracleExpr wOrig step ts loc (.repeat x n) h (.tuple (List.replicate n v)) h' L
  | index {ts loc x i v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      projectValue v i = .ok w →
      EvalOracleExpr wOrig step ts loc (.index x i) h w h' L
  | slice {ts loc x a b v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      sliceValue v a b = .ok w →
      EvalOracleExpr wOrig step ts loc (.slice x a b) h w h' L
  | builtin {ts loc op xs vs r h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply vs = .ok r)
        (fun l => (Aiur.Generic.Builtin.debug l).apply vs = .ok r)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply vs = .ok r)
        (Aiur.Generic.Builtin.ptrEqEval h' vs r)
        op →
      EvalOracleExpr wOrig step ts loc (.builtin op xs) h r h' L
  | update {ts loc paths xs vs r h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      Aiur.Generic.Update.value ts paths vs = .ok r →
      EvalOracleExpr wOrig step ts loc (.update paths xs) h r h' L
  | record {ts loc head xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.record head xs) h
        (.construct (constructorName ts head.type) Aiur.Generic.structConstructor
          (head.order vs (.tuple []))) h' L
  | member {ts loc x f v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      Aiur.Generic.SourceSemantics.memberValue ts f v = .ok w →
      EvalOracleExpr wOrig step ts loc (.member x f) h w h' L
  | construct {ts loc ty targs ctor xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.construct ty targs ctor xs) h
        (.construct (instanceName ts ty targs) ctor vs) h' L
  | constructAs {ts loc params t ctor xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.constructAs params t ctor xs) h
        (.construct (constructorName ts t) ctor vs) h' L
  | project {ts loc x i v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      projectValue v i = .ok w →
      EvalOracleExpr wOrig step ts loc (.project x i) h w h' L
  | letValue {ts loc pat x b v binds r h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc x h v h1 L1 →
      wOrig.matchPattern ts h1 pat v = .ok (some binds) →
      EvalOracleExpr wOrig step ts (binds ++ loc) b h1 r h2 L2 →
      EvalOracleExpr wOrig step ts loc (.letValue pat x b) h r h2 (L1 ++ L2)
  | store {ts loc x v h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      EvalOracleExpr wOrig step ts loc (.store x) h (.ptr v.type h'.length) (h' ++ [v]) L
  | load {ts loc x p v h h' L} :
      EvalOracleExpr wOrig step ts loc x h p h' L →
      loadValue h' p = .ok v →
      EvalOracleExpr wOrig step ts loc (.load x) h v h' L
  | hint {ts loc ty x ch v c h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      wOrig.typed (ty.subst ts).toCore c = true →
      EvalOracleExpr wOrig step ts loc (.hint ty x ch) h c.toValue h' L
  | neg {ts loc x v r h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      evalNeg v = .ok r →
      EvalOracleExpr wOrig step ts loc (.neg x) h r h' L
  | binary {ts loc op x y vx vy r h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc x h vx h1 L1 →
      EvalOracleExpr wOrig step ts loc y h1 vy h2 L2 →
      evalBinOp op vx vy = .ok r →
      EvalOracleExpr wOrig step ts loc (.binary op x y) h r h2 (L1 ++ L2)
  | call {ts loc nm targs xs vs r h h1 h2 L1 L2} :
      EvalOracleArgs wOrig step ts loc xs h vs h1 L1 →
      EvalOracleFn wOrig step (instanceName ts nm targs) vs h1 r h2 L2 →
      EvalOracleExpr wOrig step ts loc (.call nm targs xs) h r h2 (L1 ++ L2)
  | matchValue {ts loc s arms v binds body r h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc s h v h1 L1 →
      SourceSemantics.selectArm wOrig ts h1 v arms = .ok (some (binds, body)) →
      EvalOracleExpr wOrig step ts (binds ++ loc) body h1 r h2 L2 →
      EvalOracleExpr wOrig step ts loc (.matchValue s arms) h r h2 (L1 ++ L2)

inductive EvalOracleArgs (wOrig : World F) (step : OracleStepRel F) :
    Aiur.Generic.SourceSemantics.Types → Environment F Nat → List (Aiur.Generic.Expr F) →
    Heap F → List (SourceValue F) → Heap F → OracleLog → Prop where
  | nil {ts loc h} :
      EvalOracleArgs wOrig step ts loc [] h [] h []
  | cons {ts loc x xs v vs h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc x h v h1 L1 →
      EvalOracleArgs wOrig step ts loc xs h1 vs h2 L2 →
      EvalOracleArgs wOrig step ts loc (x :: xs) h (v :: vs) h2 (L1 ++ L2)

inductive EvalOracleFn (wOrig : World F) (step : OracleStepRel F) :
    String → List (SourceValue F) → Heap F → SourceValue F → Heap F → OracleLog → Prop where
  | oracle {nm args h r h' ev} :
      step nm args h r h' ev →
      EvalOracleFn wOrig step nm args h r h' [ev]
  | intro {nm args ts loc body h r h' L} :
      wOrig.prepare nm args = .ok (ts, loc, body) →
      EvalOracleExpr wOrig step ts loc body h r h' L →
      EvalOracleFn wOrig step nm args h r h' L

end

/-- Structural specification linking a lowered world `wMid` (containing `IxVMIO::*`, `Blake3::*`,
and any synthesized adapters) back to a clean reference world `wOrig` plus an oracle-event
handler `step : OracleStepRel F` on `oracleFns` (the bound `ixvm.io.*` / `blake3.*` functions). -/
structure OracleWorldSpec (wMid wOrig : World F) (oracleFns : List String)
    (step : OracleStepRel F) : Prop where
  aux : SameAuxWorld wMid wOrig
  plainMid : ∀ nm args ts loc body,
    nm ∉ oracleFns →
    wMid.prepare nm args = .ok (ts, loc, body) →
    isPlainExpr body = true
  plainConst : ∀ nm ty pat body,
    wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    isPlainExpr body = true
  nonOracleAgree : ∀ nm args res,
    nm ∉ oracleFns →
    wMid.prepare nm args = .ok res →
    wOrig.prepare nm args = .ok res
  oracleSound : ∀ nm ∈ oracleFns, ∀ args h r h',
    EvalFn wMid nm args h r h' →
    ∃ ev : OracleEvent, step nm args h r h' ev

omit [Field F] in
private theorem selectArm_plain {w : World F} {ts : Aiur.Generic.SourceSemantics.Types}
    {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      isPlainArms arms = true →
      SourceSemantics.selectArm w ts h v arms = .ok (some (bs, body)) →
      isPlainExpr body = true
  | [], _, _, _, hs => by simp [SourceSemantics.selectArm] at hs
  | (pat, b) :: rest, bs, body, hp, hs => by
    simp only [isPlainArms, Bool.and_eq_true] at hp
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern ts h pat v with
    | error _ => rw [hm] at hs; cases hs
    | ok o =>
      rw [hm] at hs
      cases o with
      | some binds =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        exact hp.1
      | none => exact selectArm_plain hp.2 hs

mutual

private theorem evalExprN_oracle_sim {wMid wOrig : World F} {step : OracleStepRel F} {d : Nat}
    (haux : SameAuxWorld wMid wOrig)
    (hconst : ∀ nm ty pat body,
      wMid.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      isPlainExpr body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h',
      Backward.EvalFnN wMid d' nm args h r h' →
      ∃ L, EvalOracleFn wOrig step nm args h r h' L) :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F},
      isPlainExpr e = true →
      Backward.EvalExprN wMid d ts loc e h r h' →
      ∃ L, EvalOracleExpr wOrig step ts loc e h r h' L
  | _, _, _, _, _, _, _, .literal => ⟨[], .literal⟩
  | _, _, _, _, _, _, _, .var hl => ⟨[], .var hl⟩
  | _, _, _, _, _, _, _, .global hl hi v => by
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall (hconst _ _ _ _ hl hi) v
    exact ⟨L, .global (by rw [← haux.constant_eq]; exact hl) hi hL⟩
  | _, _, _, _, _, _, hp, .tuple xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .tuple hL⟩
  | _, _, _, _, _, _, hp, .array xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .array hL⟩
  | _, _, _, _, _, _, hp, .repeat v => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .«repeat» hL⟩
  | _, _, _, _, _, _, hp, .index v hi => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .index hL hi⟩
  | _, _, _, _, _, _, hp, .slice v hs => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .slice hL hs⟩
  | _, _, _, _, _, _, hp, .builtin xs ha => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .builtin hL ha⟩
  | _, _, _, _, _, _, hp, .update xs ha => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .update hL ha⟩
  | _, _, _, _, _, _, hp, .record xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .record hL⟩
  | _, _, _, _, _, _, hp, .member v hm => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .member hL hm⟩
  | _, _, _, _, _, _, hp, .construct xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .construct hL⟩
  | _, _, _, _, _, _, hp, .constructAs xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .constructAs hL⟩
  | _, _, _, _, _, _, hp, .project v hi => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .project hL hi⟩
  | _, _, _, _, _, _, hp, .letValue v hm b => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 v
    obtain ⟨L2, hL2⟩ := evalExprN_oracle_sim haux hconst hcall hp.2 b
    exact ⟨L1 ++ L2, .letValue hL1 (by rw [← haux.matchPattern_eq]; exact hm) hL2⟩
  | _, _, _, _, _, _, hp, .store v => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .store hL⟩
  | _, _, _, _, _, _, hp, .load v hl => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .load hL hl⟩
  | _, _, _, _, _, _, hp, .hint k ht => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp k
    exact ⟨L, .hint hL (by rw [← haux.typed_eq]; exact ht)⟩
  | _, _, _, _, _, _, hp, .neg v hop => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .neg hL hop⟩
  | _, _, _, _, _, _, hp, .binary l r hop => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 l
    obtain ⟨L2, hL2⟩ := evalExprN_oracle_sim haux hconst hcall hp.2 r
    exact ⟨L1 ++ L2, .binary hL1 hL2 hop⟩
  | _, _, _, _, _, _, hp, .call hlt xs cal => by
    obtain ⟨L1, hL1⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    obtain ⟨L2, hL2⟩ := hcall _ hlt _ _ _ _ _ cal
    exact ⟨L1 ++ L2, .call hL1 hL2⟩
  | _, _, _, _, _, _, hp, .matchValue v hs b => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 v
    obtain ⟨L2, hL2⟩ := evalExprN_oracle_sim haux hconst hcall (selectArm_plain hp.2 hs) b
    exact ⟨L1 ++ L2, .matchValue hL1 (by rw [← haux.selectArm_eq]; exact hs) hL2⟩
  | _, _, _, _, _, _, hp, .block _ => by simp [isPlainExpr] at hp
  | _, _, _, _, _, _, hp, .blockExit _ => by simp [isPlainExpr] at hp

private theorem evalArgsN_oracle_sim {wMid wOrig : World F} {step : OracleStepRel F} {d : Nat}
    (haux : SameAuxWorld wMid wOrig)
    (hconst : ∀ nm ty pat body,
      wMid.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      isPlainExpr body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h',
      Backward.EvalFnN wMid d' nm args h r h' →
      ∃ L, EvalOracleFn wOrig step nm args h r h' L) :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      isPlainList es = true →
      Backward.EvalArgsN wMid d ts loc es h vs h' →
      ∃ L, EvalOracleArgs wOrig step ts loc es h vs h' L
  | _, _, _, _, _, _, _, .nil => ⟨[], .nil⟩
  | _, _, _, _, _, _, hp, .cons hd tl => by
    simp only [isPlainList, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 hd
    obtain ⟨L2, hL2⟩ := evalArgsN_oracle_sim haux hconst hcall hp.2 tl
    exact ⟨L1 ++ L2, .cons hL1 hL2⟩

end

/-- **Relational `OracleBackwardSim` (Core Trace Extraction Theorem)**:
any accepted `EvalFn` derivation in the lowered world `wMid` (containing `IxVMIO::*` + `Blake3::*`
+ adapters) simulates backward into an `EvalOracleFn` derivation in `wOrig` producing an exact
finite chronological `L : OracleLog` recording every oracle/BLAKE3 observation made during
execution! -/
theorem oracleBackwardSim_core {wMid wOrig : World F}
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wMid nm args h r h') :
    ∃ L : OracleLog, EvalOracleFn wOrig step nm args h r h' L := by
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  revert nm args h h' r ev evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm args h h' r ev evN
    by_cases hor : nm ∈ oracleFns
    · obtain ⟨oEv, hoEv⟩ := hSpec.oracleSound nm hor args h r h' ev
      exact ⟨[oEv], .oracle hoEv⟩
    · have hcall : ∀ d' < d, ∀ nm' args' h1 r1 h2,
          Backward.EvalFnN wMid d' nm' args' h1 r1 h2 →
          ∃ L, EvalOracleFn wOrig step nm' args' h1 r1 h2 L :=
        fun d' hlt nm' args' h1 r1 h2 e => ih d' hlt e.toEvalFn e
      cases evN with
      | intro prep body =>
        have hpl := hSpec.plainMid nm args _ _ _ hor prep
        obtain ⟨L, hL⟩ := evalExprN_oracle_sim hSpec.aux hSpec.plainConst hcall hpl body
        exact ⟨L, .intro (hSpec.nonOracleAgree nm args _ hor prep) hL⟩
      | returned prep body =>
        have hpl := hSpec.plainMid nm args _ _ _ hor prep
        exact False.elim (Gadgets.no_evalExit_of_plain hpl body.toEvalExit)

/-- **Relational `OracleBackwardSim` with Existential Finite `IxVMOracleStore`**:
combines `oracleBackwardSim_core` with `OracleLog.exists_authStore` so every accepted `EvalFn`
derivation (whose recorded oracle log is channel-consistent and hash-authentic on channels
`0, 2, 4, 6`) yields BOTH an exact `EvalOracleFn` trace `L` AND an explicit finite
`S : IxVMOracleStore` agreeing with every event in `L` and carrying real `blake3PureWords8`
authenticity invariants! -/
theorem oracleBackwardSim_exists_store {wMid wOrig : World F}
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hLogOk : ∀ L, EvalOracleFn wOrig step nm args h r h' L →
      L.ChannelConsistent ∧ L.RawAuthOk)
    (ev : EvalFn wMid nm args h r h') :
    ∃ (S : IxVMOracleStore) (L : OracleLog),
      EvalOracleFn wOrig step nm args h r h' L ∧
      ∀ e ∈ L, e.MatchesStore S := by
  obtain ⟨L, hEval⟩ := oracleBackwardSim_core hSpec ev
  obtain ⟨hCons, hAuth⟩ := hLogOk L hEval
  obtain ⟨S, hMatch⟩ := OracleLog.exists_authStore hCons hAuth
  exact ⟨S, L, hEval, hMatch⟩

/-- **Pruned Relational `OracleBackwardSim` with Existential Finite `IxVMOracleStore`**:
composes `pruneUnreachable_backward` (from `wPruned` to `wMid`) directly with
`oracleBackwardSim_exists_store`! -/
theorem oracleBackwardSim_pruned_exists_store {wPruned wMid wOrig : World F}
    {fnsPruned fnsMid : List Fn} {roots : List String}
    (hPrunedEq : fnsPruned = pruneUnreachable roots fnsMid)
    (hauxPM : SameAuxWorld wPruned wMid)
    (hPrunedHas : WorldHasFns wPruned fnsPruned)
    (hMidProv : WorldProvidesFns wMid fnsMid)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ fnsPruned, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hLogOk : ∀ L, EvalOracleFn wOrig step nm args h r h' L →
      L.ChannelConsistent ∧ L.RawAuthOk)
    (ev : EvalFn wPruned nm args h r h') :
    ∃ (S : IxVMOracleStore) (L : OracleLog),
      EvalOracleFn wOrig step nm args h r h' L ∧
      ∀ e ∈ L, e.MatchesStore S := by
  subst hPrunedEq
  have evMid : EvalFn wMid nm args h r h' :=
    pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact oracleBackwardSim_exists_store hSpec hLogOk evMid

/-! #### 8.4.1 Every recorded event comes from the oracle step relation -/

/-- Every event of `L` is produced by one `step` instance. -/
def StepLog (step : OracleStepRel F) (L : OracleLog) : Prop :=
  ∀ ev ∈ L, ∃ nm args h r h', step nm args h r h' ev

omit [Field F] [DecidableEq F] in
theorem StepLog.nil (step : OracleStepRel F) : StepLog step [] := fun _ h => nomatch h

omit [Field F] [DecidableEq F] in
theorem StepLog.append {step : OracleStepRel F} {L1 L2 : OracleLog}
    (h1 : StepLog step L1) (h2 : StepLog step L2) : StepLog step (L1 ++ L2) := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact h1 ev h
  · exact h2 ev h

mutual

theorem EvalOracleExpr.stepLog {wOrig : World F} {step : OracleStepRel F} :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {L : OracleLog},
      EvalOracleExpr wOrig step ts loc e h r h' L → StepLog step L
  | _, _, _, _, _, _, _, .literal => StepLog.nil step
  | _, _, _, _, _, _, _, .var _ => StepLog.nil step
  | _, _, _, _, _, _, _, .global _ _ d => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .tuple d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .array d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .«repeat» d => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .index d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .slice d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .builtin d _ => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .update d _ => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .record d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .member d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .construct d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .constructAs d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .project d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .letValue d1 _ d2 =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleExpr.stepLog d2)
  | _, _, _, _, _, _, _, .store d => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .load d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .hint d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .neg d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .binary d1 d2 _ =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleExpr.stepLog d2)
  | _, _, _, _, _, _, _, .call d1 d2 =>
    StepLog.append (EvalOracleArgs.stepLog d1) (EvalOracleFn.stepLog d2)
  | _, _, _, _, _, _, _, .matchValue d1 _ d2 =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleExpr.stepLog d2)

theorem EvalOracleArgs.stepLog {wOrig : World F} {step : OracleStepRel F} :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)} {L : OracleLog},
      EvalOracleArgs wOrig step ts loc es h vs h' L → StepLog step L
  | _, _, _, _, _, _, _, .nil => StepLog.nil step
  | _, _, _, _, _, _, _, .cons d1 d2 =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleArgs.stepLog d2)

theorem EvalOracleFn.stepLog {wOrig : World F} {step : OracleStepRel F} :
    ∀ {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
      {L : OracleLog},
      EvalOracleFn wOrig step nm args h r h' L → StepLog step L
  | _, _, _, _, _, _, .oracle hs => fun ev hev => by
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨_, _, _, _, _, hs⟩
  | _, _, _, _, _, _, .intro _ d => EvalOracleExpr.stepLog d

end

/-- The oracle step relation only emits authentic events (`OracleEvent.AuthOk`): every byte
response on channels `0, 2, 4, 6` is BLAKE3-bound to its key. -/
def StepAuthOk (step : OracleStepRel F) : Prop :=
  ∀ nm args h r h' ev, step nm args h r h' ev → ev.AuthOk

omit [Field F] [DecidableEq F] in
theorem StepLog.rawAuthOk {step : OracleStepRel F} {L : OracleLog}
    (hStep : StepAuthOk step) (hL : StepLog step L) : L.RawAuthOk :=
  OracleLog.rawAuthOk_of_forall_authOk fun ev hev => by
    obtain ⟨_, _, _, _, _, hs⟩ := hL ev hev
    exact hStep _ _ _ _ _ _ hs

/-- **Relational `OracleBackwardSim` with `RawAuthOk` derived and authenticated-channel consistency
replaced by a run-relative BLAKE3-collision disjunct**: compared with
`oracleBackwardSim_exists_store`, the hypothesis `hLogOk` is replaced by (i) `StepAuthOk step`
(a per-step property of the oracle handler) and (ii) consistency on the *non-authenticated* byte
channels (`1, 3, 5, 7, …`) and on tags. Authentication (`RawAuthOk`) of the recorded trace `L` is
derived; either `L` condenses to a finite `IxVMOracleStore` matching every event, or `L` itself
witnesses two distinct observed byte payloads with equal `blake3PureWords8` digests. -/
theorem oracleBackwardSim_exists_store_or_collision {wMid wOrig : World F}
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    (hStep : StepAuthOk step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hOff : ∀ L, EvalOracleFn wOrig step nm args h r h' L →
      L.ByteConsistentOn (fun ch => ¬ isAuthChannel ch) ∧ L.TagConsistent)
    (ev : EvalFn wMid nm args h r h') :
    ∃ L : OracleLog,
      EvalOracleFn wOrig step nm args h r h' L ∧
      ((∃ S : IxVMOracleStore, ∀ e ∈ L, e.MatchesStore S) ∨ L.HasBlake3Collision8) := by
  obtain ⟨L, hEval⟩ := oracleBackwardSim_core hSpec ev
  have hAuth := (EvalOracleFn.stepLog hEval).rawAuthOk hStep
  obtain ⟨hN, hT⟩ := hOff L hEval
  exact ⟨L, hEval, OracleLog.exists_authStore_or_collision hAuth hN hT⟩

/-! ### 8.5 Whole-Program `lowerCompressionProgram` Backward Soundness (Both Branches) -/

/-- Structural bridge covering BOTH branches of `lowerCompressionProgram cfg lp`:
- `pureBL? = some d` (zero-copy `ByteList` → `Bytes::Stream` elimination + `lowerCompressionOpsCoreWith`
  + optional `pruneUnreachable`), composing `rewriteByteListProgram_backward_fields` with
  `lowerCompressionOpsCoreWith_backward`;
- `pureBL? = none` (direct `lowerCompressionOps` with arbitrary `cfg.enums ≠ []`), delegating to
  `CompressionLowerBridgeGen.backward`. -/
theorem lowerCompressionProgram_backward_fields
    {cfg : CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wStream wOrig : World F}
    {f : Fn} (hf : f ∈ lp.program.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hNotAdap : ∀ {enums active fns objBL},
      notAdapterCall (demandedAdapterFns enums active fns objBL) (qualified f.name) = true)
    -- Branch 1 (`pureBL? = some d`): zero-copy stream rewrite + compression lowering
    (hZeroCopy : ∀ d,
      canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wFinal (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      StreamWorldBridge lp.program d wStream wOrig)
    -- Branch 2 (`pureBL? = none`): general enum-enabled `CompressionLowerBridgeGen`
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionLowerBridgeGen wFinal cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let active := cfg'.bindings.filter (fun b => compressionOpEnabled cfg' b.op)
  let activePairs := active.map fun b => (b.fnName, b.op)
  have hAdapOk : notAdapterCall (compressionAdapters cfg' lp.program.functions) (qualified f.name) = true := by
    unfold compressionAdapters
    by_cases hEmpty : (activeCompressionBindings cfg').isEmpty = true
    · simp only [hEmpty, ↓reduceIte]; rfl
    · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]; exact hNotAdap
  by_cases hActEmpty : active.isEmpty = true
  · exact ⟨hOpt', hDirect.backward hAdapOk ev⟩
  · cases hInf : inferPureByteListDesc? cfg'.enums lp.program.functions activePairs with
    | none => exact ⟨hOpt', hDirect.backward hAdapOk ev⟩
    | some d =>
      by_cases hCan : canElimByteList d lp.program = true
      · obtain ⟨hStep1, hSB⟩ := hZeroCopy d hCan
        have evS := hStep1 ev
        obtain ⟨hOrig', evO, _, _, _⟩ :=
          rewriteByteListProgram_backward_fields hSB hf hFieldParams hFieldRes hlen (hOrig := hOpt) evS
        exact ⟨hOrig', evO⟩
      · exact ⟨hOpt', hDirect.backward hAdapOk ev⟩

/-- `lowerCompressionProgram_backward_fields` for the exported entry `Prog::main<i>`, with the
adapter-disjointness hypothesis `hNotAdap` discharged (`entryName_ne_demandedAdapter`: every
demanded adapter is named `_ixvm_…`). -/
theorem lowerCompressionProgram_backward_entry
    {cfg : CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wStream wOrig : World F}
    {i : Nat} {f : Fn} (hf : f ∈ lp.program.functions) (hName : f.name = Lower.entryName i)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hZeroCopy : ∀ d,
      canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wFinal (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionLowerBridgeGen wFinal cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' :=
  lowerCompressionProgram_backward_fields hf hFieldParams hFieldRes hlen
    (fun {_ _ _ _} => notAdapterCall_iff.mpr fun _ ha => by
      rw [hName]; exact entryName_ne_demandedAdapter i ha)
    hZeroCopy hDirect ev

end OracleBackwardSimulation

/-! ### 8.6 Kernel-Checked Axiom Fences for Sections 4.1 & 8 -/

section OracleAxiomFences

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.checkCompressionWorld_ixvmIO_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCompressionWorld_ixvmIO_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOpsCoreWith_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOpsCoreWith_backward

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOps_backward_general

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionLowerBridgeGen.backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionLowerBridgeGen.backward_entry

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.packDigest_eq_blake3PureWords8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packDigest_eq_blake3PureWords8

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.packDigest_eq_expected_implies_blake3PureWords8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packDigest_eq_expected_implies_blake3PureWords8

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authChannel_inconsistent_implies_blake3_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.authChannel_inconsistent_implies_blake3_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.exists_authStore

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_readAuthClaim_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_readAuthClaim_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_readAuthChannel_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_readAuthChannel_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_blake3_hashWords_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3_hashWords_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_core

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_exists_store

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_pruned_exists_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_pruned_exists_store

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authConsistent_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.authConsistent_or_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.exists_authStore_or_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_exists_store_or_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionProgram_backward_entry

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionProgram_backward_fields

end OracleAxiomFences

end IxCC.AiurBackend.CompressionIntrinsicsProof

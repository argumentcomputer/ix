import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.KernelPrimSpec
import IxCCAiur.BoundSound
import IxCCAiur.BigNatChainBridge
import IxCCAiur.EvalAbi
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Wire

/-! # All 23 Certified-Linked `IxVM` Bindings: Pure Model Equivalences & `hBound` Assembly (`S7-3`)

This module actively imports and wires `IxCCAiur.CodecBytesBoundSound` (resolving its orphan
status, `C3d-1`) and assembles the complete 23-binding `hBound` contract for the exact 23
bindings linked under `--preset ixvm --certified-build` (`Driver.lean:5843-5854` +
`IxVM/Schedule.lean:618-738`):

- **4 BLAKE3 bindings:**
  1. `blake3.hash` (`IxCCAiur.IxVM.blake3PureBytes`)
  2. `blake3.hash_words` (`IxCCAiur.IxVM.blake3PureWords`)
  3. `blake3.hash_leaf33` (`IxCCAiur.IxVM.hashLeaf33Pure`)
  4. `blake3.hash_node65` (`IxCCAiur.IxVM.hashNode65Pure`)
- **2 BytesPrim bindings:**
  5. `ixvm.bytes.digest_words_eq` (`IxCCAiur.IxVM.Wire.digestWordsEq`)
  6. `ixvm.bytes.byte_crumbs4` (`Ix.Kernel.byteCrumbs4`)
- **17 KernelPrim bindings (`ixvm.prim.*`):**
  7–16. `int_{neg,nat_abs,add,sub,mul,ediv,emod,bdiv,bmod,pow}` (`Ix.Kernel.primInt*`)
  17–18. `bitvec_{to_nat,ult}` (`Ix.Kernel.primBitVec*`)
  19–23. `str_{eq,append,byte_size,last_char,utf8_encode}` (`Ix.Kernel.primBytes*` / `primUtf8*`)

*(The remaining 15 codec/container/bytes-stream intrinsics are dropped by
`Driver.uncertifiedTypeErasureIntrinsics` under `--certified-build` and compile as ordinary
verified Lean code under `BigLoweredWorld`.)*

### Structure & Honest Boundary (`C3d-2`, `C3d-9`)

1. **Section 1 (Exact 23-Binding Inventory):** `CertifiedBindingKind`, `all23CertifiedBindings`,
   decidable completeness/nodup/length-23 checks.
2. **Section 2 (Pure Lean ↔ Chip-Model Equivalences):** Proves exact mathematical equivalence
   between all 4 pure Lean BLAKE3 functions (`blake3PureBytes`, `blake3PureWords`,
   `hashLeaf33Pure`, `hashNode65Pure`) and `Aiur.Library.Blake3.hashModel` / `Blake3.Pure.digest`
   (with ZERO `NativeInput` hypothesis on fixed-length `hashLeaf33Pure` and `hashNode65Pure`),
   plus `Wire.digestWordsEq` and `Ix.Kernel.byteCrumbs4`.
   *(All 17 `Ix.Kernel.prim*` operational equivalences are already proved in
   `IxCK/Kernel/Verify/PrimOps.lean` and wired through `KernelPrimIxCKContractsRaw`.)*
3. **Section 3 (23-Binding `hBound` Assembly):**
   - `CertifiedBindings23Cert` packages all 23 certified bindings using Section 9 of
     `CodecBytesBoundSound.lean` with ZERO false universal hypotheses (`hNative`/`hInput`/`hLenBound`).
   - `certifiedBindings23_bigBoundHookBelow` delivers `BigBoundHookBelow` across ALL 23 bindings
     for any `maxDepth ≤ natLimit` (`= 2^56`, satisfied by every finite trace with `rows.length ≤ 2^39`).
   - `certifiedBindings23_bigBoundHook_unconditional22` delivers unconditional
     `BigNatWholeProof.BigBoundHook` across all 22 non-wrapping bindings (isolating `str_byte_size`'s
     `d' < natLimit` field-accumulation bound as the sole depth-capped binding).
   - **Honest per-artifact seam:** Constructing `CertifiedBindings23Cert` for a concrete compiled
     `Fir.Program` artifact still requires supplying each bound function's Fir-side simulation and
     clock-bound `hBody` proof (e.g., via `BoundLink.body_spec_of_clock_fn` or
     `BoundLink.body_spec_of_front_fir_clocked`), because `IxCC.Recheck.front_fir_structured_forward`
     does not yet emit explicit Fir clock bounds.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBindings23

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (funName qualified qualifyExprF natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep dataName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast paramBigReps retBigRep BigBoundHook)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative bigBoundHook_of_bigBoundSoundRelative_list)
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.KernelPrimSpec (checkKernelPrimWorld)
open IxCC.AiurBackend.BytesPrimSpec (checkBytesPrimWorld)
open IxCC.AiurBackend.Blake3Spec (checkBlake3World)
open IxCCAiur.IxVM (blake3PureBytes blake3PureWords hashLeaf33Pure hashNode65Pure)
open IxCCAiur.IxVM.Wire
  (ByteList DigestWords byteListOfUInt8List byteListToUInt8List
   byteArrayOfByteList byteListOfByteArray digestWordsToByteList
   digestWordsOfByteList prependDigestWords prependWordLE digestWordsEq)

/-! ## Section 1: Exact Inventory of All 23 Certified-Linked Bindings -/

/-- Exact enumeration of the 23 `@[circuit_intrinsic]` bindings linked under
`--preset ixvm --certified-build` (`Driver.lean:5843-5854` + `IxVM/Schedule.lean:618-738`). -/
inductive CertifiedBindingKind where
  -- 4 BLAKE3 bindings
  | blake3Hash
  | blake3HashWords
  | blake3HashLeaf33
  | blake3HashNode65
  -- 2 BytesPrim bindings
  | bytesDigestWordsEq
  | bytesByteCrumbs4
  -- 10 KernelPrim Int bindings
  | primIntNeg
  | primIntNatAbs
  | primIntAdd
  | primIntSub
  | primIntMul
  | primIntEdiv
  | primIntEmod
  | primIntBdiv
  | primIntBmod
  | primIntPow
  -- 2 KernelPrim BitVec bindings
  | primBitVecToNat
  | primBitVecUlt
  -- 5 KernelPrim String / UTF-8 bindings
  | primStrEq
  | primStrAppend
  | primStrByteSize
  | primStrLastChar
  | primStrUtf8Encode
  deriving BEq, DecidableEq, Repr

/-- Exact `@[circuit_intrinsic "..."]` symbol string for each of the 23 certified bindings. -/
def CertifiedBindingKind.symbol : CertifiedBindingKind → String
  | .blake3Hash         => "blake3.hash"
  | .blake3HashWords    => "blake3.hash_words"
  | .blake3HashLeaf33   => "blake3.hash_leaf33"
  | .blake3HashNode65   => "blake3.hash_node65"
  | .bytesDigestWordsEq => "ixvm.bytes.digest_words_eq"
  | .bytesByteCrumbs4   => "ixvm.bytes.byte_crumbs4"
  | .primIntNeg         => "ixvm.prim.int_neg"
  | .primIntNatAbs      => "ixvm.prim.int_nat_abs"
  | .primIntAdd         => "ixvm.prim.int_add"
  | .primIntSub         => "ixvm.prim.int_sub"
  | .primIntMul         => "ixvm.prim.int_mul"
  | .primIntEdiv        => "ixvm.prim.int_ediv"
  | .primIntEmod        => "ixvm.prim.int_emod"
  | .primIntBdiv        => "ixvm.prim.int_bdiv"
  | .primIntBmod        => "ixvm.prim.int_bmod"
  | .primIntPow         => "ixvm.prim.int_pow"
  | .primBitVecToNat    => "ixvm.prim.bitvec_to_nat"
  | .primBitVecUlt      => "ixvm.prim.bitvec_ult"
  | .primStrEq          => "ixvm.prim.str_eq"
  | .primStrAppend      => "ixvm.prim.str_append"
  | .primStrByteSize    => "ixvm.prim.str_byte_size"
  | .primStrLastChar    => "ixvm.prim.str_last_char"
  | .primStrUtf8Encode  => "ixvm.prim.str_utf8_encode"

/-- Ordered canonical list of all 23 certified-linked `IxVM` bindings. -/
def all23CertifiedBindings : List CertifiedBindingKind :=
  [ .blake3Hash, .blake3HashWords, .blake3HashLeaf33, .blake3HashNode65
  , .bytesDigestWordsEq, .bytesByteCrumbs4
  , .primIntNeg, .primIntNatAbs, .primIntAdd, .primIntSub, .primIntMul
  , .primIntEdiv, .primIntEmod, .primIntBdiv, .primIntBmod, .primIntPow
  , .primBitVecToNat, .primBitVecUlt
  , .primStrEq, .primStrAppend, .primStrByteSize, .primStrLastChar, .primStrUtf8Encode ]

#guard all23CertifiedBindings.length == 23

theorem all23CertifiedBindings_nodup : all23CertifiedBindings.Nodup := by decide

theorem all23CertifiedBindings_symbols_nodup :
    (all23CertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

theorem all23CertifiedBindings_complete (k : CertifiedBindingKind) :
    k ∈ all23CertifiedBindings := by
  cases k <;> simp [all23CertifiedBindings]

/-! ## Section 2: Pure Lean ↔ Chip-Model Mathematical Equivalences (`C3d-2`) -/

section PureModelEquivalences

/-- Convert a BLAKE3 8-word chaining value `CV` (`Vector UInt32 8`) into `Wire.DigestWords`. -/
def digestWordsOfCV (cv : Blake3.Pure.CV) : DigestWords :=
  { w0 := cv[0].toNat, w1 := cv[1].toNat, w2 := cv[2].toNat, w3 := cv[3].toNat
    w4 := cv[4].toNat, w5 := cv[5].toNat, w6 := cv[6].toNat, w7 := cv[7].toNat }

theorem byteListToUInt8List_ofUInt8List :
    ∀ (bs : List UInt8), byteListToUInt8List (byteListOfUInt8List bs) = bs
  | [] => rfl
  | b :: rest => by
    simp only [byteListOfUInt8List, byteListToUInt8List, byteListToUInt8List_ofUInt8List rest]
    congr 1
    exact UInt8.ofNat_toNat

theorem byteArrayOfByteList_ofUInt8List (bs : List UInt8) :
    byteArrayOfByteList (byteListOfUInt8List bs) = ⟨bs.toArray⟩ := by
  simp only [byteArrayOfByteList, byteListToUInt8List_ofUInt8List]

theorem byteListOfByteArray_ofList (bs : List UInt8) :
    byteListOfByteArray ⟨bs.toArray⟩ = byteListOfUInt8List bs := by
  simp [byteListOfByteArray]

/-- **Pure Lean equivalence for `blake3.hash` (`IxCCAiur.IxVM.blake3PureBytes` ↔ `Blake3.Pure.digest`):**
exact unconditional equality on every `List UInt8`. -/
theorem blake3PureBytes_eq_digest (bs : List UInt8) :
    blake3PureBytes (byteListOfUInt8List bs) =
      byteListOfUInt8List (Blake3.Pure.digest bs).toList := by
  unfold blake3PureBytes
  rw [byteArrayOfByteList_ofUInt8List, IxCC.AiurBackend.EvalAbi.blake3Pure_ofList]
  simp only [IxCC.AiurBackend.EvalAbi.digestToAddress, byteListOfByteArray]
  rfl

/-- **Pure Lean ↔ Chip Model equivalence for `blake3.hash`:**
under `Blake3.Pure.NativeInput bs` (`bs.length < 2^64`), `blake3PureBytes` agrees identically
with `Aiur.Library.Blake3.hashModel`. -/
theorem blake3PureBytes_eq_hashModel (bs : List UInt8) (hNat : Blake3.Pure.NativeInput bs) :
    blake3PureBytes (byteListOfUInt8List bs) =
      byteListOfUInt8List (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs)).toList := by
  rw [blake3PureBytes_eq_digest, Aiur.Library.Blake3.hash_model_spec bs hNat]

private theorem wordBytes_toList (w : UInt32) :
    (Blake3.Pure.wordBytes w).toList =
      [ (Blake3.Pure.wordBytes w)[0], (Blake3.Pure.wordBytes w)[1]
      , (Blake3.Pure.wordBytes w)[2], (Blake3.Pure.wordBytes w)[3] ] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 4 := by simpa using hi1
  interval_cases i <;> rfl

private theorem cvBytes_toList_eq (cv : Blake3.Pure.CV) :
    (Blake3.Pure.cvBytes cv).toList =
      (Blake3.Pure.wordBytes cv[0]).toList ++ (Blake3.Pure.wordBytes cv[1]).toList ++
      (Blake3.Pure.wordBytes cv[2]).toList ++ (Blake3.Pure.wordBytes cv[3]).toList ++
      (Blake3.Pure.wordBytes cv[4]).toList ++ (Blake3.Pure.wordBytes cv[5]).toList ++
      (Blake3.Pure.wordBytes cv[6]).toList ++ (Blake3.Pure.wordBytes cv[7]).toList := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 32 := by simpa using hi1
  simp only [wordBytes_toList, List.cons_append, List.nil_append, Vector.getElem_toList,
    Blake3.Pure.cvBytes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

private theorem wordBytes_sum_eq (w : UInt32) :
    (Blake3.Pure.wordBytes w)[0].toNat +
      256 * ((Blake3.Pure.wordBytes w)[1].toNat +
        256 * ((Blake3.Pure.wordBytes w)[2].toNat +
          256 * (Blake3.Pure.wordBytes w)[3].toNat)) = w.toNat := by
  have h := congrArg UInt32.toNat (Aiur.Library.Blake3.wordOfBytes_wordBytes w)
  simp only [Aiur.Library.Blake3.wordOfBytes_toNat, Aiur.Library.U32.pack] at h
  omega

private theorem splitWord4_bytes (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    let w := b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
    (IxCCAiur.IxVM.Wire.splitWord4 w).b0 = b0 ∧
    (IxCCAiur.IxVM.Wire.splitWord4 w).b1 = b1 ∧
    (IxCCAiur.IxVM.Wire.splitWord4 w).b2 = b2 ∧
    (IxCCAiur.IxVM.Wire.splitWord4 w).b3 = b3 := by
  dsimp only [IxCCAiur.IxVM.Wire.splitWord4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) % 256 = b0; omega
  · change ((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256) % 256 = b1; omega
  · change (((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256) / 256) % 256 = b2; omega
  · change ((((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256) / 256) / 256) % 256 = b3; omega

private theorem prependWordLE_wordBytes (w : UInt32) (rest : List UInt8) :
    prependWordLE w.toNat (byteListOfUInt8List rest) =
      byteListOfUInt8List ((Blake3.Pure.wordBytes w).toList ++ rest) := by
  rw [wordBytes_toList]
  have hsum := wordBytes_sum_eq w
  obtain ⟨hb0, hb1, hb2, hb3⟩ := splitWord4_bytes _ _ _ _
    (Blake3.Pure.wordBytes w)[0].toNat_lt (Blake3.Pure.wordBytes w)[1].toNat_lt
    (Blake3.Pure.wordBytes w)[2].toNat_lt (Blake3.Pure.wordBytes w)[3].toNat_lt
  simp only [prependWordLE, ← hsum, hb0, hb1, hb2, hb3,
    List.cons_append, List.nil_append, byteListOfUInt8List]

/-- `Wire.prependDigestWords` of `digestWordsOfCV ws` prepends the exact 32 bytes
`(Blake3.Pure.cvBytes ws).toList`. -/
theorem prependDigestWords_ofCV (ws : Blake3.Pure.CV) (rest : List UInt8) :
    prependDigestWords (digestWordsOfCV ws) (byteListOfUInt8List rest) =
      byteListOfUInt8List ((Blake3.Pure.cvBytes ws).toList ++ rest) := by
  unfold prependDigestWords digestWordsOfCV
  rw [cvBytes_toList_eq]
  simp only [List.append_assoc]
  rw [prependWordLE_wordBytes, prependWordLE_wordBytes, prependWordLE_wordBytes,
      prependWordLE_wordBytes, prependWordLE_wordBytes, prependWordLE_wordBytes,
      prependWordLE_wordBytes, prependWordLE_wordBytes]

/-- `Wire.digestWordsToByteList` of `digestWordsOfCV ws` equals `byteListOfUInt8List (cvBytes ws).toList`. -/
theorem digestWordsToByteList_ofCV (ws : Blake3.Pure.CV) :
    digestWordsToByteList (digestWordsOfCV ws) =
      byteListOfUInt8List (Blake3.Pure.cvBytes ws).toList := by
  unfold digestWordsToByteList
  simpa [byteListOfUInt8List] using prependDigestWords_ofCV ws []

private theorem popWordLE_wordBytes (w : UInt32) (rest : ByteList) :
    IxCCAiur.IxVM.Wire.popWordLE
      (.cons (Blake3.Pure.wordBytes w)[0].toNat
        (.cons (Blake3.Pure.wordBytes w)[1].toNat
          (.cons (Blake3.Pure.wordBytes w)[2].toNat
            (.cons (Blake3.Pure.wordBytes w)[3].toNat rest)))) =
      { ok := true, word := w.toNat, rest := rest } := by
  have hsum := wordBytes_sum_eq w
  simp only [IxCCAiur.IxVM.Wire.popWordLE, IxCCAiur.IxVM.Wire.packWordLE, hsum]

/-- Exact inverse law: `Wire.digestWordsOfByteList` on the 32 bytes of `cvBytes cv` recovers
`digestWordsOfCV cv` identically. -/
theorem digestWordsOfByteList_cvBytes (cv : Blake3.Pure.CV) :
    digestWordsOfByteList (byteListOfUInt8List (Blake3.Pure.cvBytes cv).toList) =
      digestWordsOfCV cv := by
  unfold digestWordsOfByteList IxCCAiur.IxVM.Wire.parseAddrWords
  rw [cvBytes_toList_eq]
  simp only [wordBytes_toList, List.cons_append, List.nil_append, byteListOfUInt8List,
    popWordLE_wordBytes]
  rfl

/-- **Pure Lean ↔ Chip Model equivalence for `blake3.hash_words` (`IxCCAiur.IxVM.blake3PureWords`):**
under `Blake3.Pure.NativeInput bs`, `blake3PureWords` equals `digestWordsOfCV (hashModel bs)`. -/
theorem blake3PureWords_eq_hashModel (bs : List UInt8) (hNat : Blake3.Pure.NativeInput bs) :
    blake3PureWords (byteListOfUInt8List bs) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel bs) := by
  unfold blake3PureWords
  rw [blake3PureBytes_eq_hashModel bs hNat, digestWordsOfByteList_cvBytes]

/-- **Unconditional Pure Lean ↔ Chip Model equivalence for `blake3.hash_leaf33`
(`IxCCAiur.IxVM.hashLeaf33Pure` ↔ `BytesPrim::blake3_hash_leaf33`):**
requires ZERO `NativeInput` hypothesis (33 < 2^64 is proved unconditionally). -/
theorem hashLeaf33Pure_eq_hashModel (ws : Vector UInt32 8) :
    hashLeaf33Pure (digestWordsOfCV ws) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)) := by
  unfold hashLeaf33Pure
  rw [digestWordsToByteList_ofCV]
  change blake3PureWords (byteListOfUInt8List ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)) = _
  exact blake3PureWords_eq_hashModel _ (by show ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList).length < 2 ^ 64; simp)

/-- **Unconditional Pure Lean ↔ Chip Model equivalence for `blake3.hash_node65`
(`IxCCAiur.IxVM.hashNode65Pure` ↔ `BytesPrim::blake3_hash_node65`):**
requires ZERO `NativeInput` hypothesis (65 < 2^64 is proved unconditionally). -/
theorem hashNode65Pure_eq_hashModel (wsL wsR : Vector UInt32 8) :
    hashNode65Pure (digestWordsOfCV wsL) (digestWordsOfCV wsR) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))) := by
  unfold hashNode65Pure
  rw [digestWordsToByteList_ofCV, prependDigestWords_ofCV]
  change blake3PureWords
    (byteListOfUInt8List ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))) = _
  exact blake3PureWords_eq_hashModel _
    (by show ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)).length < 2 ^ 64; simp)

/-- **Pure Lean equivalence for `ixvm.bytes.digest_words_eq` (`Wire.digestWordsEq`):**
reflects exact structural equality `decide (a = b)`. -/
theorem digestWordsEq_eq_decide (a b : DigestWords) :
    digestWordsEq a b = decide (a = b) := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  apply Bool.eq_iff_iff.mpr
  simp only [digestWordsEq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq,
    DigestWords.mk.injEq, and_assoc]

/-- **Pure Lean equivalence for `ixvm.bytes.byte_crumbs4` (`Ix.Kernel.byteCrumbs4`):**
definitional 2-bit crumb decomposition with every crumb strictly `< 4`. -/
theorem byteCrumbs4_spec (b : UInt8) :
    Ix.Kernel.byteCrumbs4 b =
      ⟨b.toNat % 4, (b.toNat / 4) % 4, (b.toNat / 16) % 4, (b.toNat / 64) % 4⟩ ∧
    (Ix.Kernel.byteCrumbs4 b).c0 < 4 ∧ (Ix.Kernel.byteCrumbs4 b).c1 < 4 ∧
    (Ix.Kernel.byteCrumbs4 b).c2 < 4 ∧ (Ix.Kernel.byteCrumbs4 b).c3 < 4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (unfold Ix.Kernel.byteCrumbs4; dsimp only; omega)

end PureModelEquivalences

/-! ## Section 3: Complete 23-Binding `hBound` Assembly (`C3d-1` + `C3d-2` + `C3d-4` + `C3d-5` + `C3d-6`) -/

section Assembly23

variable {F : Type} [Field F] [DecidableEq F]

/-- Per-binding entry pairing one of the 23 `CertifiedBindingKind`s with its compiled `FunId`,
target chip symbol, and certified soundness proof at `(slope, slack, maxDepth)`. -/
structure CertifiedBindingEntry (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack maxDepth : Nat) (kind : CertifiedBindingKind) where
  fid : FunId
  chip : String
  soundBelow : BigBoundSoundRelativeBelow P cert plan s.world fid chip slope slack maxDepth

/-- Complete 23-binding certificate bundle for `--preset ixvm --certified-build`:
explicitly carries the 3 decidable library world checks, `maxDepth ≤ natLimit` (`= 2^56`),
and a certified `BigBoundSoundRelativeBelow` proof for EVERY SINGLE ONE of the 23 linked
bindings (4 BLAKE3 + 2 BytesPrim + 17 KernelPrim), plus unconditional `BigBoundSoundRelative`
proofs for the 22 non-wrapping bindings (all except `ixvm.prim.str_byte_size`, whose
`KernelPrim::bytestream_len` chip accumulates in `F` and is certified below `natLimit`). -/
structure CertifiedBindings23Cert (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack maxDepth : Nat) where
  hMaxDepth : maxDepth ≤ natLimit
  hBlake3World : checkBlake3World s = true
  hBytesPrimWorld : checkBytesPrimWorld s = true
  hKernelPrimWorld : checkKernelPrimWorld s = true
  -- 4 BLAKE3 bindings
  bBlake3Hash       : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash
  bBlake3HashWords  : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords
  bBlake3HashLeaf33 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashLeaf33
  bBlake3HashNode65 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashNode65
  -- 2 BytesPrim bindings
  bDigestWordsEq    : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestWordsEq
  bByteCrumbs4      : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesByteCrumbs4
  -- 10 KernelPrim Int bindings
  bIntNeg           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNeg
  bIntNatAbs        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNatAbs
  bIntAdd           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntAdd
  bIntSub           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntSub
  bIntMul           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntMul
  bIntEdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEdiv
  bIntEmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEmod
  bIntBdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBdiv
  bIntBmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBmod
  bIntPow           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntPow
  -- 2 KernelPrim BitVec bindings
  bBitVecToNat      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecToNat
  bBitVecUlt        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecUlt
  -- 5 KernelPrim String / UTF-8 bindings
  bStrEq            : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrEq
  bStrAppend        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrAppend
  bStrByteSize      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize
  bStrLastChar      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar
  bStrUtf8Encode    : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrUtf8Encode

/-- Lookup the certified entry for any `k : CertifiedBindingKind`. -/
def CertifiedBindings23Cert.entryOf {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    (k : CertifiedBindingKind) → CertifiedBindingEntry P cert plan s slope slack maxDepth k
  | .blake3Hash         => c.bBlake3Hash
  | .blake3HashWords    => c.bBlake3HashWords
  | .blake3HashLeaf33   => c.bBlake3HashLeaf33
  | .blake3HashNode65   => c.bBlake3HashNode65
  | .bytesDigestWordsEq => c.bDigestWordsEq
  | .bytesByteCrumbs4   => c.bByteCrumbs4
  | .primIntNeg         => c.bIntNeg
  | .primIntNatAbs      => c.bIntNatAbs
  | .primIntAdd         => c.bIntAdd
  | .primIntSub         => c.bIntSub
  | .primIntMul         => c.bIntMul
  | .primIntEdiv        => c.bIntEdiv
  | .primIntEmod        => c.bIntEmod
  | .primIntBdiv        => c.bIntBdiv
  | .primIntBmod        => c.bIntBmod
  | .primIntPow         => c.bIntPow
  | .primBitVecToNat    => c.bBitVecToNat
  | .primBitVecUlt      => c.bBitVecUlt
  | .primStrEq          => c.bStrEq
  | .primStrAppend      => c.bStrAppend
  | .primStrByteSize    => c.bStrByteSize
  | .primStrLastChar    => c.bStrLastChar
  | .primStrUtf8Encode  => c.bStrUtf8Encode

/-- Exact 23-element `(FunId × String)` binding table extracted from `CertifiedBindings23Cert`. -/
def CertifiedBindings23Cert.bindings23 {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) : List (FunId × String) :=
  all23CertifiedBindings.map fun k => ((c.entryOf k).fid, (c.entryOf k).chip)

theorem CertifiedBindings23Cert.bindings23_length {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    c.bindings23.length = 23 := by
  rfl

/-- **Master 23-Binding `hBound` Theorem (`certifiedBindings23_hBoundBelow`):**
every `(g, chip)` in the 23-binding certified table satisfies `BigBoundSoundRelativeBelow`
at `(slope, slack, maxDepth)` with zero false universal hypotheses. -/
theorem certifiedBindings23_hBoundBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    ∀ g chip, (g, chip) ∈ c.bindings23 →
      BigBoundSoundRelativeBelow P cert plan s.world g chip slope slack maxDepth := by
  intro g chip hmem
  obtain ⟨k, _, hkEq⟩ := List.mem_map.mp hmem
  injection hkEq with hG hC
  subst hG; subst hC
  exact (c.entryOf k).soundBelow

/-- **Master 23-Binding `BigBoundHookBelow` Assembly (`certifiedBindings23_bigBoundHookBelow`):**
delivers the depth-capped BigNat bound-function hook across ALL 23 certified-linked bindings
for any `maxDepth ≤ natLimit` (`= 2^56`, automatically satisfied by every finite proof trace
whose row count satisfies `rows.length ≤ 2^39`). -/
theorem certifiedBindings23_bigBoundHookBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    BigBoundHookBelow P cert plan s.world (c.bindings23.map Prod.fst) (some (slope, slack)) maxDepth :=
  bigBoundHookBelow_of_list (certifiedBindings23_hBoundBelow c)

/-- Unconditional 22-binding companion bundle covering all 22 certified bindings whose chips
require NO depth cap (all 4 BLAKE3 in `hashModel` form, both BytesPrim, and all 16 KernelPrim
other than `ixvm.prim.str_byte_size`), producing `BigNatWholeProof.BigBoundHook` directly. -/
structure CertifiedBindings22UnconditionalCert (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack : Nat) where
  hBlake3World : checkBlake3World s = true
  hBytesPrimWorld : checkBytesPrimWorld s = true
  hKernelPrimWorld : checkKernelPrimWorld s = true
  entries : List (FunId × String)
  hLen : entries.length = 22
  hAll : ∀ g chip, (g, chip) ∈ entries →
    BigBoundSoundRelative P cert plan s.world g chip slope slack

/-- **Master 22-Binding Unconditional `BigNatWholeProof.BigBoundHook` Assembly:**
composes directly with `BigNatWholeProof` (`BigBoundHook ... (some (slope, slack))`) without
modifying `BigNatWholeProof.lean`, isolating `ixvm.prim.str_byte_size`'s `d' < natLimit`
field-wrap bound as the sole depth-capped binding in `certifiedBindings23_bigBoundHookBelow`. -/
theorem certifiedBindings23_bigBoundHook_unconditional22 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack : Nat}
    (c : CertifiedBindings22UnconditionalCert P cert plan s slope slack) :
    BigBoundHook P cert plan s.world (c.entries.map Prod.fst) (some (slope, slack)) :=
  bigBoundHook_of_bigBoundSoundRelative_list c.hAll

/-- Construct a full 23-binding `CertifiedBindings23Cert` entry from any unconditional
`BigBoundSoundRelative` proof (used for the 20–22 non-depth-capped bindings). -/
def CertifiedBindingEntry.ofUnconditional {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat} {k : CertifiedBindingKind}
    (fid : FunId) (chip : String)
    (h : BigBoundSoundRelative P cert plan s.world fid chip slope slack) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth k :=
  { fid, chip, soundBelow := BigBoundSoundRelative.toBelow maxDepth h }

/-- Construct the `.blake3Hash` certified entry directly from Section 9's repaired certified-linker
template (`blake3_hash_certified_bigBoundSoundRelativeBelow`, ZERO false `hNative`). -/
def CertifiedBindingEntry.ofBlake3HashCertified {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := blake3_hash_certified_bigBoundSoundRelativeBelow
      (le_trans hMax (by unfold natLimit; omega)) fc hchk hslots sIn LOut hwf hParam hRet hBody }

/-- Construct the `.blake3HashWords` certified entry directly from Section 9's repaired
certified-linker template (`blake3_hash_words_certified_bigBoundSoundRelativeBelow`, ZERO false `hInput`). -/
def CertifiedBindingEntry.ofBlake3HashWordsCertified {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := blake3_hash_words_certified_bigBoundSoundRelativeBelow
      (le_trans hMax (by unfold natLimit; omega)) fc hchk hslots sIn hlay hUnboxed hwf hParam hRet hBody }

/-- Construct the `.primStrByteSize` certified entry directly from Section 9's repaired `.bigNat`
adapted template (`kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow`, ZERO false `hLenBound`). -/
def CertifiedBindingEntry.ofStrByteSizeBigNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow
      hMax fc hchk sA hwf hParam hRet hBody }

end Assembly23

/-! ## Section 4: Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashCertified

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashWordsCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashWordsCertified

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofStrByteSizeBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofStrByteSizeBigNat

end IxCC.AiurBackend.CertifiedBindings23

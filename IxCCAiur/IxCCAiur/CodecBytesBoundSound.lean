import IxCCAiur.BoundSound
import IxCCAiur.BigNatWholeProof
import IxCCAiur.BigNatChainBridge
import IxCCAiur.BytesPrimSpec
import IxCCAiur.CodecPrimSpec
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimSpec

/-! # Specification-Level `BoundSound` & `BigBoundSoundRelative` Certifiers for `BytesPrim`, `Blake3`, `CodecPrim`, `ContainerPrim`, and `KernelPrim`

Instantiates `IxCC.AiurBackend.BoundLink.{ChipSpec, BoundSound}`, `BigBoundCallRel`, and the
headline's `IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative` across all precompile
families used by the compiled `IxVM` schedule, bridging their verified standalone operational
`EvalFn` / `EvalFnN` contracts (`BytesPrimContracts.ofCheck`, `Blake3Contracts.ofCheck64`,
`CodecPrimContracts.ofCheck`, `ContainerPrimContracts.ofCheck`, `KernelPrimIxCKContractsN.ofCheck`)
to `TVR`/`BTVR` and depth-indexed relational `Fir` specifications:

1. **Shared Layouts & `TVR` Bridges (Section 1)**:
   - `BoolOutLayout` (both `.nat b` and 2-ctor `.enum ind`),
   - `DigestWordsInLayout` / `DigestWordsLayout` (boxed & unboxed 8-word digest unpack/pack),
   - `QuadFieldLayout` (boxed & unboxed 4-word crumb struct),
   - `DataByteListLayout` + `eval_codecDataByteListToStream_of_TVR` (enforcing `< 256`
     directly via `UInt8::from_field`) + `DataByteListRel_to_TVR`,
   - Unified `StreamInBridge` / `StreamOutBridge` (auto-discharged for BOTH zero-copy
     `Bytes::Stream` and pre-elim monomorphic `DataByteList`, with depth-preserving `eval_wrapN`),
   - `OptionOutLayout` (boxed & unboxed `Option` over `Aiur.Library.RepOption`),
   - `AddrKeyInBridge` (both 8-word `DigestWords` via `ContainerPrim::addr_of_words8`
     and direct `Bytes::AddressRef`, with depth-preserving `eval_wrapN`) and `RadixMapBridge`.
2. **`BytesPrim` `ChipSpec` & `BoundSound` (Section 2, 7 bindings)**:
   - `ixvm.bytes.digest_words_eq`, `ixvm.bytes.byte_crumbs4`,
   - `ixvm.bytes.digest_to_stream`, `ixvm.bytes.prepend_digest`,
   - `blake3.hash_leaf33`, `blake3.hash_node65`, `blake3.hash_proj`.
3. **`CodecPrim` `ChipSpec` & `BoundSound` (Section 3, 10 `CodecPrimOp`s)**:
   - `ixvm.codec.read_tag0`, `read_tag2`, `read_tag4`, `read_u64_le`
     (supporting BOTH `splitTagToU32 = true` via `IxCodec::split_56_8_to_32_32`
     and `splitTagToU32 = false`),
   - `ixvm.codec.read_addr32`, `read_bytes_slice`, `skip_bytes_n`,
   - `ixvm.codec.write_u32_le`, `write_tag0`, `write_tag4`.
4. **`ContainerPrim` `ChipSpec` & `BoundSound` (Section 4, 5 `addrMap` bindings)**:
   - `ixvm.map.addr_empty`, `ixvm.map.addr_insert`,
   - `ixvm.map.addr_find` (`OptionOutLayout`),
   - `ixvm.map.addr_find_or_default` (both 3-arg and 2-arg zero-default forms).
5. **Pure Agreement Helpers, `BigBoundCallRel` (Sections 5–7), and Headline `BigBoundSoundRelative` (Section 8)**:
   - Direct conversion `BigBoundCallRel.toBigBoundSoundRelative` (`C3b-1`),
   - Genuine `EvalFnN` depth-indexed input-size / traversal-step bounds (`C3b-2`) proved directly
     from `CodecPrimWorld` (`Nat.min n bs.length ≤ 8 * (d + 1)`), `Blake3LibraryWorld`
     (`bytes.length ≤ 64 * (d + 1)`), `ContainerPrimWorld` (`radixSearchSteps t q ≤ d`), and
     `KernelPrimIxCKContractsN` (`bytesCommonPrefixLen`, `sa.length`, `cs.length`/`bs.length`),
   - Pure `Blake3::hash` stream binding (`blake3_hash_stream_bigBoundSoundRelative`, `C3b-3`),
   - Complete `BigNatChainBridge.BigBoundSoundRelative` certifier templates for all 41 bindings
     (24 bytes/BLAKE3/codec/container + 17 `ixvm.prim.*`). Note: each template proves chip-side
     operational soundness and depth bounds while taking the per-function Fir-side agreement `hBody`
     and call-site redirect `hRed` as explicit hypotheses (to be discharged per compiled Fir artifact).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecBytesBoundSound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower
  (natLimit qualified qualifyName qualifyPat qualifyExpr qualifyExprF
   hasDoubleColon hasDoubleColon_false_of_no_colon natDigits
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF ctorNameOf)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible WorldHasFn
   evalFn_plain_inv evalExpr_var_inv evalExpr_literal_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv)
open IxCC.AiurBackend.Backward
  (EvalFnN evalFnN_plain_inv evalExprN_var_inv evalExprN_load_inv evalExprN_store_inv)
open IxCC.AiurBackend.KernelPrimSpec (evalExprN_call1_inv evalExprN_match_inv)
open IxCC.AiurBackend.Blake3Spec
  (bv byteStreamEnum evalExpr_load_inv evalExpr_store_inv evalExpr_match_inv
   evalExpr_match_lit_wild_inv evalExpr_call5_inv selectArm_cons_inv)
open IxCC.AiurBackend.TypedRep
  (Rep repOf scanFeatures dataName dataQName enumQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRs TVRDataFields TVRDataNode
   TVR_nat_inv TVR_w8_inv TVR_data_noPtr_inv TVR_data_ptr_inv)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound BoundSound.ofChipAndBody
   DigestWordsLayout firDigestWords TVR_firDigestWords_unboxed TVR_firDigestWords_boxed)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.BytesPrimSpec
  (BytesPrimContracts checkBytesPrimWorld digestWordsVal
   words8ToDigest64 words32ToBlock128 digest64LoWords digest64HiWords)
open IxCC.AiurBackend.CodecPrimSpec
  (CodecPrimBaseContracts CodecPrimContracts checkCodecPrimWorld
   checkCodecPrimBaseTables checkCodecPrimBaseFns codecPrimBaseContracts_of_check
   split56 u64Limit decodeTagN0 decodeTagN2 decodeTagN4 decodeU64LE decodeAddr32
   takeBytesSlice skipBytesN encodeU32LE encodeTagN0 encodeTagN4)
open IxCC.AiurBackend.CodecPrimLink
  (MonoByteListDesc codecDataByteListToStreamName codecStreamToDataByteListName
   codecDataByteListToStreamBody codecStreamToDataByteListBody
   eval_codecStreamToDataByteList_sound)
open IxCC.AiurBackend.ContainerPrimSpec
  (ContainerPrimContracts checkContainerPrimWorld
   AddrRefRel addressOfWords8 RadixMap RepRadixMap
   radixNodeEnum addrBucketEnum genericFnSym)

/-! ## Section 1: Pure Arithmetic Helpers, Inversion Lemmas & Shared `TVR` Bridges -/

section PureHelpers

/-- Exact decomposition identity connecting `CodecPrimSpec.split56` to `(v % 2^32, v / 2^32)`. -/
theorem split56_to_u32_pair {v : Nat} (hv : v < u64Limit) :
    (split56 v).1 < natLimit ∧
    (split56 v).2 < 256 ∧
    (split56 v).1 + natLimit * (split56 v).2 = v ∧
    ((split56 v).1 + natLimit * (split56 v).2) % 4294967296 = v % 4294967296 ∧
    ((split56 v).1 + natLimit * (split56 v).2) / 4294967296 = v / 4294967296 := by
  unfold split56 natLimit u64Limit at *
  have h1 : v % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt v (by decide)
  have h2 : v / 2 ^ 56 < 256 := by omega
  have h3 : v % 2 ^ 56 + 2 ^ 56 * (v / 2 ^ 56) = v := by omega
  exact ⟨h1, h2, h3, by rw [h3], by rw [h3]⟩

private theorem wordBytes_eq_div (w : UInt32) :
    (Blake3.Pure.wordBytes w)[0] = UInt8.ofNat (w.toNat % 256) ∧
    (Blake3.Pure.wordBytes w)[1] = UInt8.ofNat ((w.toNat / 256) % 256) ∧
    (Blake3.Pure.wordBytes w)[2] = UInt8.ofNat ((w.toNat / 65536) % 256) ∧
    (Blake3.Pure.wordBytes w)[3] = UInt8.ofNat ((w.toNat / 16777216) % 256) := by
  have h := congrArg UInt32.toNat (Blake3Spec.wv_bytes w)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at h
  have h0 := (Blake3.Pure.wordBytes w)[0].toNat_lt
  have h1 := (Blake3.Pure.wordBytes w)[1].toNat_lt
  have h2 := (Blake3.Pure.wordBytes w)[2].toNat_lt
  have h3 := (Blake3.Pure.wordBytes w)[3].toNat_lt
  refine ⟨UInt8.ext ?_, UInt8.ext ?_, UInt8.ext ?_, UInt8.ext ?_⟩ <;>
    (simp only [UInt8.toNat_ofNat']; unfold U32.pack at h; omega)

/-- Converting 8 `UInt32` words via `ContainerPrimSpec.addressOfWords8` matches `Blake3.Pure.cvBytes`. -/
theorem addressOfWords8_eq_cvBytes (ws : Vector UInt32 8) :
    addressOfWords8
      ws[0].toNat ws[1].toNat ws[2].toNat ws[3].toNat
      ws[4].toNat ws[5].toNat ws[6].toNat ws[7].toNat =
    Blake3.Pure.cvBytes ws := by
  apply Vector.ext
  intro i hi
  have hcv : (Blake3.Pure.cvBytes ws)[i]'hi = (Blake3.Pure.wordBytes ws[i / 4])[i % 4] := by
    simpa [Fin.getElem_fin] using Aiur.Library.Blake3.digest_bytes_spec ws ⟨i, hi⟩
  rw [hcv]
  have hw0 := wordBytes_eq_div ws[0]
  have hw1 := wordBytes_eq_div ws[1]
  have hw2 := wordBytes_eq_div ws[2]
  have hw3 := wordBytes_eq_div ws[3]
  have hw4 := wordBytes_eq_div ws[4]
  have hw5 := wordBytes_eq_div ws[5]
  have hw6 := wordBytes_eq_div ws[6]
  have hw7 := wordBytes_eq_div ws[7]
  interval_cases i <;>
    simp [addressOfWords8, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]

private theorem map_getD_range {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getD_eq_getElem?_getD, h2]

private theorem digitChar_ne_colon {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ ':' := by
  have h : ∀ x : Fin 10, Nat.digitChar x.1 ≠ ':' := by decide
  exact h ⟨a, ha⟩

private theorem natDigits_no_colon : ∀ n c, c ∈ natDigits n → c ≠ ':' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_colon ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_colon (Nat.mod_lt n (by omega))

private theorem hasDoubleColon_dataName (d : Nat) :
    hasDoubleColon (dataName d).toList = false := by
  apply hasDoubleColon_false_of_no_colon
  intro c hc
  simp only [dataName, String.toList_ofList, List.mem_cons] at hc
  rcases hc with rfl | hd
  · decide
  · exact natDigits_no_colon d c hd

private theorem hasDoubleColon_codecDataToStream (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    hasDoubleColon (codecDataByteListToStreamName d).toList = false := by
  have aux1 : ∀ (xs ys : List Char),
      hasDoubleColon xs = false → hasDoubleColon ys = false →
      xs.getLast? ≠ some ':' → hasDoubleColon (xs ++ ys) = false := by
    intro xs; induction xs with
    | nil => intro ys _ hy _; exact hy
    | cons c1 rest ih =>
      intro ys hx hy hlast
      cases rest with
      | nil =>
        cases ys with
        | nil => simpa using hx
        | cons _ _ =>
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
          simp only [List.cons_append, List.nil_append, hasDoubleColon, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Or.inl hlast, hy⟩
      | cons _ _ =>
        simp only [hasDoubleColon, Bool.or_eq_false_iff] at hx
        simp only [List.cons_append, hasDoubleColon, Bool.or_eq_false_iff]
        exact ⟨hx.1, ih ys hx.2 hy (by rw [List.getLast?_cons_cons] at hlast; exact hlast)⟩
  have aux2 : ∀ (xs ys : List Char),
      hasDoubleColon xs = false → hasDoubleColon ys = false →
      ys.head? ≠ some ':' → hasDoubleColon (xs ++ ys) = false := by
    intro xs; induction xs with
    | nil => intro ys _ hy _; exact hy
    | cons c1 rest ih =>
      intro ys hx hy hhead
      cases rest with
      | nil =>
        cases ys with
        | nil => simpa using hx
        | cons _ _ =>
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
          simp only [List.cons_append, List.nil_append, hasDoubleColon, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Or.inr hhead, hy⟩
      | cons _ _ =>
        simp only [hasDoubleColon, Bool.or_eq_false_iff] at hx
        simp only [List.cons_append, hasDoubleColon, Bool.or_eq_false_iff]
        exact ⟨hx.1, ih ys hx.2 hy hhead⟩
  unfold codecDataByteListToStreamName
  rw [String.toList_append, String.toList_append]
  have h1 := aux1 "_codec_".toList d.enumName.toList (by decide) hno (by decide)
  exact aux2 ("_codec_".toList ++ d.enumName.toList) "_to_stream".toList h1 (by decide) (by decide)

private theorem bpName_ne (pfx : String) {i j : Nat} (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
    s!"_bp_{pfx}_{i}" ≠ s!"_bp_{pfx}_{j}" := by
  intro heq
  have hL := congrArg String.toList heq
  simp [String.toList_append, List.append_assoc] at hL
  interval_cases i <;> interval_cases j <;> (try exact absurd rfl hij) <;>
    exact absurd hL (by decide)

private theorem bpNames_nodup (pfx : String) :
    ((List.range 8).map fun i => s!"_bp_{pfx}_{i}").Nodup := by
  have hne : ∀ i < 8, ∀ j < 8, i ≠ j → s!"_bp_{pfx}_{i}" ≠ s!"_bp_{pfx}_{j}" :=
    fun _ hi _ hj hij => bpName_ne pfx hi hj hij
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hne 0 (by omega) 1 (by omega) (by omega), hne 0 (by omega) 2 (by omega) (by omega),
          hne 0 (by omega) 3 (by omega) (by omega), hne 0 (by omega) 4 (by omega) (by omega),
          hne 0 (by omega) 5 (by omega) (by omega), hne 0 (by omega) 6 (by omega) (by omega),
          hne 0 (by omega) 7 (by omega) (by omega)⟩,
         ⟨hne 1 (by omega) 2 (by omega) (by omega), hne 1 (by omega) 3 (by omega) (by omega),
          hne 1 (by omega) 4 (by omega) (by omega), hne 1 (by omega) 5 (by omega) (by omega),
          hne 1 (by omega) 6 (by omega) (by omega), hne 1 (by omega) 7 (by omega) (by omega)⟩,
         ⟨hne 2 (by omega) 3 (by omega) (by omega), hne 2 (by omega) 4 (by omega) (by omega),
          hne 2 (by omega) 5 (by omega) (by omega), hne 2 (by omega) 6 (by omega) (by omega),
          hne 2 (by omega) 7 (by omega) (by omega)⟩,
         ⟨hne 3 (by omega) 4 (by omega) (by omega), hne 3 (by omega) 5 (by omega) (by omega),
          hne 3 (by omega) 6 (by omega) (by omega), hne 3 (by omega) 7 (by omega) (by omega)⟩,
         ⟨hne 4 (by omega) 5 (by omega) (by omega), hne 4 (by omega) 6 (by omega) (by omega),
          hne 4 (by omega) 7 (by omega) (by omega)⟩,
         ⟨hne 5 (by omega) 6 (by omega) (by omega), hne 5 (by omega) 7 (by omega) (by omega)⟩,
         hne 6 (by omega) 7 (by omega) (by omega)⟩

private theorem find?_zip_append_getElem {α : Type} :
    ∀ {ks : List String} {vs : List α} {rest : List (String × α)}
      (_hnd : ks.Nodup) (hlen : ks.length = vs.length) (i : Nat) (hi : i < ks.length),
      ((ks.zip vs) ++ rest).find? (·.1 == ks[i]) = some (ks[i], vs[i]'(hlen ▸ hi))
  | [], _, _, _, _, _, hi => by cases hi
  | _ :: _, [], _, _, hlen, _, _ => by cases hlen
  | _ :: _, _ :: _, _, _, _, 0, _ => by simp
  | k :: ks, _ :: vs, rest, hnd, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hi' : i < ks.length := Nat.lt_of_succ_lt_succ hi
    have hne : (k == ks[i]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; exact hnd.1 (h ▸ List.getElem_mem hi')
    simp only [List.zip_cons_cons, List.cons_append, List.find?_cons, List.getElem_cons_succ, hne]
    exact find?_zip_append_getElem hnd.2 (Nat.succ.inj hlen) i hi'

end PureHelpers

section Helpers

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- `TVR` is heap-monotone (`HeapMono₂`), allowing direct instantiation of `ContainerPrimContracts`. -/
theorem TVR_heapMono₂ (P : Program) (cert : ShapeCert) (r : Rep) :
    HeapMono₂ (fun (h : Heap F) v w => TVR P cert (scanFeatures P) h r v w) :=
  fun _ _ _ _ ext htvr => htvr.extend ext

/-! ### Extra `EvalExpr` Inversion Helpers -/

private theorem evalExpr_var_eq {world : World F} {types : Types} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hl : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world types locals (.var nm) h r h') :
    v = r ∧ h = h' := by
  obtain ⟨hf, rfl⟩ := evalExpr_var_inv ev
  rw [hl, Option.some.injEq, Prod.mk.injEq] at hf
  exact ⟨hf.2, rfl⟩

private theorem evalExpr_call3_inv {world : World F} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 hm ∧
      EvalFn world name [v0, v1, v2] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0 with | cons a1 t1 =>
  cases t1 with | cons a2 t2 =>
  cases t2
  exact ⟨_, _, _, _, _, _, a0, a1, a2, hcal⟩

private theorem evalExpr_call8_inv {world : World F} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.call name (some []) [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 h7 ∧
      EvalExpr world [] locals e7 h7 v7 hm ∧
      EvalFn world name [v0, v1, v2, v3, v4, v5, v6, v7] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0 with | cons a1 t1 =>
  cases t1 with | cons a2 t2 =>
  cases t2 with | cons a3 t3 =>
  cases t3 with | cons a4 t4 =>
  cases t4 with | cons a5 t5 =>
  cases t5 with | cons a6 t6 =>
  cases t6 with | cons a7 t7 =>
  cases t7
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a0, a1, a2, a3, a4, a5, a6, a7, hcal⟩

private theorem evalExpr_generic_call_inv {world : World F} {locals : Environment F Nat}
    {name : String} {valTy : Generic.Ty} {args : List (Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some [valTy]) args) h r h') :
    ∃ vs hm,
      EvalArgs world [] locals args h vs hm ∧
      EvalFn world (genericFnSym name valTy) vs hm r h' := by
  cases ev with
  | call hargs hcal =>
    have hinst : instanceName [] name (some [valTy]) = genericFnSym name valTy := by
      simp [instanceName, genericFnSym]
    rw [hinst] at hcal
    exact ⟨_, _, hargs, hcal⟩

private theorem evalExpr_generic_call0_inv {world : World F} {locals : Environment F Nat}
    {name : String} {valTy : Generic.Ty} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some [valTy]) []) h r h') :
    EvalFn world (genericFnSym name valTy) [] h r h' := by
  obtain ⟨_, _, hargs, hcal⟩ := evalExpr_generic_call_inv ev
  cases hargs
  exact hcal

private theorem evalExpr_generic_call2_inv {world : World F} {locals : Environment F Nat}
    {name : String} {valTy : Generic.Ty} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some [valTy]) [e0, e1]) h r h') :
    ∃ v0 v1 h1 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 hm ∧
      EvalFn world (genericFnSym name valTy) [v0, v1] hm r h' := by
  obtain ⟨_, _, hargs, hcal⟩ := evalExpr_generic_call_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0 with | cons a1 t1 =>
  cases t1
  exact ⟨_, _, _, _, a0, a1, hcal⟩

private theorem evalExpr_generic_call3_inv {world : World F} {locals : Environment F Nat}
    {name : String} {valTy : Generic.Ty} {e0 e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some [valTy]) [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 hm ∧
      EvalFn world (genericFnSym name valTy) [v0, v1, v2] hm r h' := by
  obtain ⟨_, _, hargs, hcal⟩ := evalExpr_generic_call_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0 with | cons a1 t1 =>
  cases t1 with | cons a2 t2 =>
  cases t2
  exact ⟨_, _, _, _, _, _, a0, a1, a2, hcal⟩

private theorem evalExpr_let_tuple3_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.letValue (.tuple [.bind x0, .bind x1, .bind x2]) e b) h r h') :
    ∃ v0 v1 v2 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2]) hm ∧
      EvalExpr world types ((x0, v0) :: (x1, v1) :: (x2, v2) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_let_tuple4_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.tuple [.bind x0, .bind x1, .bind x2, .bind x3]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExpr world types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_let_tuple5_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.tuple [.bind x0, .bind x1, .bind x2, .bind x3, .bind x4]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3, v4]) hm ∧
      EvalExpr world types
        ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: (x4, v4) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_construct_some_nil_inv {world : World F} {locals : Environment F Nat}
    {en ctor : String} {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct en (some []) ctor args) h r h') :
    ∃ vs, EvalArgs world [] locals args h vs h' ∧ r = .construct en ctor vs := by
  cases ev with
  | construct hargs =>
    refine ⟨_, hargs, ?_⟩
    simp [instanceName, Instance.symbol]

private theorem evalArgs_index_list {world : World F} {locals : Environment F Nat}
    {nm : String} {xs : List (SourceValue F)}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple xs)) :
    ∀ {is : List Nat} {vs : List (SourceValue F)} {h h' : Heap F},
      (∀ i ∈ is, i < xs.length) →
      EvalArgs world [] locals (is.map fun i => Aiur.Generic.Expr.index (.var nm) i) h vs h' →
      h' = h ∧ vs = is.map fun i => xs.getD i (.tuple [])
  | [], _, _, _, _, .nil => ⟨rfl, rfl⟩
  | i :: rest, _, _, _, hlt, .cons hd tl => by
    obtain ⟨_, evV, hproj⟩ := evalExpr_index_inv hd
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evV
    have hi : i < xs.length := hlt i List.mem_cons_self
    simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list hlook (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) tl
    simp [List.getD_eq_getElem?_getD, hi]

omit [Field F] [DecidableEq F] in
private theorem isPlainList_vars :
    ∀ (vs : List String),
      isPlainList (vs.map fun nm => (Aiur.Generic.Expr.var nm : Aiur.Generic.Expr F)) = true
  | [] => rfl
  | _ :: tl => by simp [isPlainList, isPlainExpr, isPlainList_vars tl]

omit [Field F] [DecidableEq F] in
private theorem isPlainList_index_range (nm : String) :
    ∀ (is : List Nat),
      isPlainList (is.map fun i => (Aiur.Generic.Expr.index (.var nm) i : Aiur.Generic.Expr F)) = true
  | [] => rfl
  | _ :: tl => by simp [isPlainList, isPlainExpr, isPlainList_index_range nm tl]

private theorem evalArgs_vars_eq {world : World F} {locals : Environment F Nat} :
    ∀ {nms : List String} {expected vs : List (SourceValue F)} {h h' : Heap F}
      (hlen : nms.length = expected.length),
      (∀ i (hi : i < nms.length),
        locals.find? (·.1 == nms[i]) = some (nms[i], expected[i]'(hlen ▸ hi))) →
      EvalArgs world [] locals (nms.map Aiur.Generic.Expr.var) h vs h' →
      h' = h ∧ vs = expected
  | [], [], _, _, _, _, _, .nil => ⟨rfl, rfl⟩
  | nm :: nms, w :: ws, _, _, _, hlen, hlook, .cons hd tl => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hlook 0 (by simp)) hd
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq (by simpa using hlen)
      (fun i hi => hlook (i + 1) (by simpa using hi)) tl
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by cases hlen

/-! ### 1.1 `BoolOutLayout`: Unified `.nat b` / 2-ctor `.enum ind` Boolean Output -/

/-- Monomorphic Boolean output layout (unboxed `.nat b` with `2 ≤ b` or 2-ctor 0-field `.enum ind`). -/
inductive BoolOutLayout (P : Program) (cert : ShapeCert) : Rep → Type where
  | field {b : Nat} (hb : 2 ≤ b) : BoolOutLayout P cert (.nat b)
  | ofEnum {ind : IxCC.Src.CId} {ks : List CtorKey}
      (cFalse cTrue : CtorInfo) (idxFalse idxTrue : Nat)
      (eFalse eTrue : IxCC.Lam.CtorInfo)
      (henum : cert.enum? ind = some ks)
      (hFalseMem : cFalse.key ∈ ks) (hTrueMem : cTrue.key ∈ ks)
      (atFalse : P.ctors[idxFalse]? = some eFalse) (atTrue : P.ctors[idxTrue]? = some eTrue)
      (keyFalse : eFalse.key = cFalse.key) (keyTrue : eTrue.key = cTrue.key)
      (arityFalse : eFalse.arity = 0) (arityTrue : eTrue.arity = 0) :
      BoolOutLayout P cert (.enum ind)

/-- Fir representation of a Boolean under `BoolOutLayout`. -/
def BoolOutLayout.firBool {P : Program} {cert : ShapeCert} {r : Rep}
    (L : BoolOutLayout P cert r) (b : Bool) : IxCC.Fir.Val :=
  match L with
  | .field _ => .lit (.nat (if b then 1 else 0))
  | .ofEnum cFalse cTrue _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    if b then .ctor cTrue [] else .ctor cFalse []

/-- Plain Formal Aiur expression wrapping a `0`/`1` `Field` expression `e` according to `L`. -/
def BoolOutLayout.wrapExpr {P : Program} {cert : ShapeCert} {r : Rep}
    (L : BoolOutLayout P cert r) (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  match L with
  | .field _ => e
  | .ofEnum (ind := ind) cFalse cTrue idxFalse idxTrue _ _ _ _ _ _ _ _ _ _ _ =>
    .matchValue e
      [ (.literal (0 : F), .construct (enumQName ind) (some []) (ctorNameOf idxFalse cFalse.key) [])
      , (.wildcard, .construct (enumQName ind) (some []) (ctorNameOf idxTrue cTrue.key) []) ]

omit [DecidableEq F] in
theorem BoolOutLayout.isPlain_wrapExpr {P : Program} {cert : ShapeCert} {r : Rep}
    (L : BoolOutLayout P cert r) {e : Aiur.Generic.Expr F} (he : isPlainExpr e = true) :
    isPlainExpr (L.wrapExpr e) = true := by
  cases L with
  | field _ => exact he
  | ofEnum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp [BoolOutLayout.wrapExpr, isPlainExpr, isPlainArms, isPlainList, he]

theorem BoolOutLayout.dataFieldNeedsPtr_false {P : Program} {cert : ShapeCert} {r : Rep}
    (L : BoolOutLayout P cert r) (owner : Nat) :
    dataFieldNeedsPtr P cert (scanFeatures P) owner r = false := by
  cases L <;> rfl

/-- Inversion of `BoolOutLayout.wrapExpr`: separates inner `e` evaluation from `TVR` production. -/
theorem BoolOutLayout.eval_wrapExpr_inv {P : Program} {cert : ShapeCert} {r : Rep}
    {world : World F} {locals : Environment F Nat}
    (L : BoolOutLayout P cert r) {e : Aiur.Generic.Expr F}
    {h h' : Heap F} {res : SourceValue F}
    (ev : EvalExpr world [] locals (L.wrapExpr e) h res h') :
    ∃ v1 h1, EvalExpr world [] locals e h v1 h1 ∧
      ∀ b : Bool, v1 = .field (if b then (1 : F) else 0) →
        h' = h1 ∧ TVR P cert (scanFeatures P) h' r (L.firBool b) res := by
  cases L with
  | field hb =>
    refine ⟨res, h', ev, fun b hEq => ⟨rfl, ?_⟩⟩
    subst hEq
    cases b with
    | false =>
      simpa [BoolOutLayout.firBool] using
        TVR.nat (F := F) (P := P) (cert := cert) (feat := scanFeatures P) (h := h') (n := 0)
          (by unfold natLimit; omega)
    | true =>
      simpa [BoolOutLayout.firBool] using
        TVR.nat (F := F) (P := P) (cert := cert) (feat := scanFeatures P) (h := h') (n := 1)
          (by unfold natLimit; omega)
  | ofEnum cFalse cTrue idxFalse idxTrue eFalse eTrue henum hFM hTM atF atT kF kT aF aT =>
    obtain ⟨vScr, h1, evScr, hbr⟩ := evalExpr_match_lit_wild_inv ev
    refine ⟨vScr, h1, evScr, fun b hEq => ?_⟩
    subst hEq
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      rcases hbr with ⟨_, evArm⟩ | ⟨hne, _⟩
      · obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm
        cases hargs
        exact ⟨rfl, TVR.enumVal henum hFM atF kF aF⟩
      · exact absurd rfl hne
    | true =>
      simp only [↓reduceIte] at hbr
      rcases hbr with ⟨h10, _⟩ | ⟨_, evArm⟩
      · exact absurd (Value.field.inj h10) one_ne_zero
      · obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm
        cases hargs
        exact ⟨rfl, TVR.enumVal henum hTM atT kT aT⟩

/-! ### 1.2 `DigestWords` Input & Output Bridges (Boxed and Unboxed) -/

/-- `Fir.Val` for an 8-word digest built from raw `Nat` words. -/
def firDigestWordsNat (c : CtorInfo) (ns : List Nat) : IxCC.Fir.Val :=
  .ctor c (ns.map fun n => .lit (.nat n))

/-- Single-constructor `DigestWords` layout suitable for both unpacking inputs and packing outputs. -/
structure DigestWordsInLayout (P : Program) (cert : ShapeCert)
    (dIn : Nat) (cIn : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo) (b : Nat)
    extends DigestWordsLayout P cert dIn cIn idx entry b where
  hSingle : ∀ k' fl', (k', fl') ∈ D.ctors → k' = cIn.key ∧ fl' = fl

omit [DecidableEq F] in
private theorem TVRDataFields_natWords_inv {P : Program} {cert : ShapeCert} {h : Heap F}
    {d b : Nat} :
    ∀ {fl : List Shape} {fs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .nat b) →
      TVRDataFields P cert (scanFeatures P) h d fl fs ws →
      ∃ ns : List Nat,
        ns.length = fl.length ∧
        (∀ x ∈ ns, x < min b natLimit) ∧
        fs = ns.map (fun (n : Nat) => .lit (.nat n)) ∧
        ws = ns.map (fun (n : Nat) => (Value.field (n : F) : SourceValue F))
  | [], _, _, _, hfs => by
    cases hfs
    exact ⟨[], rfl, (fun _ h => by cases h), rfl, rfl⟩
  | sh :: fl, _, _, hreps, hfs => by
    have hsh := hreps sh List.mem_cons_self
    cases hfs with
    | consInline _ hhd htl =>
      rw [hsh] at hhd
      obtain ⟨n, hsmall, _, rfl, rfl⟩ := TVR_nat_inv hhd
      obtain ⟨ns, hlen, hlt, rfl, rfl⟩ :=
        TVRDataFields_natWords_inv (fun s hs => hreps s (List.mem_cons_of_mem _ hs)) htl
      refine ⟨n :: ns, by simp [hlen], ?_, rfl, rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hsmall
      · exact hlt x hmem
    | consPtr hp _ _ _ =>
      rw [hsh] at hp
      cases hp

omit [DecidableEq F] in
private theorem TVRDataFields_natWords_mk {P : Program} {cert : ShapeCert} {h : Heap F}
    {d b : Nat} (hb : U32.base ≤ b) :
    ∀ {fl : List Shape} {ns : List Nat},
      fl.length = ns.length →
      (∀ x ∈ ns, x < U32.base) →
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .nat b) →
      TVRDataFields P cert (scanFeatures P) h d fl
        (ns.map fun (n : Nat) => .lit (.nat n))
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))
  | [], [], _, _, _ => .nil
  | sh :: fl, n :: ns, hlen, hlt, hreps => by
    have hsh := hreps sh List.mem_cons_self
    have hn : n < U32.base := hlt n List.mem_cons_self
    have hmin : n < min b natLimit := by
      have h32 : U32.base < natLimit := by decide
      omega
    have htl := TVRDataFields_natWords_mk (h := h) (d := d) hb (Nat.succ.inj hlen)
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      (fun s hs => hreps s (List.mem_cons_of_mem _ hs))
    exact .consInline (by rw [hsh]; rfl) (by rw [hsh]; exact .nat hmin) htl
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen

omit [DecidableEq F] in
theorem TVR_firDigestWordsNat_unboxed {P : Program} {cert : ShapeCert}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false)
    (h : Heap F) {ns : List Nat} (hlen : ns.length = 8) (hlt : ∀ x ∈ ns, x < U32.base) :
    TVR P cert (scanFeatures P) h (.data dOut) (firDigestWordsNat cOut ns)
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) :=
  .dataVal hnoPtr hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
    (by simp [hlen, hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
    (TVRDataFields_natWords_mk hlay.hb (by rw [hlay.flLen, hlen]) hlt hlay.hFieldReps)

omit [DecidableEq F] in
theorem TVR_digestWords_node_inv {P : Program} {cert : ShapeCert} {h : Heap F}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    {v : IxCC.Fir.Val} {node : SourceValue F}
    (hnd : TVRDataNode P cert (scanFeatures P) h dIn v node) :
    ∃ (c' : CtorInfo) (idx' : Nat) (ns : List Nat),
      c'.key = cIn.key ∧ ns.length = 8 ∧
      (∀ x ∈ ns, x < min b natLimit) ∧
      v = firDigestWordsNat c' ns ∧
      node = .construct (dataQName dIn) (ctorNameOf idx' cIn.key)
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
  obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ := hnd
  rw [hlay.hdata, Option.some.injEq] at hd'
  subst hd'
  obtain ⟨hk, hfl⟩ := hlay.hSingle c'.key fl' hc'
  subst hfl
  obtain ⟨ns, hlen, hlt, rfl, rfl⟩ := TVRDataFields_natWords_inv hlay.hFieldReps hfs
  exact ⟨c', idx', ns, hk, by rw [hlen, hlay.flLen], hlt, rfl, by rw [hk]⟩

omit [DecidableEq F] in
/-- Identify 8 `Nat` words `< natLimit` with a `Vector UInt32 8` from `digestWordsVal`. -/
theorem natList_eq_u32Vec_of_digestWordsVal (fc : FieldCompatible F)
    {ns : List Nat} (hlen : ns.length = 8) (hlt : ∀ x ∈ ns, x < natLimit)
    {ws : Vector UInt32 8}
    (heq : (Value.tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) : SourceValue F) = digestWordsVal ws) :
    ns = ws.toList.map UInt32.toNat := by
  unfold digestWordsVal at heq
  have hlist := Value.tuple.inj heq
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  have hgi : (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))[i]? =
      (ws.toList.map fun w => (Value.field (w.toNat : F) : SourceValue F))[i]? := by rw [hlist]
  have hiWs : i < ws.toList.length := by simpa using hi2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hiWs,
    Option.map_some, Option.some.injEq, Value.field.injEq] at hgi
  have h1 : ns[i] < natLimit := hlt ns[i] (List.getElem_mem hi1)
  have h2 : ws.toList[i].toNat < natLimit := by
    have := ws.toList[i].toNat_lt
    unfold natLimit; omega
  simpa using fc.natCast_inj56 h1 h2 hgi

/-- Canonical unpack-digest expression matching `BytesPrimLink.unpackDigestWordsExpr`. -/
def unpackDigestWordsBody (dIn : Nat) (ctorNm : String) (boxed : Bool)
    (pfx : String) (e : Aiur.Generic.Expr F) (k : Aiur.Generic.Expr F → Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  let scr := if boxed then .load e else e
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  .matchValue scr
    [ (.construct (.named (dataQName dIn) []) ctorNm (vs.map .bind),
       k (.array (vs.map .var))) ]

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_unpackDigestWordsBody (dIn : Nat) (ctorNm : String) (boxed : Bool)
    (pfx : String) {e : Aiur.Generic.Expr F} (he : isPlainExpr e = true)
    {k : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    (hk : ∀ a, isPlainExpr a = true → isPlainExpr (k a) = true) :
    isPlainExpr (unpackDigestWordsBody (F := F) dIn ctorNm boxed pfx e k) = true := by
  unfold unpackDigestWordsBody
  have ha : isPlainExpr (Aiur.Generic.Expr.array
      (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var) : Aiur.Generic.Expr F) = true := by
    simp only [isPlainExpr]
    exact isPlainList_vars _
  cases boxed with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, isPlainExpr, isPlainArms, he, hk _ ha, Bool.and_self]
  | true => simp only [↓reduceIte, isPlainExpr, isPlainArms, he, hk _ ha, Bool.and_self]

/-- Operational inversion for `unpackDigestWordsBody` on a `TVR`-related `DigestWordsInLayout` input. -/
theorem eval_unpackDigestWordsBody_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    {pfx argNm : String} {k : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == argNm) = some (argNm, w))
    (htvr : TVR P cert (scanFeatures P) h (.data dIn) v w)
    (ev : EvalExpr world [] locals
      (unpackDigestWordsBody (F := F) dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) pfx (.var argNm) k) h r h') :
    ∃ (c' : CtorInfo) (ns : List Nat),
      c'.key = cIn.key ∧ ns.length = 8 ∧
      (∀ x ∈ ns, x < min b natLimit) ∧
      v = firDigestWordsNat c' ns ∧
      let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
      EvalExpr world []
        ((vs.zip (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)
        (k (.array (vs.map .var))) h r h' := by
  unfold unpackDigestWordsBody at ev
  obtain ⟨vScr, hm, bs, body, evScr, hsel, evArm⟩ := evalExpr_match_inv ev
  have hNode : hm = h ∧ TVRDataNode P cert (scanFeatures P) h dIn v vScr := by
    cases hptr : dataIsPtr P cert (scanFeatures P) dIn with
    | false =>
      simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evScr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evScr
      exact ⟨rfl, TVR_data_noPtr_inv hptr htvr⟩
    | true =>
      simp only [hptr, ↓reduceIte] at evScr
      obtain ⟨vp, evP, hload⟩ := evalExpr_load_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evP
      obtain ⟨addr, node, rfl, hat, hnd⟩ := TVR_data_ptr_inv hptr htvr
      have hndTy : node.type = .enum (dataQName dIn) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hnd; simp
      simp [loadValue, hat, hndTy] at hload
      subst hload
      exact ⟨rfl, hnd⟩
  obtain ⟨rfl, hnd⟩ := hNode
  obtain ⟨c', idx', ns, hk, hlen, hlt, hv, hvScr⟩ := TVR_digestWords_node_inv hlay hnd
  subst hvScr
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨_, hsel2⟩
  · have hCtorNm : constructorName [] (.named (dataQName dIn) []) = dataQName dIn := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    have hlen8 : ([n0, n1, n2, n3, n4, n5, n6, n7].map fun (n : Nat) => (Value.field (n : F) : SourceValue F)).length = 8 := rfl
    simp only [World.matchPattern, matchPatternWith, hCtorNm, bne_self_eq_false, Bool.false_or,
      List.length_map, List.length_range, hlen8, Bool.or_false] at hmatch
    split at hmatch
    · simp at hmatch
    · have hrange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
      rw [hrange8] at hmatch
      dsimp only [List.map, List.attach, List.attachWith, List.pmap, matchListWith] at hmatch
      simp only [matchPatternWith, bind, Except.bind, pure, Except.pure,
        List.cons_append, List.nil_append, Except.ok.injEq, Option.some.injEq] at hmatch
      subst hmatch
      refine ⟨c', [n0, n1, n2, n3, n4, n5, n6, n7], hk, rfl, hlt, hv, ?_⟩
      rw [hrange8] at evArm ⊢
      simpa using evArm
  · exfalso
    exact Blake3Spec.selectArm_nil_inv hsel2

/-- Canonical pack-digest expression matching `BytesPrimLink.packDigestWordsExpr`. -/
def packDigestWordsBody (dOut : Nat) (ctorNm : String) (boxed : Bool) (e : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "_bp_dw_out") e <|
  let node : Aiur.Generic.Expr F :=
    .construct (dataQName dOut) (some []) ctorNm
      ((List.range 8).map fun i => .index (.var "_bp_dw_out") i)
  if boxed then .store node else node

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_packDigestWordsBody (dOut : Nat) (ctorNm : String) (boxed : Bool)
    {e : Aiur.Generic.Expr F} (he : isPlainExpr e = true) :
    isPlainExpr (packDigestWordsBody (F := F) dOut ctorNm boxed e) = true := by
  unfold packDigestWordsBody
  cases boxed <;> simp [isPlainExpr, isPlainList_index_range, he]

/-- Inversion of `packDigestWordsBody`: separates inner `e` evaluation from `TVR` production. -/
theorem eval_packDigestWordsBody_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (packDigestWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) e) h r h') :
    ∃ vOut h1,
      EvalExpr world [] locals e h vOut h1 ∧
      ∀ cv : Blake3.Pure.CV,
        vOut = .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field) →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOut) (firDigestWords cOut cv) r := by
  unfold packDigestWordsBody at ev
  obtain ⟨vOut, h1, evE, evNode⟩ := evalExpr_let_bind_inv ev
  refine ⟨vOut, h1, evE, fun cv hvOut => ?_⟩
  subst hvOut
  set xs : List (SourceValue F) := (Aiur.Library.Blake3.packDigest F cv).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  have hNode : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr world [] (("_bp_dw_out", .tuple xs) :: locals)
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          ((List.range 8).map fun i => .index (.var "_bp_dw_out") i)) hA rN hB →
      hA = hB ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) xs := by
    intro hA hB rN evC
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := "_bp_dw_out") (xs := xs) (by simp)
      (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
    refine ⟨rfl, ?_⟩
    congr 1
    rw [← hxsLen]
    exact map_getD_range (.tuple []) xs
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
    obtain ⟨rfl, rfl⟩ := hNode evNode
    exact ⟨Heap.Extends.refl _, TVR_firDigestWords_unboxed hlay hptr _ cv⟩
  | true =>
    simp only [hptr, ↓reduceIte] at evNode
    obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evNode
    obtain ⟨rfl, rfl⟩ := hNode evC
    have hat : (h1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs])[h1.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by simp
    exact ⟨Heap.Extends.snoc h1 _,
      by simpa [Value.type] using TVR_firDigestWords_boxed hlay hptr _ cv hat⟩

/-! ### 1.2b `Addr64Layout`: 2-Field `Addr64` Struct (`lo, hi : DigestWords`, Boxed or Unboxed) -/

/-- Shape layout for a 1-constructor 2-field `Addr64` struct (`lo, hi : DigestWords`), boxed or
unboxed, where both fields are inline (`dataFieldNeedsPtr = false`, always true for 1-ctor
non-recursive structs). -/
structure Addr64Layout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (dLo idxLo bLo dHi idxHi bHi : Nat)
    (cLo cHi : CtorInfo) (eLo eHi : IxCC.Lam.CtorInfo) where
  D : DataDecl CtorKey
  shLo : Shape
  shHi : Shape
  hdata : cert.data? dOut = some D
  hctor : (cOut.key, [shLo, shHi]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 2
  hRepLo : repOf P cert (scanFeatures P) shLo = .data dLo
  hRepHi : repOf P cert (scanFeatures P) shHi = .data dHi
  hNoPtrLo : dataFieldNeedsPtr P cert (scanFeatures P) dOut (.data dLo) = false
  hNoPtrHi : dataFieldNeedsPtr P cert (scanFeatures P) dOut (.data dHi) = false
  loLay : DigestWordsLayout P cert dLo cLo idxLo eLo bLo
  hiLay : DigestWordsLayout P cert dHi cHi idxHi eHi bHi

/-- Fir representation of a `Cryptix.CertiBlake2b.Digest64` under `Addr64Layout`. -/
def firAddr64 (cOut cLo cHi : CtorInfo) (d : Cryptix.CertiBlake2b.Digest64) : IxCC.Fir.Val :=
  .ctor cOut [firDigestWords cLo (digest64LoWords d), firDigestWords cHi (digest64HiWords d)]

/-- Pack a `[Field; 8]` array already bound to `varNm` into a `DigestWords` value
(matching `BytesPrimLink.packDigestWordsVarExpr`, zero shadowing `let`). -/
def packDigestWordsVarBody (dOut : Nat) (ctorNm : String) (boxed : Bool) (varNm : String) :
    Aiur.Generic.Expr F :=
  let node : Aiur.Generic.Expr F :=
    .construct (dataQName dOut) (some []) ctorNm
      ((List.range 8).map fun i => .index (.var varNm) i)
  if boxed then .store node else node

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_packDigestWordsVarBody (dOut : Nat) (ctorNm : String) (boxed : Bool)
    (varNm : String) :
    isPlainExpr (packDigestWordsVarBody (F := F) dOut ctorNm boxed varNm) = true := by
  unfold packDigestWordsVarBody
  cases boxed <;> simp [isPlainExpr, isPlainList_index_range]

private theorem eval_packDigestWordsVarBody_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    {varNm : String} {cv : Blake3.Pure.CV} {h h' : Heap F} {r : SourceValue F}
    (hFind : locals.find? (·.1 == varNm) =
      some (varNm, .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field)))
    (ev : EvalExpr world [] locals
      (packDigestWordsVarBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) varNm) h r h') :
    Heap.Extends h h' ∧
    TVR P cert (scanFeatures P) h' (.data dOut) (firDigestWords cOut cv) r := by
  unfold packDigestWordsVarBody at ev
  set xs : List (SourceValue F) := (Aiur.Library.Blake3.packDigest F cv).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  have hNode : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr world [] locals
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          ((List.range 8).map fun i => .index (.var varNm) i)) hA rN hB →
      hA = hB ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) xs := by
    intro hA hB rN evC
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := varNm) (xs := xs) hFind
      (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
    refine ⟨rfl, ?_⟩
    congr 1
    rw [← hxsLen]
    exact map_getD_range (.tuple []) xs
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨rfl, rfl⟩ := hNode ev
    exact ⟨Heap.Extends.refl _, TVR_firDigestWords_unboxed hlay hptr _ cv⟩
  | true =>
    simp only [hptr, ↓reduceIte] at ev
    obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv ev
    obtain ⟨rfl, rfl⟩ := hNode evC
    have hat : (h ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs])[h.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by simp
    exact ⟨Heap.Extends.snoc h _,
      by simpa [Value.type] using TVR_firDigestWords_boxed hlay hptr _ cv hat⟩

/-- Canonical pack-`Addr64` expression matching `BytesPrimLink.packAddr64Expr`. -/
def packAddr64Body (dOut : Nat) (ctorNm : String) (boxed : Bool)
    (dLo : Nat) (ctorLo : String) (boxedLo : Bool)
    (dHi : Nat) (ctorHi : String) (boxedHi : Bool)
    (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "_bp_a64_lo", .bind "_bp_a64_hi"]) e <|
  let node : Aiur.Generic.Expr F :=
    .construct (dataQName dOut) (some []) ctorNm
      [ packDigestWordsVarBody dLo ctorLo boxedLo "_bp_a64_lo"
      , packDigestWordsVarBody dHi ctorHi boxedHi "_bp_a64_hi" ]
  if boxed then .store node else node

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_packAddr64Body (dOut : Nat) (ctorNm : String) (boxed : Bool)
    (dLo : Nat) (ctorLo : String) (boxedLo : Bool)
    (dHi : Nat) (ctorHi : String) (boxedHi : Bool)
    {e : Aiur.Generic.Expr F} (he : isPlainExpr e = true) :
    isPlainExpr (packAddr64Body (F := F) dOut ctorNm boxed dLo ctorLo boxedLo dHi ctorHi boxedHi e) = true := by
  unfold packAddr64Body
  have hlo : isPlainExpr (packDigestWordsVarBody (F := F) dLo ctorLo boxedLo "_bp_a64_lo") = true :=
    isPlainExpr_packDigestWordsVarBody _ _ _ _
  have hhi : isPlainExpr (packDigestWordsVarBody (F := F) dHi ctorHi boxedHi "_bp_a64_hi") = true :=
    isPlainExpr_packDigestWordsVarBody _ _ _ _
  cases boxed <;> simp [isPlainExpr, isPlainList, he, hlo, hhi]

omit [DecidableEq F] in
private theorem digestWordsVal_eq_packDigest (ws : Vector UInt32 8) :
    (digestWordsVal ws : SourceValue F) =
      .tuple ((Aiur.Library.Blake3.packDigest F ws).toList.map .field) := by
  simp [digestWordsVal, Aiur.Library.Blake3.packDigest, Vector.toList_map]

/-- Inversion of `packAddr64Body`: separates inner `e` evaluation from `TVR` production. -/
theorem eval_packAddr64Body_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat}
    {dOut idx dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {entry eLo eHi : IxCC.Lam.CtorInfo}
    (hlay : Addr64Layout P cert dOut cOut idx entry dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (packAddr64Body (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi) e) h r h') :
    ∃ vLo vHi h1,
      EvalExpr world [] locals e h (.tuple [vLo, vHi]) h1 ∧
      ∀ d : Cryptix.CertiBlake2b.Digest64,
        vLo = digestWordsVal (digest64LoWords d) →
        vHi = digestWordsVal (digest64HiWords d) →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOut) (firAddr64 cOut cLo cHi d) r := by
  unfold packAddr64Body at ev
  obtain ⟨vLo, vHi, h1, evE, evNode⟩ := evalExpr_let_tuple2_inv ev
  refine ⟨vLo, vHi, h1, evE, fun d hvLo hvHi => ?_⟩
  subst hvLo; subst hvHi
  have hC : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr world []
        (("_bp_a64_lo", digestWordsVal (digest64LoWords d)) ::
         ("_bp_a64_hi", digestWordsVal (digest64HiWords d)) :: locals)
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [ packDigestWordsVarBody dLo (ctorNameOf idxLo cLo.key)
              (dataIsPtr P cert (scanFeatures P) dLo) "_bp_a64_lo"
          , packDigestWordsVarBody dHi (ctorNameOf idxHi cHi.key)
              (dataIsPtr P cert (scanFeatures P) dHi) "_bp_a64_hi" ]) hA rN hB →
      ∃ wLo wHi,
        Heap.Extends hA hB ∧
        rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) [wLo, wHi] ∧
        TVRDataFields P cert (scanFeatures P) hB dOut [hlay.shLo, hlay.shHi]
          [firDigestWords cLo (digest64LoWords d), firDigestWords cHi (digest64HiWords d)]
          [wLo, wHi] := by
    intro hA hB rN evC
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons evLo t1 =>
    cases t1 with | cons evHi t2 =>
    cases t2
    rename_i wLo hMid wHi
    obtain ⟨hExt1, htvrLo⟩ := eval_packDigestWordsVarBody_inv hlay.loLay (cv := digest64LoWords d)
      (by simp [digestWordsVal_eq_packDigest]) evLo
    obtain ⟨hExt2, htvrHi⟩ := eval_packDigestWordsVarBody_inv hlay.hiLay (cv := digest64HiWords d)
      (by simp [digestWordsVal_eq_packDigest]) evHi
    have htvrLo' := TypedBackward.TVR.extend hExt2 htvrLo
    exact ⟨wLo, wHi, Heap.Extends.trans hExt1 hExt2, rfl,
      .consInline (by rw [hlay.hRepLo]; exact hlay.hNoPtrLo) (by rw [hlay.hRepLo]; exact htvrLo') <|
      .consInline (by rw [hlay.hRepHi]; exact hlay.hNoPtrHi) (by rw [hlay.hRepHi]; exact htvrHi) .nil⟩
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
    obtain ⟨wLo, wHi, hExt, rfl, hfs⟩ := hC evNode
    exact ⟨hExt,
      .dataVal hptr hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
        (by simp [hlay.arityEq]) (by simp [hlay.arityEq]) hfs⟩
  | true =>
    simp only [hptr, ↓reduceIte] at evNode
    obtain ⟨_, hPre, evC, rfl, rfl⟩ := evalExpr_store_inv evNode
    obtain ⟨wLo, wHi, hExt, rfl, hfs⟩ := hC evC
    have hSnoc : Heap.Extends hPre (hPre ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) [wLo, wHi]]) :=
      Heap.Extends.snoc hPre _
    have hfs' := TypedBackward.TVRDataFields.extend hSnoc hfs
    have hat : (hPre ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) [wLo, wHi]])[hPre.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) [wLo, wHi]) := by simp
    have htvr : TVR P cert (scanFeatures P)
        (hPre ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) [wLo, wHi]])
        (.data dOut) (firAddr64 cOut cLo cHi d) (.ptr (.enum (dataQName dOut)) hPre.length) :=
      .dataPtrVal hptr hat hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
        (by simp [hlay.arityEq]) (by simp [hlay.arityEq]) hfs'
    exact ⟨Heap.Extends.trans hExt hSnoc, by simpa using htvr⟩

/-! ### 1.3 `QuadFieldLayout`: 4-`Field` Crumb Struct (Boxed or Unboxed) -/

/-- Shape layout for a 1-constructor 4-`Field` struct (e.g. `Crumb4`), boxed or unboxed. -/
structure QuadFieldLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo) (b : Nat) where
  D : DataDecl CtorKey
  fl : List Shape
  hdata : cert.data? dOut = some D
  hctor : (cOut.key, fl) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 4
  flLen : fl.length = 4
  hFieldReps : ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .nat b
  hb : 4 ≤ b

/-- Fir representation of 4 `Nat` crumbs under `QuadFieldLayout`. -/
def firQuad4 (cOut : CtorInfo) (n0 n1 n2 n3 : Nat) : IxCC.Fir.Val :=
  .ctor cOut [.lit (.nat n0), .lit (.nat n1), .lit (.nat n2), .lit (.nat n3)]

/-- Plain adapter body matching `BytesPrimLink.wrapQuadResult?`. -/
def wrapQuadBody (dOut : Nat) (ctorNm : String) (boxed : Bool) (e : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  let node : Aiur.Generic.Expr F :=
    .construct (dataQName dOut) (some []) ctorNm
      [.var "_bp_q0", .var "_bp_q1", .var "_bp_q2", .var "_bp_q3"]
  .letValue (.tuple [.bind "_bp_q0", .bind "_bp_q1", .bind "_bp_q2", .bind "_bp_q3"]) e
    (if boxed then .store node else node)

omit [Field F] [DecidableEq F] in
theorem isPlainExpr_wrapQuadBody (dOut : Nat) (ctorNm : String) (boxed : Bool)
    {e : Aiur.Generic.Expr F} (he : isPlainExpr e = true) :
    isPlainExpr (wrapQuadBody (F := F) dOut ctorNm boxed e) = true := by
  unfold wrapQuadBody
  cases boxed <;> simp [isPlainExpr, isPlainList, he]

omit [DecidableEq F] in
private theorem TVRDataFields_quad4 {P : Program} {cert : ShapeCert} {h : Heap F}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    {n0 n1 n2 n3 : Nat} (h0 : n0 < 4) (h1 : n1 < 4) (h2 : n2 < 4) (h3 : n3 < 4) :
    TVRDataFields P cert (scanFeatures P) h dOut hlay.fl
      [.lit (.nat n0), .lit (.nat n1), .lit (.nat n2), .lit (.nat n3)]
      [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)] := by
  have hfl := hlay.flLen
  have hreps := hlay.hFieldReps
  have hb := hlay.hb
  rcases hflEq : hlay.fl with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩
  all_goals try (rw [hflEq] at hfl; simp at hfl; done)
  rw [hflEq] at hreps
  have r0 := hreps s0 (by simp)
  have r1 := hreps s1 (by simp)
  have r2 := hreps s2 (by simp)
  have r3 := hreps s3 (by simp)
  have m0 : n0 < min b natLimit := by unfold natLimit; omega
  have m1 : n1 < min b natLimit := by unfold natLimit; omega
  have m2 : n2 < min b natLimit := by unfold natLimit; omega
  have m3 : n3 < min b natLimit := by unfold natLimit; omega
  exact .consInline (by rw [r0]; rfl) (by rw [r0]; exact .nat m0) <|
    .consInline (by rw [r1]; rfl) (by rw [r1]; exact .nat m1) <|
    .consInline (by rw [r2]; rfl) (by rw [r2]; exact .nat m2) <|
    .consInline (by rw [r3]; rfl) (by rw [r3]; exact .nat m3) .nil

/-- Inversion of `wrapQuadBody`: separates inner `e` evaluation from `TVR` production. -/
theorem eval_wrapQuadBody_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) e) h r h') :
    ∃ v0 v1 v2 v3 h1,
      EvalExpr world [] locals e h (.tuple [v0, v1, v2, v3]) h1 ∧
      ∀ n0 n1 n2 n3 : Nat, n0 < 4 → n1 < 4 → n2 < 4 → n3 < 4 →
        v0 = .field (n0 : F) → v1 = .field (n1 : F) →
        v2 = .field (n2 : F) → v3 = .field (n3 : F) →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOut) (firQuad4 cOut n0 n1 n2 n3) r := by
  unfold wrapQuadBody at ev
  obtain ⟨v0, v1, v2, v3, hm1, evE, evNode⟩ := evalExpr_let_tuple4_inv ev
  refine ⟨v0, v1, v2, v3, hm1, evE, fun n0 n1 n2 n3 h0 h1 h2 h3 hv0 hv1 hv2 hv3 => ?_⟩
  subst hv0; subst hv1; subst hv2; subst hv3
  have hC : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr world []
        (("_bp_q0", .field (n0 : F)) :: ("_bp_q1", .field (n1 : F)) ::
         ("_bp_q2", .field (n2 : F)) :: ("_bp_q3", .field (n3 : F)) :: locals)
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [.var "_bp_q0", .var "_bp_q1", .var "_bp_q2", .var "_bp_q3"]) hA rN hB →
      hA = hB ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key)
        [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)] := by
    intro hA hB rN evC
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2 with | cons a3 t3 =>
    cases t3
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a3
    exact ⟨rfl, rfl⟩
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
    obtain ⟨rfl, rfl⟩ := hC evNode
    exact ⟨Heap.Extends.refl _,
      .dataVal hptr hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
        (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
        (TVRDataFields_quad4 hlay h0 h1 h2 h3)⟩
  | true =>
    simp only [hptr, ↓reduceIte] at evNode
    obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evNode
    obtain ⟨rfl, rfl⟩ := hC evC
    have hat : (hm1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key)
        [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)]])[hm1.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
        [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)]) := by simp
    have htvr : TVR P cert (scanFeatures P)
        (hm1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key)
          [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)]])
        (.data dOut) (firQuad4 cOut n0 n1 n2 n3) (.ptr (.enum (dataQName dOut)) hm1.length) :=
      .dataPtrVal hptr hat hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
        (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
        (TVRDataFields_quad4 hlay h0 h1 h2 h3)
    exact ⟨Heap.Extends.snoc hm1 _, by simpa using htvr⟩

/-- Shape layout for a 1-constructor 4-`UInt32` struct (`Words4`, `< 2^32`), boxed or unboxed. -/
structure QuadU32Layout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo) (b : Nat) where
  D : DataDecl CtorKey
  fl : List Shape
  hdata : cert.data? dOut = some D
  hctor : (cOut.key, fl) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 4
  flLen : fl.length = 4
  hFieldReps : ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .nat b
  hb : 4294967296 ≤ b

omit [DecidableEq F] in
private theorem TVRDataFields_quadU32 {P : Program} {cert : ShapeCert} {h : Heap F}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    {n0 n1 n2 n3 : Nat} (h0 : n0 < 4294967296) (h1 : n1 < 4294967296)
    (h2 : n2 < 4294967296) (h3 : n3 < 4294967296) :
    TVRDataFields P cert (scanFeatures P) h dOut hlay.fl
      [.lit (.nat n0), .lit (.nat n1), .lit (.nat n2), .lit (.nat n3)]
      [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)] := by
  have hfl := hlay.flLen
  have hreps := hlay.hFieldReps
  have hb := hlay.hb
  rcases hflEq : hlay.fl with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩
  all_goals try (rw [hflEq] at hfl; simp at hfl; done)
  rw [hflEq] at hreps
  have r0 := hreps s0 (by simp)
  have r1 := hreps s1 (by simp)
  have r2 := hreps s2 (by simp)
  have r3 := hreps s3 (by simp)
  have m0 : n0 < min b natLimit := by unfold natLimit; omega
  have m1 : n1 < min b natLimit := by unfold natLimit; omega
  have m2 : n2 < min b natLimit := by unfold natLimit; omega
  have m3 : n3 < min b natLimit := by unfold natLimit; omega
  exact .consInline (by rw [r0]; rfl) (by rw [r0]; exact .nat m0) <|
    .consInline (by rw [r1]; rfl) (by rw [r1]; exact .nat m1) <|
    .consInline (by rw [r2]; rfl) (by rw [r2]; exact .nat m2) <|
    .consInline (by rw [r3]; rfl) (by rw [r3]; exact .nat m3) .nil

/-- Inversion of `wrapQuadBody` for 32-bit word structs (`QuadU32Layout`). -/
theorem eval_wrapQuadBody_u32_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) e) h r h') :
    ∃ v0 v1 v2 v3 h1,
      EvalExpr world [] locals e h (.tuple [v0, v1, v2, v3]) h1 ∧
      ∀ n0 n1 n2 n3 : Nat, n0 < 4294967296 → n1 < 4294967296 →
        n2 < 4294967296 → n3 < 4294967296 →
        v0 = .field (n0 : F) → v1 = .field (n1 : F) →
        v2 = .field (n2 : F) → v3 = .field (n3 : F) →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOut) (firQuad4 cOut n0 n1 n2 n3) r := by
  unfold wrapQuadBody at ev
  obtain ⟨v0, v1, v2, v3, hm1, evE, evNode⟩ := evalExpr_let_tuple4_inv ev
  refine ⟨v0, v1, v2, v3, hm1, evE, fun n0 n1 n2 n3 h0 h1 h2 h3 hv0 hv1 hv2 hv3 => ?_⟩
  subst hv0; subst hv1; subst hv2; subst hv3
  have hC : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr world []
        (("_bp_q0", .field (n0 : F)) :: ("_bp_q1", .field (n1 : F)) ::
         ("_bp_q2", .field (n2 : F)) :: ("_bp_q3", .field (n3 : F)) :: locals)
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [.var "_bp_q0", .var "_bp_q1", .var "_bp_q2", .var "_bp_q3"]) hA rN hB →
      hA = hB ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key)
        [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)] := by
    intro hA hB rN evC
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2 with | cons a3 t3 =>
    cases t3
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a3
    exact ⟨rfl, rfl⟩
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
    obtain ⟨rfl, rfl⟩ := hC evNode
    exact ⟨Heap.Extends.refl _,
      .dataVal hptr hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
        (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
        (TVRDataFields_quadU32 hlay h0 h1 h2 h3)⟩
  | true =>
    simp only [hptr, ↓reduceIte] at evNode
    obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evNode
    obtain ⟨rfl, rfl⟩ := hC evC
    have hat : (hm1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key)
        [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)]])[hm1.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
        [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)]) := by simp
    have htvr : TVR P cert (scanFeatures P)
        (hm1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key)
          [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F)]])
        (.data dOut) (firQuad4 cOut n0 n1 n2 n3) (.ptr (.enum (dataQName dOut)) hm1.length) :=
      .dataPtrVal hptr hat hlay.hdata hlay.hctor hlay.atIdx hlay.keyEq
        (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
        (TVRDataFields_quadU32 hlay h0 h1 h2 h3)
    exact ⟨Heap.Extends.snoc hm1 _, by simpa using htvr⟩

/-! ### 1.4 `DataByteListLayout` and Unified `StreamInBridge` / `StreamOutBridge` -/

/-- Monomorphic `Prog::D<dByte>` byte-list layout (`nil () | cons (Field, &D<dByte>)`, unboxed
outer enum with pointer-indirected tail, matching `TypedRep.isIntrinsicListDecl`). -/
structure DataByteListLayout (P : Program) (cert : ShapeCert)
    (dByte : Nat) (cNil cCons : CtorInfo) (idxNil idxCons : Nat)
    (eNil eCons : IxCC.Lam.CtorInfo) where
  D : DataDecl CtorKey
  shHead : Shape
  shTail : Shape
  hdata : cert.data? dByte = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dByte = false
  hTailPtr : dataFieldNeedsPtr P cert (scanFeatures P) dByte (.data dByte) = true
  hNilCtor : (cNil.key, []) ∈ D.ctors
  hConsCtor : (cCons.key, [shHead, shTail]) ∈ D.ctors
  hTwoCtors : ∀ k' fl', (k', fl') ∈ D.ctors →
    (k' = cNil.key ∧ fl' = []) ∨ (k' = cCons.key ∧ fl' = [shHead, shTail])
  hKeyNe : cNil.key ≠ cCons.key
  hCtorNameNe : ctorNameOf idxNil cNil.key ≠ ctorNameOf idxCons cCons.key
  atNil : P.ctors[idxNil]? = some eNil
  atCons : P.ctors[idxCons]? = some eCons
  keyNil : eNil.key = cNil.key
  keyCons : eCons.key = cCons.key
  arityNil : eNil.arity = 0
  arityCons : eCons.arity = 2
  hHeadRep : (repOf P cert (scanFeatures P) shHead = .w8) ∨
    (∃ b, 256 ≤ b ∧ repOf P cert (scanFeatures P) shHead = .nat b)
  hTailRep : repOf P cert (scanFeatures P) shTail = .data dByte

/-- Associated `CodecPrimLink.MonoByteListDesc` for a `DataByteListLayout`. -/
def DataByteListLayout.toDesc {P : Program} {cert : ShapeCert} {dByte idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (_ : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons) :
    MonoByteListDesc :=
  { enumName := dataName dByte
    nilCtor := ctorNameOf idxNil cNil.key
    consCtor := ctorNameOf idxCons cCons.key }

/-- Canonical `Fir.Val` byte list built from `List UInt8`. -/
def firByteList (cNil cCons : CtorInfo) : List UInt8 → IxCC.Fir.Val
  | [] => .ctor cNil []
  | b :: rest => .ctor cCons [.lit (.nat b.toNat), firByteList cNil cCons rest]

/-- Relational correspondence between a `Fir.Val` byte list (up to `CtorKey`) and `List UInt8`. -/
inductive FirByteListVal (kNil kCons : CtorKey) : List UInt8 → IxCC.Fir.Val → Prop where
  | nil {c : CtorInfo} (hk : c.key = kNil) : FirByteListVal kNil kCons [] (.ctor c [])
  | cons {c : CtorInfo} (hk : c.key = kCons) {b : UInt8} {bs : List UInt8} {tl : IxCC.Fir.Val}
      (htl : FirByteListVal kNil kCons bs tl) :
      FirByteListVal kNil kCons (b :: bs) (.ctor c [.lit (.nat b.toNat), tl])

omit [DecidableEq F] in
/-- Convert `WitnessIO.DataByteListRel` directly into `TVR` for `firByteList`. -/
theorem DataByteListRel_to_TVR {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    {h : Heap F} {bs : List UInt8} {w : SourceValue F}
    (hr : DataByteListRel (dataQName dByte) (ctorNameOf idxNil cNil.key)
      (ctorNameOf idxCons cCons.key) h bs w) :
    TVR P cert (scanFeatures P) h (.data dByte) (firByteList cNil cCons bs) w := by
  induction hr with
  | nil =>
    exact .dataVal L.hnoPtr L.hdata L.hNilCtor L.atNil L.keyNil
      (by simp [L.arityNil]) (by simp [L.arityNil]) .nil
  | @cons b tl addr tailVal hat htl ih =>
    have hHeadTVR : TVR P cert (scanFeatures P) h (repOf P cert (scanFeatures P) L.shHead)
        (.lit (.nat b.toNat)) (.field (b.toNat : F)) := by
      rcases L.hHeadRep with h8 | ⟨bB, hbB, hNat⟩
      · rw [h8]; exact .w8 b.toNat_lt
      · rw [hNat]
        have hlt : b.toNat < min bB natLimit := by
          have := b.toNat_lt; unfold natLimit; omega
        exact .nat hlt
    have hHeadNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dByte
        (repOf P cert (scanFeatures P) L.shHead) = false := by
      rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
      · rw [h8]; rfl
      · rw [hNat]; rfl
    have hTailTy : tailVal.type = .enum (dataQName dByte) := by
      cases htl <;> simp
    have hFields : TVRDataFields P cert (scanFeatures P) h dByte [L.shHead, L.shTail]
        [.lit (.nat b.toNat), firByteList cNil cCons tl]
        [.field (b.toNat : F), .ptr (.enum (dataQName dByte)) addr] := by
      refine .consInline hHeadNoPtr hHeadTVR ?_
      rw [← hTailTy]
      exact .consPtr (by rw [L.hTailRep]; exact L.hTailPtr) hat (by rw [L.hTailRep]; exact ih) .nil
    exact .dataVal L.hnoPtr L.hdata L.hConsCtor L.atCons L.keyCons
      (by simp [L.arityCons]) (by simp [L.arityCons]) hFields

private theorem eval_codecDataByteListToStream_of_TVR_N {P : Program} {cert : ShapeCert}
    {world : World F} (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (codecDataByteListToStreamName L.toDesc)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field))) :
    ∀ (depth : Nat) {v w r : SourceValue F} {fv : IxCC.Fir.Val} {h h' : Heap F},
      v = w →
      TVR P cert (scanFeatures P) h (.data dByte) fv w →
      EvalFnN world depth (qualified (codecDataByteListToStreamName L.toDesc)) [v] h r h' →
      Heap.Extends h h' ∧
      ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧ ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro v w r fv h h' hvw htvr evN
    subst hvw
    have hplain : isPlainExpr (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field)) = true := by
      rw [isPlainExpr_qualifyExprF]
      exact CodecPrimLink.isPlainExpr_codecDataByteListToStreamBody L.toDesc .field
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hno : hasDoubleColon (dataName dByte).toList = false := hasDoubleColon_dataName dByte
    have hqD : qualifyName L.toDesc.enumName = dataQName dByte := by
      simp [DataByteListLayout.toDesc, dataQName, qualifyName, hno]
    have hqSelf : qualifyName (codecDataByteListToStreamName L.toDesc) =
        qualified (codecDataByteListToStreamName L.toDesc) := by
      simp [qualifyName, hasDoubleColon_codecDataToStream L.toDesc hno]
    have hqList : qualifyName "Lists::Node" = "Lists::Node" := by
      simp [qualifyName, hasDoubleColon]
    have hqFF : qualifyName "UInt8::from_field" = "UInt8::from_field" := by
      simp [qualifyName, hasDoubleColon]
    simp only [codecDataByteListToStreamBody, Lower.matchE, Lower.callE, Lower.vE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, Option.map_some, Lower.qualifyTy, hqD, hqSelf, hqList, hqFF] at body
    obtain ⟨vx, _, _, _, evX, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨hfx, rfl⟩ := evalExprN_var_inv evX
    simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true, Option.some.injEq,
      Prod.mk.injEq] at hfx
    obtain ⟨_, rfl⟩ := hfx
    have hctor : constructorName [] (.named (dataQName dByte) []) = dataQName dByte := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
      Blake3Spec.byteStreamEnum_inst
    obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ :=
      TVR_data_noPtr_inv L.hnoPtr htvr
    rw [L.hdata, Option.some.injEq] at hd'
    subst hd'
    rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
    · cases hfs
      rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
      · simp only [DataByteListLayout.toDesc, World.matchPattern, matchPatternWith, hctor,
          bne_self_eq_false, Bool.false_or, List.length_nil, Bool.or_false] at hm
        split at hm
        · simp at hm
        · simp [matchListWith] at hm
          subst hm
          obtain ⟨_, _, evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa using evArm)
          cases evC with
          | construct ha =>
            cases ha; rw [hinst]
            exact ⟨Heap.Extends.snoc _ _, [], .nil hkNil, by simpa using ByteStreamRel.allocNil _⟩
      · exfalso
        rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · simp [DataByteListLayout.toDesc, World.matchPattern, matchPatternWith, hctor] at hm2
        · exact Blake3Spec.selectArm_nil_inv hsel3
    · cases hfs with
      | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
        cases hTl with
        | @consPtr _ _ _ _ _ addr _ _ _ hat hTailTVR hNil =>
          cases hNil
          have hHdNat : ∃ n : Nat, n < natLimit ∧ vHd = .lit (.nat n) ∧ wHd = .field (n : F) := by
            rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
            · rw [h8] at hHd
              obtain ⟨n, hlt, rfl, rfl⟩ := TVR_w8_inv hHd
              exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
            · rw [hNat] at hHd
              obtain ⟨n, _, hlt, rfl, rfl⟩ := TVR_nat_inv hHd
              exact ⟨n, hlt, rfl, rfl⟩
          obtain ⟨n, hnLt, rfl, rfl⟩ := hHdNat
          rw [L.hTailRep] at hTailTVR
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso
            simp [DataByteListLayout.toDesc, World.matchPattern, matchPatternWith, hctor] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
            · simp only [DataByteListLayout.toDesc, World.matchPattern, matchPatternWith, hctor,
                bne_self_eq_false, Bool.false_or, List.length_cons, List.length_nil,
                Bool.or_false] at hm2
              split at hm2
              · simp at hm2
              · simp [matchListWith, matchPatternWith] at hm2
                subst hm2
                obtain ⟨_, _, evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa using evArm)
                cases evC with
                | construct ha =>
                  cases ha with | cons eHd t1 =>
                  cases t1 with | cons eTl t2 =>
                  cases t2
                  obtain ⟨_, vb', _, _, evB, calFF⟩ := evalExprN_call1_inv eHd
                  obtain ⟨hfb, rfl⟩ := evalExprN_var_inv evB
                  simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq,
                    Prod.mk.injEq] at hfb
                  obtain ⟨_, rfl⟩ := hfb
                  obtain ⟨rfl, rfl, bNat, hbLt, hbEq⟩ := base.u8_from_field _ _ _ _ calFF.toEvalFn
                  have hbId : bNat = n :=
                    fc.natCast_inj56 (by unfold natLimit; omega) hnLt (Value.field.inj hbEq).symm
                  subst hbId
                  let b : UInt8 := UInt8.ofNat bNat
                  have hbToNat : b.toNat = bNat := by
                    simp only [b, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hbLt
                  obtain ⟨d', vRest, _, hltD, evLoad, calRec⟩ := evalExprN_call1_inv eTl
                  obtain ⟨vPtr, evR, hload⟩ := evalExprN_load_inv evLoad
                  obtain ⟨hfr, rfl⟩ := evalExprN_var_inv evR
                  have hbr : ("b" == "rest") = false := by decide
                  simp only [List.find?_cons, hbr,
                    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfr
                  obtain ⟨_, rfl⟩ := hfr
                  simp [loadValue, hat] at hload
                  subst hload
                  obtain ⟨extTl, restBs, hFirTl, hStrTl⟩ := ih d' hltD rfl hTailTVR calRec
                  rw [hinst]
                  refine ⟨extTl.trans (Heap.Extends.snoc _ _), b :: restBs,
                    by rw [← hbToNat]; exact .cons hkCons hFirTl, ?_⟩
                  simpa [bv, hbToNat] using ByteStreamRel.allocCons (b := b) hStrTl
            · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3
        | consInline hnp _ _ =>
          rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
      | consPtr hp _ _ _ =>
        rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
        · rw [h8] at hp; cases hp
        · rw [hNat] at hp; cases hp

/-- Certified soundness of `Prog::_codec_<D>_to_stream` directly on `TVR`, enforcing `< 256`
on every byte via `UInt8::from_field` and yielding exact `FirByteListVal` + `ByteStreamRel`. -/
theorem eval_codecDataByteListToStream_of_TVR {P : Program} {cert : ShapeCert}
    {world : World F} (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (codecDataByteListToStreamName L.toDesc)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field)))
    {fv : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv w)
    (ev : EvalFn world (qualified (codecDataByteListToStreamName L.toDesc)) [w] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_codecDataByteListToStream_of_TVR_N fc base L hfn depth rfl htvr evN

/-- Unified byte-stream input bridge (instantiated for both zero-copy `Bytes::Stream` and
monomorphic `DataByteListLayout`). -/
structure StreamInBridge (P : Program) (cert : ShapeCert) (world : World F) (rIn : Rep) where
  firBytes : IxCC.Fir.Val → List UInt8 → Prop
  unwrapExpr : String → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w sPtr : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    TVR P cert (scanFeatures P) h rIn v w →
    EvalExpr world [] locals (unwrapExpr nm) h sPtr h' →
    Heap.Extends h h' ∧ ∃ bs, firBytes v bs ∧ ByteStreamRel h' bs sPtr

/-- Zero-copy `Bytes::Stream` input bridge (identity unwrap `.var nm`). -/
def StreamInBridge.ofByteStream {P : Program} {cert : ShapeCert} {world : World F} {rIn : Rep}
    (firBytes : IxCC.Fir.Val → List UInt8 → Prop)
    (hBridge : ∀ (v : IxCC.Fir.Val) (w : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v w →
      ∃ bs, firBytes v bs ∧ ByteStreamRel h bs w) :
    StreamInBridge P cert world rIn where
  firBytes := firBytes
  unwrapExpr := Aiur.Generic.Expr.var
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlook htvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev
    exact ⟨Heap.Extends.refl _, hBridge _ _ _ htvr⟩

/-- Monomorphic `DataByteList` input bridge (auto-discharged via `Prog::_codec_<D>_to_stream`). -/
def StreamInBridge.ofDataByteList {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (codecDataByteListToStreamName L.toDesc)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field))) :
    StreamInBridge P cert world (.data dByte) where
  firBytes := fun v bs => FirByteListVal cNil.key cCons.key bs v
  unwrapExpr := fun nm => .call (qualified (codecDataByteListToStreamName L.toDesc)) (some []) [.var nm]
  isPlain_unwrap := fun _ => by simp [isPlainExpr, isPlainList]
  eval_unwrap := fun _ _ _ _ _ _ _ hlook htvr ev => by
    obtain ⟨va, _, evA, evCal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evA
    exact eval_codecDataByteListToStream_of_TVR fc base L hfn htvr evCal

/-- Unified byte-stream output bridge (instantiated for both zero-copy `Bytes::Stream` and
monomorphic `DataByteListLayout`), in both unbounded and depth-preserving continuation-inversion form. -/
structure StreamOutBridge (P : Program) (cert : ShapeCert) (world : World F) (rOut : Rep) where
  firOut : List UInt8 → IxCC.Fir.Val
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    Backward.EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ sPtr h1,
      Backward.EvalExprN world d [] locals e h sPtr h1 ∧
      ∀ bs, ByteStreamRel h1 bs sPtr →
        Heap.Extends h1 h' ∧ TVR P cert (scanFeatures P) h' rOut (firOut bs) r

theorem StreamOutBridge.eval_wrap {P : Program} {cert : ShapeCert} {world : World F} {rOut : Rep}
    (sOut : StreamOutBridge P cert world rOut) (locals : Environment F Nat)
    (e : Aiur.Generic.Expr F) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (sOut.wrapExpr e) h r h') :
    ∃ sPtr h1,
      EvalExpr world [] locals e h sPtr h1 ∧
      ∀ bs, ByteStreamRel h1 bs sPtr →
        Heap.Extends h1 h' ∧ TVR P cert (scanFeatures P) h' rOut (sOut.firOut bs) r := by
  obtain ⟨d, evN⟩ := Backward.EvalExprN.ofEvalExpr ev
  obtain ⟨sPtr, h1, evEN, hcont⟩ := sOut.eval_wrapN d locals e evN
  exact ⟨sPtr, h1, evEN.toEvalExpr, hcont⟩

/-- Zero-copy `Bytes::Stream` output bridge (identity wrap). -/
def StreamOutBridge.ofByteStream {P : Program} {cert : ShapeCert} {world : World F} {rOut : Rep}
    (firOut : List UInt8 → IxCC.Fir.Val)
    (hBridge : ∀ (h : Heap F) (bs : List UInt8) (sPtr : SourceValue F),
      ByteStreamRel h bs sPtr →
      TVR P cert (scanFeatures P) h rOut (firOut bs) sPtr) :
    StreamOutBridge P cert world rOut where
  firOut := firOut
  wrapExpr := id
  isPlain_wrap := fun _ he => he
  eval_wrapN := fun _ _ _ _ _ _ ev =>
    ⟨_, _, ev, fun bs hbs => ⟨Heap.Extends.refl _, hBridge _ bs _ hbs⟩⟩

/-- Monomorphic `DataByteList` output bridge (auto-discharged via `Prog::_codec_stream_to_<D>`). -/
def StreamOutBridge.ofDataByteList {P : Program} {cert : ShapeCert} {world : World F}
    (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hfn : WorldHasFn world (qualified (codecStreamToDataByteListName L.toDesc)) ["s"]
      (qualifyExprF F (codecStreamToDataByteListBody L.toDesc .field))) :
    StreamOutBridge P cert world (.data dByte) where
  firOut := firByteList cNil cCons
  wrapExpr := fun e => .call (qualified (codecStreamToDataByteListName L.toDesc)) (some []) [e]
  isPlain_wrap := fun _ he => by simp [isPlainExpr, isPlainList, he]
  eval_wrapN := fun _ _ _ _ _ _ ev => by
    obtain ⟨_, sPtr, h1, _, evE, evCal⟩ := evalExprN_call1_inv ev
    refine ⟨sPtr, h1, evE, fun bs hbs => ?_⟩
    have hno : hasDoubleColon L.toDesc.enumName.toList = false := hasDoubleColon_dataName dByte
    obtain ⟨ext, hdata⟩ := eval_codecStreamToDataByteList_sound base L.toDesc hno hfn hbs evCal.toEvalFn
    exact ⟨ext, DataByteListRel_to_TVR L (by simpa [DataByteListLayout.toDesc, dataQName] using hdata)⟩

end Helpers

/-! ## Section 2: `BytesPrim` `ChipSpec` & `BoundSound` (All 7 Live `IxVM` Bindings) -/

section BytesPrimInstantiation

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Helper: lookup a variable `nm` behind a single `_bp_<pfx>_0..7` prefix block. -/
private theorem find?_behind_bp {pfx nm : String} {ns : List Nat} {locals : Environment F Nat}
    (hFresh : nm ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}") :
    ((((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
      (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals).find? (·.1 == nm) =
    locals.find? (·.1 == nm) := by
  rw [List.find?_append]
  have hNone : (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
      (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))).find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hfst : p.1 ∈ (List.range 8).map fun i => s!"_bp_{pfx}_{i}" := (List.of_mem_zip hp).1
    simp only [beq_iff_eq]
    intro heq; subst heq; exact hFresh hfst
  rw [hNone, Option.none_or]

/-- Helper: evaluate `.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)` in an
environment whose front binds those 8 names to `ns.map (.field ·)`. -/
private theorem evalExpr_bpArray_front {world : World F} {locals : Environment F Nat}
    {pfx : String} {ns : List Nat} (hlen : ns.length = 8) {v : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world []
      ((((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)
      (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)) h v h') :
    v = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ h' = h := by
  cases ev with
  | array hargs =>
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq
      (expected := ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))
      (by simp [hlen]) (fun i hi =>
        find?_zip_append_getElem (bpNames_nodup pfx) (by simp [hlen]) i hi) hargs
    exact ⟨rfl, rfl⟩

/-- Helper: evaluate `.array` for `pfx1` behind an outer binding of `pfx2` with disjoint names. -/
private theorem evalExpr_bpArray_behind {world : World F} {locals : Environment F Nat}
    {pfx1 pfx2 : String}
    (hdisj : ∀ j < 8, ∀ k < 8, s!"_bp_{pfx2}_{j}" ≠ s!"_bp_{pfx1}_{k}")
    {ns1 ns2 : List Nat} (hlen1 : ns1.length = 8) (_hlen2 : ns2.length = 8)
    {v : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world []
      ((((List.range 8).map fun i => s!"_bp_{pfx2}_{i}").zip
        (ns2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
       ((((List.range 8).map fun i => s!"_bp_{pfx1}_{i}").zip
        (ns1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals))
      (.array (((List.range 8).map fun i => s!"_bp_{pfx1}_{i}").map .var)) h v h') :
    v = .tuple (ns1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ h' = h := by
  cases ev with
  | array hargs =>
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq
      (expected := ns1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))
      (by simp [hlen1]) (fun i hi => by
        have hi8 : i < 8 := by simpa using hi
        have hFresh : (((List.range 8).map fun k => s!"_bp_{pfx1}_{k}")[i]'hi) ∉
            (List.range 8).map fun j => s!"_bp_{pfx2}_{j}" := by
          intro hmem
          obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
          have hj8 : j < 8 := List.mem_range.mp hj
          simp only [List.getElem_map, List.getElem_range] at heq
          exact hdisj j hj8 i hi8 heq
        rw [find?_behind_bp hFresh]
        exact find?_zip_append_getElem (bpNames_nodup pfx1) (by simp [hlen1]) i hi) hargs
    exact ⟨rfl, rfl⟩

/-! ### 2.1 `ixvm.bytes.digest_words_eq` (`BytesPrim::digest_words_eq`) -/

/-- Adapter body for `BytesPrim::digest_words_eq` matching `BytesPrimLink.bytesPrimOpBody`. -/
def bytesDigestWordsEqBody {P : Program} {cert : ShapeCert} {rBool : Rep}
    (LBool : BoolOutLayout P cert rBool) (dIn : Nat) (ctorNm : String) (boxed : Bool)
    (aNm bNm : String) : Aiur.Generic.Expr F :=
  LBool.wrapExpr <|
    unpackDigestWordsBody dIn ctorNm boxed "a" (.var aNm) fun ea =>
    unpackDigestWordsBody dIn ctorNm boxed "b" (.var bNm) fun eb =>
    .call "BytesPrim::digest_words_eq" (some []) [ea, eb]

/-- `ChipSpec` for `ixvm.bytes.digest_words_eq` over `BytesPrimContracts`. -/
theorem bytesPrim_digest_words_eq_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip aNm bNm : String} {rBool : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (cA cB : CtorInfo) (nsA nsB : List Nat),
        cA.key = cIn.key ∧ cB.key = cIn.key ∧ nsA.length = 8 ∧ nsB.length = 8 ∧
        (∀ x ∈ nsA, x < min b natLimit) ∧ (∀ x ∈ nsB, x < min b natLimit) ∧
        vs = [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] ∧
        v = LBool.firBool (decide (nsA = nsB))) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vA _ wA _ htvrA t1 =>
    cases t1 with | @cons _ _ vB _ wB _ htvrB t2 =>
    cases t2
    have hplain : isPlainExpr (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm) = true :=
      LBool.isPlain_wrapExpr <| isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ea hea =>
        isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun eb heb => by
          simp [isPlainExpr, isPlainList, hea, heb]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    unfold bytesDigestWordsEqBody at evBody
    obtain ⟨v1, h1, evU, hWrap⟩ := LBool.eval_wrapExpr_inv evBody
    obtain ⟨cA, nsA, hkA, hlenA, hltA, rfl, evU2⟩ :=
      eval_unpackDigestWordsBody_inv hlay (by simp) htvrA evU
    have hLookB : ((((List.range 8).map fun i => s!"_bp_{"a"}_{i}").zip
        (nsA.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ [(aNm, wA), (bNm, wB)]).find?
        (·.1 == bNm) = some (bNm, wB) := by
      rw [find?_behind_bp hbFresh]; simp [beq_false_of_ne hab]
    obtain ⟨cB, nsB, hkB, hlenB, hltB, rfl, evCal⟩ :=
      eval_unpackDigestWordsBody_inv hlay hLookB htvrB evU2
    obtain ⟨va, vb, hA1, hB1, evEa, evEb, calEq⟩ := evalExpr_call2_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_behind (pfx1 := "a") (pfx2 := "b")
      (fun j hj k hk => by interval_cases j <;> interval_cases k <;> decide) hlenA hlenB evEa
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlenB evEb
    let vecA : Vector F 8 := ⟨(nsA.map fun (n : Nat) => (n : F)).toArray, by simp [hlenA]⟩
    let vecB : Vector F 8 := ⟨(nsB.map fun (n : Nat) => (n : F)).toArray, by simp [hlenB]⟩
    have hMapA : vecA.toList.map (Value.field : F → SourceValue F) =
        nsA.map fun (n : Nat) => (Value.field (n : F) : SourceValue F) := by
      simp [vecA]
    have hMapB : vecB.toList.map (Value.field : F → SourceValue F) =
        nsB.map fun (n : Nat) => (Value.field (n : F) : SourceValue F) := by
      simp [vecB]
    rw [← hMapA, ← hMapB] at calEq
    obtain ⟨rfl, rfl⟩ := hc.digest_words_eq calEq
    have hIff : (vecA = vecB) ↔ (nsA = nsB) := by
      constructor
      · intro heq
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have hgi : vecA.toList[i]? = vecB.toList[i]? := by rw [heq]
        simp [vecA, vecB, hi1, hi2] at hgi
        exact fc.natCast_inj56
          (lt_of_lt_of_le (hltA nsA[i] (List.getElem_mem hi1)) (Nat.min_le_right _ _))
          (lt_of_lt_of_le (hltB nsB[i] (List.getElem_mem hi2)) (Nat.min_le_right _ _)) hgi
      · intro heq; subst heq; rfl
    have hv1 : (Value.field (if vecA = vecB then (1 : F) else 0) : SourceValue F) =
        .field (if decide (nsA = nsB) then (1 : F) else 0) := by
      by_cases hEq : nsA = nsB
      · simp [hEq, hIff.mpr hEq]
      · have hVec : vecA ≠ vecB := fun h => hEq (hIff.mp h)
        simp [hEq, hVec]
    obtain ⟨_, htvrOut⟩ := hWrap (decide (nsA = nsB)) hv1
    rw [hRet]
    exact ⟨LBool.firBool (decide (nsA = nsB)),
      ⟨cA, cB, nsA, nsB, hkA, hkB, hlenA, hlenB, hltA, hltB, rfl, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.digest_words_eq` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_digest_words_eq_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip aNm bNm : String} {rBool : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm) (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn s.world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
        .ok (LBool.firBool (decide (nsA = nsB))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_digest_words_eq_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay LBool hab hbFresh hwf hParam hRet)
    (fun _ _ ⟨cA, cB, nsA, nsB, hkA, hkB, hlenA, hlenB, hltA, hltB, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody cA cB nsA nsB hkA hkB hlenA hlenB hltA hltB)
    hRed

/-! ### 2.2 `ixvm.bytes.byte_crumbs4` (`BytesPrim::byte_crumbs4`) -/

/-- `ChipSpec` for `ixvm.bytes.byte_crumbs4` (supports both `.w8` and `.nat bIn` inputs). -/
theorem bytesPrim_byte_crumbs4_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip argNm : String} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ n : Nat, n < 256 ∧ vs = [.lit (.nat n)] ∧
        v = firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 rest =>
    cases rest
    have hInNat : ∃ n0 : Nat, n0 < natLimit ∧ v0 = .lit (.nat n0) ∧ w0 = .field (n0 : F) := by
      rcases hIn with rfl | ⟨_, rfl⟩
      · obtain ⟨n0, hlt, rfl, rfl⟩ := TVR_w8_inv htvr0
        exact ⟨n0, by unfold natLimit; omega, rfl, rfl⟩
      · obtain ⟨n0, _, hlt, rfl, rfl⟩ := TVR_nat_inv htvr0
        exact ⟨n0, hlt, rfl, rfl⟩
    obtain ⟨n0, hn0Lt, rfl, rfl⟩ := hInNat
    have hplain : isPlainExpr (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])) = true :=
      isPlainExpr_wrapQuadBody _ _ _ (by simp [isPlainExpr, isPlainList])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨q0, q1, q2, q3, h1, evCal, hWrap⟩ := eval_wrapQuadBody_inv hlay evBody
    obtain ⟨va, _, evV, cal⟩ := evalExpr_call1_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evV
    obtain ⟨rfl, n1, hn1Lt, heqF, hTup⟩ := hc.byte_crumbs4 cal
    have hnEq : n0 = n1 :=
      fc.natCast_inj56 hn0Lt (by unfold natLimit; omega) (Value.field.inj heqF)
    subst hnEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hTup
    obtain ⟨_, htvrOut⟩ := hWrap (n0 % 4) ((n0 / 4) % 4) ((n0 / 16) % 4) ((n0 / 64) % 4)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hq0 hq1 hq2 hq3
    rw [hRet]
    exact ⟨firQuad4 cOut (n0 % 4) ((n0 / 4) % 4) ((n0 / 16) % 4) ((n0 / 64) % 4),
      ⟨n0, hn1Lt, rfl, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.byte_crumbs4` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_byte_crumbs4_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn s.world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ n, n < 256 →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n)] =
        .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_byte_crumbs4_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay hIn hwf hParam hRet)
    (fun _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody n hn)
    hRed

/-! ### 2.3 `ixvm.bytes.digest_to_stream` (`BytesPrim::digest_to_stream`) -/

/-- `ChipSpec` for `ixvm.bytes.digest_to_stream` (parametric over `StreamOutBridge`). -/
theorem bytesPrim_digest_to_stream_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip argNm : String} {rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert world rOut)
    (hwf : WorldHasFn world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        v = sOut.firOut (Blake3.Pure.cvBytes ws).toList) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | cons htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]) = true :=
      sOut.isPlain_wrap _ <| isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ed hed => by
        simp [isPlainExpr, isPlainList, hed]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evU, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evCal⟩ :=
      eval_unpackDigestWordsBody_inv hlay (by simp) htvr0 evU
    obtain ⟨vd, h1', evEd, cal⟩ := evalExpr_call1_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen evEd
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨_, ws, hdw, hbs⟩ := hc.digest_to_stream cal
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ hbs
    rw [hRet]
    exact ⟨sOut.firOut (Blake3.Pure.cvBytes ws).toList, ⟨c', ws, hk, by rw [hnsEq], rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.digest_to_stream` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_digest_to_stream_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_digest_to_stream_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sOut hwf hParam hRet)
    (fun _ _ ⟨c', ws, hk, hvs, hv⟩ => by subst hvs; subst hv; exact hBody c' ws hk)
    hRed

/-! ### 2.4 `ixvm.bytes.prepend_digest` (`BytesPrim::prepend_digest`) -/

/-- `ChipSpec` for `ixvm.bytes.prepend_digest` (parametric over `StreamInBridge` & `StreamOutBridge`). -/
theorem bytesPrim_prepend_digest_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip dNm tNm : String} {rTail rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert world rTail)
    (sOut : StreamOutBridge P cert world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val)
          (tailBs : List UInt8),
        c'.key = cIn.key ∧ sIn.firBytes vTail tailBs ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] ∧
        v = sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ wD _ htvrD t1 =>
    cases t1 with | @cons _ _ vT _ wT _ htvrT t2 =>
    cases t2
    have hplain : isPlainExpr (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]) = true :=
      sOut.isPlain_wrap _ <| isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ed hed => by
        simp [isPlainExpr, isPlainList, hed, sIn.isPlain_unwrap]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evU, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evCal⟩ :=
      eval_unpackDigestWordsBody_inv hlay (by simp) htvrD evU
    obtain ⟨vd, vt, hD1, hT1, evEd, evEt, cal⟩ := evalExpr_call2_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen evEd
    have hLookT : ((((List.range 8).map fun i => s!"_bp_{"d"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ [(dNm, wD), (tNm, wT)]).find?
        (·.1 == tNm) = some (tNm, wT) := by
      rw [find?_behind_bp htFresh]; simp [beq_false_of_ne hdt]
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _ hLookT htvrT evEt
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨_, ws, hdw, hbs⟩ := hc.prepend_digest hTailStr cal
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ hbs
    rw [hRet]
    exact ⟨sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs),
      ⟨c', ws, vT, tailBs, hk, hfb, by rw [hnsEq], rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.prepend_digest` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_prepend_digest_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip dNm tNm : String} {rTail rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm) (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
        .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_prepend_digest_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sIn sOut hdt htFresh hwf hParam hRet)
    (fun _ _ ⟨c', ws, vT, tailBs, hk, hfb, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody c' ws vT tailBs hk hfb)
    hRed

/-! ### 2.5 `blake3.hash_leaf33` (`BytesPrim::blake3_hash_leaf33`) -/

/-- `ChipSpec` for `blake3.hash_leaf33` over `BytesPrimContracts`. -/
theorem bytesPrim_blake3_hash_leaf33_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip dNm : String}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        let bs := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bs) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | cons htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (unpackDigestWordsBody (F := F) dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun ed hed =>
        isPlainExpr_packDigestWordsBody _ _ _ (by simp [isPlainExpr, isPlainList, hed])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hIn (by simp) htvr0 evBody
    obtain ⟨vOut, h1, evCal, hWrap⟩ := eval_packDigestWordsBody_inv hOut evPack
    obtain ⟨vd, h1', evEd, cal⟩ := evalExpr_call1_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen evEd
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨rfl, ws, hdw, rfl, hdig⟩ := hc.blake3_hash_leaf33 cal
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ rfl
    rw [hRet]
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)),
      ⟨c', ws, hk, by rw [hnsEq], rfl, hdig⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `blake3.hash_leaf33` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_blake3_hash_leaf33_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip dNm : String}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_blake3_hash_leaf33_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hIn hOut hwf hParam hRet)
    (fun _ _ ⟨c', ws, hk, hvs, hv, _⟩ => by subst hvs; subst hv; exact hBody c' ws hk)
    hRed

/-! ### 2.6 `blake3.hash_node65` (`BytesPrim::blake3_hash_node65`) -/

/-- `ChipSpec` for `blake3.hash_node65` over `BytesPrimContracts`. -/
theorem bytesPrim_blake3_hash_node65_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip lNm rNm : String}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
        cL'.key = cL.key ∧ cR'.key = cR.key ∧
        vs = [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
              firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] ∧
        let bs := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bs) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ wL _ htvrL t1 =>
    cases t1 with | @cons _ _ _ _ wR _ htvrR t2 =>
    cases t2
    have hplain : isPlainExpr (unpackDigestWordsBody (F := F) dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun el hel =>
        isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun er her =>
          isPlainExpr_packDigestWordsBody _ _ _ (by simp [isPlainExpr, isPlainList, hel, her])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨cL', nsL, hkL, hlenL, hltL, rfl, evU2⟩ :=
      eval_unpackDigestWordsBody_inv hL (by simp) htvrL evBody
    have hLookR : ((((List.range 8).map fun i => s!"_bp_{"l"}_{i}").zip
        (nsL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ [(lNm, wL), (rNm, wR)]).find?
        (·.1 == rNm) = some (rNm, wR) := by
      rw [find?_behind_bp hrFresh]; simp [beq_false_of_ne hlr]
    obtain ⟨cR', nsR, hkR, hlenR, hltR, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hR hLookR htvrR evU2
    obtain ⟨vOut, h1, evCal, hWrap⟩ := eval_packDigestWordsBody_inv hOut evPack
    obtain ⟨vl, vr, hL1, hR1, evEl, evEr, cal⟩ := evalExpr_call2_inv evCal
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_behind (pfx1 := "l") (pfx2 := "r")
      (fun j hj k hk => by interval_cases j <;> interval_cases k <;> decide) hlenL hlenR evEl
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlenR evEr
    rcases nsL with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenL; done)
    rcases nsR with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenR; done)
    obtain ⟨rfl, wsL, wsR, hdwL, hdwR, rfl, hdig⟩ := hc.blake3_hash_node65 cal
    have hnsLEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hltL x hx) (Nat.min_le_right _ _)) hdwL
    have hnsREq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hltR x hx) (Nat.min_le_right _ _)) hdwR
    obtain ⟨_, htvrOut⟩ := hWrap _ rfl
    rw [hRet]
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))),
      ⟨cL', cR', wsL, wsR, hkL, hkR, by rw [hnsLEq, hnsREq], rfl, hdig⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `blake3.hash_node65` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_blake3_hash_node65_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip lNm rNm : String}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm) (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, IxCC.Fir.run P k g
        [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
         firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
        .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel
          ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_blake3_hash_node65_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hL hR hOut hlr hrFresh hwf hParam hRet)
    (fun _ _ ⟨cL', cR', wsL, wsR, hkL, hkR, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody cL' cR' wsL wsR hkL hkR)
    hRed

/-! ### 2.7 `blake3.hash_proj` (`BytesPrim::blake3_hash_proj`) -/

/-- `ChipSpec` for `blake3.hash_proj` over `BytesPrimContracts`. -/
theorem bytesPrim_blake3_hash_proj_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip tbNm iNm hcNm cNm bNm : String} {rTb rI rHc rC : Rep}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧
        vs = [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
              .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
              firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        let bs := if hasCidx
          then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
          else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bs) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrTb t1 =>
    cases t1 with | @cons _ _ _ _ _ _ htvrI t2 =>
    cases t2 with | @cons _ _ _ _ _ _ htvrHc t3 =>
    cases t3 with | @cons _ _ _ _ _ _ htvrC t4 =>
    cases t4 with | @cons _ _ _ _ wB _ htvrB t5 =>
    cases t5
    have invByte : ∀ {rX : Rep} {vX : IxCC.Fir.Val} {wX : SourceValue F},
        (rX = .w8 ∨ ∃ b0, rX = .nat b0) → TVR P cert (scanFeatures P) h rX vX wX →
        ∃ n : Nat, n < natLimit ∧ vX = .lit (.nat n) ∧ wX = .field (n : F) := by
      intro rX vX wX hR hT
      rcases hR with rfl | ⟨_, rfl⟩
      · obtain ⟨n, hlt, rfl, rfl⟩ := TVR_w8_inv hT; exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
      · obtain ⟨n, _, hlt, rfl, rfl⟩ := TVR_nat_inv hT; exact ⟨n, hlt, rfl, rfl⟩
    obtain ⟨nTb, hnTb, rfl, rfl⟩ := invByte hRepTb htvrTb
    obtain ⟨nI, hnI, rfl, rfl⟩ := invByte hRepI htvrI
    obtain ⟨_, rfl⟩ := hRepHc
    obtain ⟨nHc, _, hnHc, rfl, rfl⟩ := TVR_nat_inv htvrHc
    obtain ⟨nC, hnC, rfl, rfl⟩ := invByte hRepC htvrC
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hTbI, hTbHc, hTbC, hTbB⟩, ⟨hIHc, hIC, hIB⟩, ⟨hHcC, hHcB⟩, hCB, _⟩ := hNodup
    have hplain : isPlainExpr (unpackDigestWordsBody (F := F) dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun eb heb =>
        isPlainExpr_packDigestWordsBody _ _ _ (by simp [isPlainExpr, isPlainList, heb])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    have hLookB : ([(tbNm, (Value.field (nTb : F) : SourceValue F)), (iNm, .field (nI : F)),
        (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == bNm) =
        some (bNm, wB) := by
      simp [beq_false_of_ne hTbB, beq_false_of_ne hIB, beq_false_of_ne hHcB, beq_false_of_ne hCB]
    obtain ⟨c', ns, hk, hlen, hlt, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hIn hLookB htvrB evBody
    obtain ⟨vOut, h1, evCal, hWrap⟩ := eval_packDigestWordsBody_inv hOut evPack
    obtain ⟨v0, v1, v2, v3, v4, _, _, _, _, _, ev0, ev1, ev2, ev3, ev4, cal⟩ :=
      evalExpr_call5_inv evCal
    have hL0 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == tbNm) =
        some (tbNm, .field (nTb : F)) := by
      rw [find?_behind_bp (hFresh tbNm (by simp))]; simp
    have hL1 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == iNm) =
        some (iNm, .field (nI : F)) := by
      rw [find?_behind_bp (hFresh iNm (by simp))]; simp [beq_false_of_ne hTbI]
    have hL2 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == hcNm) =
        some (hcNm, .field (nHc : F)) := by
      rw [find?_behind_bp (hFresh hcNm (by simp))]; simp [beq_false_of_ne hTbHc, beq_false_of_ne hIHc]
    have hL3 : ((((List.range 8).map fun i => s!"_bp_{"b"}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
        [(tbNm, .field (nTb : F)), (iNm, .field (nI : F)),
         (hcNm, .field (nHc : F)), (cNm, .field (nC : F)), (bNm, wB)]).find? (·.1 == cNm) =
        some (cNm, .field (nC : F)) := by
      rw [find?_behind_bp (hFresh cNm (by simp))]
      simp [beq_false_of_ne hTbC, beq_false_of_ne hIC, beq_false_of_ne hHcC]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL0 ev0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL2 ev2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hL3 ev3
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlen ev4
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen; done)
    obtain ⟨rfl, tb, ib, cb, hasCidx, ws, hEqTb, hEqI, hEqC, hEqHc, hdw, rfl, hdig⟩ :=
      hc.blake3_hash_proj cal
    have hTbEq : nTb = tb.toNat :=
      fc.natCast_inj56 hnTb (by have := tb.toNat_lt; unfold natLimit; omega) (Value.field.inj hEqTb)
    have hIEq : nI = ib.toNat :=
      fc.natCast_inj56 hnI (by have := ib.toNat_lt; unfold natLimit; omega) (Value.field.inj hEqI)
    have hCEq : nC = cb.toNat :=
      fc.natCast_inj56 hnC (by have := cb.toNat_lt; unfold natLimit; omega) (Value.field.inj hEqC)
    have hHcEq : nHc = (if hasCidx then 1 else 0) := by
      have hCast : ((if hasCidx then 1 else 0 : Nat) : F) = (if hasCidx then (1 : F) else 0) := by
        cases hasCidx <;> simp
      exact fc.natCast_inj56 hnHc (by cases hasCidx <;> decide)
        (by rw [hCast]; exact Value.field.inj hEqHc)
    have hnsEq := natList_eq_u32Vec_of_digestWordsVal fc rfl
      (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _)) hdw
    obtain ⟨_, htvrOut⟩ := hWrap _ rfl
    rw [hRet]
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel
        (if hasCidx then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
         else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0]))),
      ⟨tb, ib, cb, hasCidx, c', ws, hk, by rw [hTbEq, hIEq, hHcEq, hCEq, hnsEq], rfl, hdig⟩,
      htvrOut⟩

/-- End-to-end `BoundSound` for `blake3.hash_proj` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_blake3_hash_proj_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip tbNm iNm hcNm cNm bNm : String}
    {rTb rI rHc rC : Rep}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn s.world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      ∃ k, IxCC.Fir.run P k g
        [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
         .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
         firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_blake3_hash_proj_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hIn hOut hRepTb hRepI hRepHc hRepC hNodup hFresh hwf hParam hRet)
    (fun _ _ ⟨tb, ib, cb, hasCidx, c', ws, hk, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody tb ib cb hasCidx c' ws hk)
    hRed

/-! ### 2.8 `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`) -/

/-- `ChipSpec` for `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, O(1)). -/
theorem bytesPrim_pack_16bytes_mod_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (_hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16)
    (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
        vs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
          (fun b => IxCC.Fir.Val.lit (.nat b.toNat)) ∧
        v = firQuad4 cOut
          (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
          (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
          (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
          (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    have hplain : isPlainExpr (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))) = true := by
      refine isPlainExpr_wrapQuadBody _ _ _ ?_
      simp only [isPlainExpr]
      exact isPlainList_vars pNames
    obtain ⟨hlenWs, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨q0, q1, q2, q3, h1, evCal, hWrap⟩ := eval_wrapQuadBody_u32_inv hlay evBody
    obtain ⟨wsArgs, hm, evArgs, cal⟩ := evalExpr_call_inv evCal
    have hLookGen : ∀ {ps : List String} {as : List (SourceValue F)},
        ps.Nodup → as.length = ps.length →
        ∀ {k v}, (k, v) ∈ ps.zip as → (ps.zip as).find? (·.1 == k) = some (k, v) := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _ _ hm; cases hm
      | cons a tl ih =>
        intro as hnd hlen k v hm
        cases as with
        | nil => simp at hlen
        | cons x xs =>
          simp only [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hrest
          · simp
          · have hne : a ≠ k := fun he => by subst he; exact hnd.1 (List.of_mem_zip hrest).1
            simp only [List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
            exact ih hnd.2 hlen hrest
    have hLook : ∀ {k v}, (k, v) ∈ pNames.zip ws →
        (pNames.zip ws).find? (·.1 == k) = some (k, v) :=
      fun hm => hLookGen hPND hlenWs hm
    have hEvalVars : ∀ {ps : List String} {as : List (SourceValue F)} {us : List (SourceValue F)}
        {ha hb : Heap F},
        (∀ k v, (k, v) ∈ ps.zip as → (pNames.zip ws).find? (·.1 == k) = some (k, v)) →
        ps.length = as.length →
        EvalArgs world [] (pNames.zip ws) (ps.map .var) ha us hb →
        us = as ∧ hb = ha := by
      intro ps
      induction ps with
      | nil => intro as us ha hb _ hl ea; cases as <;> cases ea <;> simp at hl ⊢
      | cons a tl ih =>
        intro as us ha hb hl hlen ea
        cases as with
        | nil => simp at hlen
        | cons x xs =>
          cases ea with | cons ev0 evr =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hl a x (by simp)) ev0
          obtain ⟨rfl, rfl⟩ := ih (fun k v hm => hl k v (List.mem_cons_of_mem _ hm)) (by simpa using hlen) evr
          exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hEvalVars (fun _ _ hm => hLook hm) hlenWs.symm evArgs
    have hNatOfTVR : ∀ {rIn : Rep} {v0 : IxCC.Fir.Val} {w0 : SourceValue F},
        (rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn) →
        TVR P cert (scanFeatures P) hm rIn v0 w0 →
        ∃ n0 : Nat, n0 < natLimit ∧ v0 = .lit (.nat n0) ∧ w0 = .field (n0 : F) := by
      intro rIn v0 w0 hr ht
      rcases hr with rfl | ⟨_, rfl⟩
      · obtain ⟨n0, hlt, rfl, rfl⟩ := TVR_w8_inv ht; exact ⟨n0, by unfold natLimit; omega, rfl, rfl⟩
      · obtain ⟨n0, _, hlt, rfl, rfl⟩ := TVR_nat_inv ht; exact ⟨n0, hlt, rfl, rfl⟩
    have hNatList : ∀ {rs : List Rep} {vs' : List IxCC.Fir.Val} {ws' : List (SourceValue F)},
        (∀ r ∈ rs, r = .w8 ∨ ∃ bIn, r = .nat bIn) →
        TVRs P cert (scanFeatures P) hm rs vs' ws' →
        ∃ ns : List Nat, ns.length = rs.length ∧ (∀ n ∈ ns, n < natLimit) ∧
          vs' = ns.map (fun n => IxCC.Fir.Val.lit (.nat n)) ∧
          ws' = ns.map (fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
      intro rs vs' ws' hrs hts
      induction hts with
      | nil => exact ⟨[], rfl, (fun _ h => by cases h), rfl, rfl⟩
      | @cons r0 rs0 v0 vs0 w0 ws0 ht htr ih =>
        obtain ⟨n0, hn0, rfl, rfl⟩ := hNatOfTVR (hrs r0 (by simp)) ht
        obtain ⟨ns, hlen, hlt, rfl, rfl⟩ := ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
        exact ⟨n0 :: ns, by simp [hlen], fun n hn => by
          rcases List.mem_cons.mp hn with rfl | hm; exact hn0; exact hlt n hm, rfl, rfl⟩
    obtain ⟨ns, hnsLen, hnsLt, rfl, rfl⟩ := hNatList hRIns htvrs
    rw [hRLen] at hnsLen
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7,
      _ | ⟨n8, _ | ⟨n9, _ | ⟨n10, _ | ⟨n11, _ | ⟨n12, _ | ⟨n13, _ | ⟨n14, _ | ⟨n15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hnsLen; done)
    simp only [List.map] at cal
    obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, hTup⟩ :=
      hc.pack_16bytes_mod cal
    have hEqB : ∀ {n : Nat} {bb : UInt8}, n < natLimit →
        (Value.field (n : F) : SourceValue F) = bv bb → n = bb.toNat := fun {n bb} hn heq =>
      fc.natCast_inj56 hn (by have := bb.toNat_lt; unfold natLimit; omega) (Value.field.inj heq)
    have qn0 := hEqB (hnsLt n0 (by simp)) e0; subst qn0
    have qn1 := hEqB (hnsLt n1 (by simp)) e1; subst qn1
    have qn2 := hEqB (hnsLt n2 (by simp)) e2; subst qn2
    have qn3 := hEqB (hnsLt n3 (by simp)) e3; subst qn3
    have qn4 := hEqB (hnsLt n4 (by simp)) e4; subst qn4
    have qn5 := hEqB (hnsLt n5 (by simp)) e5; subst qn5
    have qn6 := hEqB (hnsLt n6 (by simp)) e6; subst qn6
    have qn7 := hEqB (hnsLt n7 (by simp)) e7; subst qn7
    have qn8 := hEqB (hnsLt n8 (by simp)) e8; subst qn8
    have qn9 := hEqB (hnsLt n9 (by simp)) e9; subst qn9
    have qn10 := hEqB (hnsLt n10 (by simp)) e10; subst qn10
    have qn11 := hEqB (hnsLt n11 (by simp)) e11; subst qn11
    have qn12 := hEqB (hnsLt n12 (by simp)) e12; subst qn12
    have qn13 := hEqB (hnsLt n13 (by simp)) e13; subst qn13
    have qn14 := hEqB (hnsLt n14 (by simp)) e14; subst qn14
    have qn15 := hEqB (hnsLt n15 (by simp)) e15; subst qn15
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hTup
    have hlt4 : ∀ a b c d : UInt8, a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) < 4294967296 := by
      intro a b c d; have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt; omega
    obtain ⟨_, htvrOut⟩ := hWrap _ _ _ _
      (hlt4 b0 b1 b2 b3) (hlt4 b4 b5 b6 b7) (hlt4 b8 b9 b10 b11) (hlt4 b12 b13 b14 b15)
      hq0 hq1 hq2 hq3
    rw [hRet]
    exact ⟨_, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.bytes.pack16_mod` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_pack_16bytes_mod_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip : String} {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16) (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn s.world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8,
      ∃ k, IxCC.Fir.run P k g
        ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
          (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
        .ok (firQuad4 cOut
          (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
          (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
          (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
          (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_pack_16bytes_mod_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay hPLen hPND hRLen hRIns hwf hParam hRet)
    (fun _ _ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
    hRed

/-! ### 2.9 `b2m16.compress64` (`BytesPrim::b2m16_compress64`) -/

private theorem evalExpr_bpArray_skip {world : World F} {locals : Environment F Nat}
    {pfx : String} {ns : List Nat} {pre : Environment F Nat} {h : Heap F} {r : SourceValue F} {h' : Heap F}
    (hPre : ∀ p ∈ pre, ∀ j < 8, p.1 ≠ s!"_bp_{pfx}_{j}")
    (hlen : ns.length = 8)
    (ev : EvalExpr world []
      (pre ++ (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)
      (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)) h r h') :
    r = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ h' = h := by
  have hSkip : ∀ (l : Environment F Nat) (j : Nat) (hj : j < 8) (v : SourceValue F),
      (∀ p ∈ l, p.1 ≠ s!"_bp_{pfx}_{j}") →
      ((l ++ (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals)).find?
        (·.1 == s!"_bp_{pfx}_{j}") =
      ((((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
        (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals).find?
        (·.1 == s!"_bp_{pfx}_{j}") := by
    intro l j hj _ hne
    induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.cons_append, List.find?_cons,
        beq_eq_false_iff_ne.mpr (hne p (by simp))]
      exact ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  have hrange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hrange8] at ev
  dsimp only [List.map] at ev
  cases ev with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8
  have hAt : ∀ (j : Nat) (hj : j < 8),
      (pre ++ (([0, 1, 2, 3, 4, 5, 6, 7].map fun i => s!"_bp_{pfx}_{i}").zip
        ([n0, n1, n2, n3, n4, n5, n6, n7].map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ locals).find?
        (·.1 == s!"_bp_{pfx}_{j}") =
      some (s!"_bp_{pfx}_{j}", .field (([n0, n1, n2, n3, n4, n5, n6, n7][j]'hj : Nat) : F)) := by
    intro j hj
    have h0 := hSkip pre j hj (.field 0) (fun p hp => hPre p hp j hj)
    rw [hrange8] at h0
    rw [h0]
    interval_cases j <;> simp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 0 (by decide)) d0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 1 (by decide)) d1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 2 (by decide)) d2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 3 (by decide)) d3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 4 (by decide)) d4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 5 (by decide)) d5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 6 (by decide)) d6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hAt 7 (by decide)) d7
  exact ⟨rfl, rfl⟩

/-- `ChipSpec` for `b2m16.compress64` (`BytesPrim::b2m16_compress64`, O(1)). -/
theorem bytesPrim_b2m16_compress64_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hc : BytesPrimContracts world)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
          (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
        cHL'.key = cHL.key ∧ cHH'.key = cHH.key ∧
        cM0'.key = cM0.key ∧ cM1'.key = cM1.key ∧ cM2'.key = cM2.key ∧ cM3'.key = cM3.key ∧
        tLoN < natLimit ∧ tHiN < natLimit ∧ isLastN < natLimit ∧
        vs = [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
             , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
             , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
             , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
             , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
             , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
             , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] ∧
        v = firAddr64 cOut cLo cHi
          (Cryptix.CertiBlake2b.compress
            (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
            (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))) where
  chip_spec := by
    intro fd hfun vs wsVal h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ wHL _ htvrHL t1 =>
    cases t1 with | @cons _ _ _ _ wHH _ htvrHH t2 =>
    cases t2 with | @cons _ _ _ _ wM0 _ htvrM0 t3 =>
    cases t3 with | @cons _ _ _ _ wM1 _ htvrM1 t4 =>
    cases t4 with | @cons _ _ _ _ wM2 _ htvrM2 t5 =>
    cases t5 with | @cons _ _ _ _ wM3 _ htvrM3 t6 =>
    cases t6 with | @cons _ _ _ _ wTL _ htvrTL t7 =>
    cases t7 with | @cons _ _ _ _ wTH _ htvrTH t8 =>
    cases t8 with | @cons _ _ _ _ wIL _ htvrIL t9 =>
    cases t9
    obtain ⟨_, rfl⟩ := hRepTL; obtain ⟨tLo0, _, htLo0Lt, rfl, rfl⟩ := TVR_nat_inv htvrTL
    obtain ⟨_, rfl⟩ := hRepTH; obtain ⟨tHi0, _, htHi0Lt, rfl, rfl⟩ := TVR_nat_inv htvrTH
    obtain ⟨_, rfl⟩ := hRepIL; obtain ⟨isLast0, _, hisLast0Lt, rfl, rfl⟩ := TVR_nat_inv htvrIL
    have hplain : isPlainExpr
        (unpackDigestWordsBody (F := F) dHL (ctorNameOf idxHL cHL.key)
          (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
         unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
          (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
         unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
          (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
         unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
          (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
         unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
          (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
         unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
          (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
         packAddr64Body dOut (ctorNameOf idxOut cOut.key)
          (dataIsPtr P cert (scanFeatures P) dOut)
          dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
          dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
          (.call "BytesPrim::b2m16_compress64" (some [])
            [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])) = true :=
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h0 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h1 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h2 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h3 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h4 =>
      isPlainExpr_unpackDigestWordsBody _ _ _ _ rfl fun _ h5 =>
      isPlainExpr_packAddr64Body _ _ _ _ _ _ _ _ _
        (by simp [isPlainExpr, isPlainList, h0, h1, h2, h3, h4, h5])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    let baseLoc : Environment F Nat :=
      [(hlNm, wHL), (hhNm, wHH), (m0Nm, wM0), (m1Nm, wM1), (m2Nm, wM2), (m3Nm, wM3),
       (tlNm, .field (tLo0 : F)), (thNm, .field (tHi0 : F)), (ilNm, .field (isLast0 : F))]
    have hBaseFind : ∀ k v, (k, v) ∈ baseLoc → baseLoc.find? (·.1 == k) = some (k, v) := by
      have hnd := hNodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      intro k v hm
      simp only [baseLoc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [baseLoc, beq_eq_false_iff_ne.mpr, hnd]
    obtain ⟨cHL', nsHL, hkHL, hlenHL, hltHL, rfl, ev1⟩ :=
      eval_unpackDigestWordsBody_inv hHL (hBaseFind hlNm wHL (by simp [baseLoc])) htvrHL evBody
    obtain ⟨cHH', nsHH, hkHH, hlenHH, hltHH, rfl, ev2⟩ :=
      eval_unpackDigestWordsBody_inv hHH
        (by rw [find?_behind_bp (hFresh hhNm (by simp) "hl" (by simp))]; exact hBaseFind hhNm wHH (by simp [baseLoc]))
        htvrHH ev1
    obtain ⟨cM0', nsM0, hkM0, hlenM0, hltM0, rfl, ev3⟩ :=
      eval_unpackDigestWordsBody_inv hM0
        (by rw [find?_behind_bp (hFresh m0Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m0Nm (by simp) "hl" (by simp))]; exact hBaseFind m0Nm wM0 (by simp [baseLoc]))
        htvrM0 ev2
    obtain ⟨cM1', nsM1, hkM1, hlenM1, hltM1, rfl, ev4⟩ :=
      eval_unpackDigestWordsBody_inv hM1
        (by rw [find?_behind_bp (hFresh m1Nm (by simp) "m0" (by simp)),
                find?_behind_bp (hFresh m1Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m1Nm (by simp) "hl" (by simp))]; exact hBaseFind m1Nm wM1 (by simp [baseLoc]))
        htvrM1 ev3
    obtain ⟨cM2', nsM2, hkM2, hlenM2, hltM2, rfl, ev5⟩ :=
      eval_unpackDigestWordsBody_inv hM2
        (by rw [find?_behind_bp (hFresh m2Nm (by simp) "m1" (by simp)),
                find?_behind_bp (hFresh m2Nm (by simp) "m0" (by simp)),
                find?_behind_bp (hFresh m2Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m2Nm (by simp) "hl" (by simp))]; exact hBaseFind m2Nm wM2 (by simp [baseLoc]))
        htvrM2 ev4
    obtain ⟨cM3', nsM3, hkM3, hlenM3, hltM3, rfl, evPack⟩ :=
      eval_unpackDigestWordsBody_inv hM3
        (by rw [find?_behind_bp (hFresh m3Nm (by simp) "m2" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "m1" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "m0" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "hh" (by simp)),
                find?_behind_bp (hFresh m3Nm (by simp) "hl" (by simp))]; exact hBaseFind m3Nm wM3 (by simp [baseLoc]))
        htvrM3 ev5
    obtain ⟨vLo, vHi, h1, evCal, hWrap⟩ := eval_packAddr64Body_inv hOut evPack
    obtain ⟨vsCall, hm, evArgs, cal⟩ := evalExpr_call_inv evCal
    cases evArgs with | cons a0 r1 =>
    cases r1 with | cons a1 r2 =>
    cases r2 with | cons a2 r3 =>
    cases r3 with | cons a3 r4 =>
    cases r4 with | cons a4 r5 =>
    cases r5 with | cons a5 r6 =>
    cases r6 with | cons a6 r7 =>
    cases r7 with | cons a7 r8 =>
    cases r8 with | cons a8 r9 =>
    cases r9
    have hPreMem : ∀ {pfx1 pfx2 : String} {xs : List (SourceValue F)},
        (∀ i < 8, ∀ j < 8, s!"_bp_{pfx1}_{i}" ≠ s!"_bp_{pfx2}_{j}") →
        ∀ p ∈ (((List.range 8).map fun i => s!"_bp_{pfx1}_{i}").zip xs),
        ∀ j < 8, p.1 ≠ s!"_bp_{pfx2}_{j}" := by
      intro pfx1 pfx2 xs hne p hp j hj
      have h1 := (List.of_mem_zip hp).1
      simp only [List.mem_map, List.mem_range] at h1
      obtain ⟨i, hi, heq⟩ := h1
      rw [← heq]; exact hne i hi j hj
    have hPfxNe : ∀ p1 p2 : String,
        p1 ∈ ["hl", "hh", "m0", "m1", "m2", "m3"] →
        p2 ∈ ["hl", "hh", "m0", "m1", "m2", "m3"] → p1 ≠ p2 →
        ∀ i < 8, ∀ j < 8, s!"_bp_{p1}_{i}" ≠ s!"_bp_{p2}_{j}" := by
      intro p1 p2 hp1 hp2 hne i hi j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hne) <;>
        interval_cases i <;> interval_cases j <;> decide
    have hEvalBP : ∀ {pre : Environment F Nat} {pfx : String} {ns : List Nat} {tail : Environment F Nat}
        {hA hB : Heap F} {res : SourceValue F},
        (∀ p ∈ pre, ∀ j < 8, p.1 ≠ s!"_bp_{pfx}_{j}") →
        ns.length = 8 →
        EvalExpr world []
          (pre ++ (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").zip
            (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ tail)
          (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var)) hA res hB →
        res = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) ∧ hB = hA :=
      fun hp hl de => evalExpr_bpArray_skip hp hl de
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "hl") (ns := nsHL) (tail := baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with ((((h | h) | h) | h) | h)
              · exact hPreMem (hPfxNe "m3" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m1" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m0" "hl" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "hh" "hl" (by simp) (by simp) (by decide)) p h j hj)
          hlenHL (by simpa only [List.append_assoc] using a0))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "hh") (ns := nsHH) (tail := (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with (((h | h) | h) | h)
              · exact hPreMem (hPfxNe "m3" "hh" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "hh" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m1" "hh" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m0" "hh" (by simp) (by simp) (by decide)) p h j hj)
          hlenHH (by simpa only [List.append_assoc] using a1))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "m0") (ns := nsM0)
          (tail := (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with ((h | h) | h)
              · exact hPreMem (hPfxNe "m3" "m0" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "m0" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m1" "m0" (by simp) (by simp) (by decide)) p h j hj)
          hlenM0 (by simpa only [List.append_assoc] using a2))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre :=
          ((((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
           (((List.range 8).map fun i => s!"_bp_{"m2"}_{i}").zip (nsM2.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)))))
          (pfx := "m1") (ns := nsM1)
          (tail := (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj
              simp only [List.mem_append] at hp
              rcases hp with h | h
              · exact hPreMem (hPfxNe "m3" "m1" (by simp) (by simp) (by decide)) p h j hj
              · exact hPreMem (hPfxNe "m2" "m1" (by simp) (by simp) (by decide)) p h j hj)
          hlenM1 (by simpa only [List.append_assoc] using a3))
    obtain ⟨rfl, rfl⟩ := by
      simpa only [List.append_assoc] using
        (hEvalBP (pre := (((List.range 8).map fun i => s!"_bp_{"m3"}_{i}").zip (nsM3.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))))
          (pfx := "m2") (ns := nsM2)
          (tail := (((List.range 8).map fun i => s!"_bp_{"m1"}_{i}").zip (nsM1.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"m0"}_{i}").zip (nsM0.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hh"}_{i}").zip (nsHH.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++
                   (((List.range 8).map fun i => s!"_bp_{"hl"}_{i}").zip (nsHL.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))) ++ baseLoc)
          (by intro p hp j hj; exact hPreMem (hPfxNe "m3" "m2" (by simp) (by simp) (by decide)) p hp j hj)
          hlenM2 (by simpa only [List.append_assoc] using a4))
    obtain ⟨rfl, rfl⟩ := evalExpr_bpArray_front hlenM3 a5
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
      (by rw [find?_behind_bp (hFresh tlNm (by simp) "m3" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "m2" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "m1" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "m0" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "hh" (by simp)),
              find?_behind_bp (hFresh tlNm (by simp) "hl" (by simp))]
          exact hBaseFind tlNm (.field (tLo0 : F)) (by simp [baseLoc])) a6
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
      (by rw [find?_behind_bp (hFresh thNm (by simp) "m3" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "m2" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "m1" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "m0" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "hh" (by simp)),
              find?_behind_bp (hFresh thNm (by simp) "hl" (by simp))]
          exact hBaseFind thNm (.field (tHi0 : F)) (by simp [baseLoc])) a7
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
      (by rw [find?_behind_bp (hFresh ilNm (by simp) "m3" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "m2" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "m1" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "m0" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "hh" (by simp)),
              find?_behind_bp (hFresh ilNm (by simp) "hl" (by simp))]
          exact hBaseFind ilNm (.field (isLast0 : F)) (by simp [baseLoc])) a8
    rcases nsHL with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenHL; done)
    rcases nsHH with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenHH; done)
    rcases nsM0 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM0; done)
    rcases nsM1 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM1; done)
    rcases nsM2 with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM2; done)
    rcases nsM3 with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlenM3; done)
    obtain ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
      hdwHL, hdwHH, hdwM0, hdwM1, hdwM2, hdwM3, htLoEq, htHiEq, hTupOut⟩ := hc.b2m16_compress64 cal
    have hnsHL := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltHL x hx) (Nat.min_le_right _ _)) hdwHL
    have hnsHH := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltHH x hx) (Nat.min_le_right _ _)) hdwHH
    have hnsM0 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM0 x hx) (Nat.min_le_right _ _)) hdwM0
    have hnsM1 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM1 x hx) (Nat.min_le_right _ _)) hdwM1
    have hnsM2 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM2 x hx) (Nat.min_le_right _ _)) hdwM2
    have hnsM3 := natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hltM3 x hx) (Nat.min_le_right _ _)) hdwM3
    have htLoSame : tLo0 = tLoN := fc.natCast_inj56 htLo0Lt htLoLt (Value.field.inj htLoEq)
    have htHiSame : tHi0 = tHiN := fc.natCast_inj56 htHi0Lt htHiLt (Value.field.inj htHiEq)
    subst htLoSame; subst htHiSame
    have hIsLastDec : decide ((isLast0 : F) ≠ 0) = decide (isLast0 ≠ 0) := by
      by_cases h0 : isLast0 = 0
      · subst h0; simp
      · have hf0 : (isLast0 : F) ≠ 0 := fun hEq =>
          h0 (fc.natCast_inj56 hisLast0Lt (by unfold natLimit; omega) (by simpa using hEq))
        simp [h0, hf0]
    rw [hIsLastDec] at hTupOut
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupOut
    obtain ⟨hvLoEq, hvHiEq⟩ := hTupOut
    obtain ⟨_, htvrOut⟩ := hWrap _ hvLoEq hvHiEq
    rw [hRet]
    exact ⟨_, ⟨cHL', cHH', cM0', cM1', cM2', cM3', hLo, hHi, m0, m1, m2, m3, tLo0, tHi0, isLast0,
      hkHL, hkHH, hkM0, hkM1, hkM2, hkM3, htLo0Lt, htHi0Lt, hisLast0Lt,
      by rw [hnsHL, hnsHH, hnsM0, hnsM1, hnsM2, hnsM3], rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `b2m16.compress64` directly from `checkBytesPrimWorld`. -/
theorem bytesPrim_b2m16_compress64_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId}
    {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn s.world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
        (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
      cHL'.key = cHL.key → cHH'.key = cHH.key →
      cM0'.key = cM0.key → cM1'.key = cM1.key → cM2'.key = cM2.key → cM3'.key = cM3.key →
      tLoN < natLimit → tHiN < natLimit → isLastN < natLimit →
      ∃ k, IxCC.Fir.run P k g
        [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
        , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
        , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
        , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
        , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
        , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
        , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] =
        .ok (firAddr64 cOut cLo cHi
          (Cryptix.CertiBlake2b.compress
            (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
            (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (bytesPrim_b2m16_compress64_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hHL hHH hM0 hM1 hM2 hM3 hOut hRepTL hRepTH hRepIL hNodup hFresh hwf hParam hRet)
    (fun _ _ ⟨cHL', cHH', cM0', cM1', cM2', cM3', hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, isLastN,
      hkHL, hkHH, hkM0, hkM1, hkM2, hkM3, htLo, htHi, hisLast, hvs, hv⟩ => by
      subst hvs; subst hv
      exact hBody cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
        hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast)
    hRed

end BytesPrimInstantiation


/-! ## Section 3: `CodecPrim` `ChipSpec` & `BoundSound` (All 10 `CodecPrimOp`s) -/

section CodecPrimInstantiation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.1 `ParseTagNLayout` and Shared `read_tag0` / `read_tag2` / `read_tag4` / `read_u64_le` Engine -/

/-- Shape layout for a 1-constructor `ParseTagN` / `ParseU64` result struct
(`(ok, lo, hi, rest)` when `hasFlag = false`, or `(ok, flag, lo, hi, rest)` when `hasFlag = true`),
supporting both `splitTagToU32 = true` (`(lo32, hi32)`) and `splitTagToU32 = false` (`(lo56, hi8)`). -/
structure ParseTagNLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (hasFlag splitTagToU32 : Bool) (rOk : Rep) (bNum : Nat) (rRest : Rep) where
  D : DataDecl CtorKey
  fl : List Shape
  okL : BoolOutLayout P cert rOk
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hctor : (cOut.key, fl) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = if hasFlag then 5 else 4
  hRestNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hbNum : (if splitTagToU32 then U32.base else natLimit) ≤ bNum
  hFieldReps :
    if hasFlag then
      ∃ sOk sFl sLo sHi sRest, fl = [sOk, sFl, sLo, sHi, sRest] ∧
        repOf P cert (scanFeatures P) sOk = rOk ∧
        repOf P cert (scanFeatures P) sFl = .nat bNum ∧
        repOf P cert (scanFeatures P) sLo = .nat bNum ∧
        repOf P cert (scanFeatures P) sHi = .nat bNum ∧
        repOf P cert (scanFeatures P) sRest = rRest
    else
      ∃ sOk sLo sHi sRest, fl = [sOk, sLo, sHi, sRest] ∧
        repOf P cert (scanFeatures P) sOk = rOk ∧
        repOf P cert (scanFeatures P) sLo = .nat bNum ∧
        repOf P cert (scanFeatures P) sHi = .nat bNum ∧
        repOf P cert (scanFeatures P) sRest = rRest

/-- Numeric `(lo, hi)` limbs emitted by `ParseTagNLayout` for a 64-bit value `v`. -/
def tagLimbs (splitTagToU32 : Bool) (v : Nat) : Nat × Nat :=
  if splitTagToU32 then (v % 4294967296, v / 4294967296) else split56 v

/-- Canonical `Fir.Val` for a `ParseTagNLayout` result. -/
def ParseTagNLayout.firVal {P : Program} {cert : ShapeCert} {world : World F}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest)
    (ok : Bool) (flag v : Nat) (restBs : List UInt8) : IxCC.Fir.Val :=
  let (lo, hi) := if ok then tagLimbs splitTagToU32 v else (0, 0)
  if hasFlag then
    .ctor cOut [L.okL.firBool ok, .lit (.nat (if ok then flag else 0)),
      .lit (.nat lo), .lit (.nat hi), sOut.firOut restBs]
  else
    .ctor cOut [L.okL.firBool ok, .lit (.nat lo), .lit (.nat hi), sOut.firOut restBs]

/-- Post-call wrapper matching `CodecPrimLink.codecPrimAdaptedBody` for 4-tuple & 5-tuple tag readers. -/
def mkTagResultBody {P : Program} {cert : ShapeCert} {world : World F}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest)
    (hasFlagInput : Bool) : Aiur.Generic.Expr F :=
  let mkOut (loVar hiVar : String) : Aiur.Generic.Expr F :=
    .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
    .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
    if hasFlag then
      if hasFlagInput then
        .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
      else
        .letValue (.bind "_c_fl0") (.literal (0 : F)) <|
        .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
    else
      .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
        [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]
  if splitTagToU32 then
    .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
      (.call "IxCodec::split_56_8_to_32_32" (some []) [.var "_c_lo", .var "_c_hi"])
      (mkOut "_c_lo32" "_c_hi32")
  else mkOut "_c_lo" "_c_hi"

theorem isPlainExpr_mkTagResultBody {P : Program} {cert : ShapeCert} {world : World F}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest) (hasFlagInput : Bool) :
    isPlainExpr (mkTagResultBody L sOut hasFlagInput) = true := by
  unfold mkTagResultBody
  have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
  have hRest := sOut.isPlain_wrap (.var "_c_rest") rfl
  cases splitTagToU32 <;> cases hasFlag <;> cases hasFlagInput <;>
    simp [isPlainExpr, isPlainList, hOk, hRest]

/-- Shared soundness proof for `mkTagResultBody` covering all 4 tag/u64 readers,
both `splitTagToU32` settings, and both `hasFlag` arities. -/
private theorem eval_mkTagResultBody_sound {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (sOut : StreamOutBridge P cert world rRest)
    {hasFlagInput : Bool} {locals : Environment F Nat}
    {ok : Bool} {flag v : Nat} {restBs : List UInt8} {restPtr r : SourceValue F} {h h' : Heap F}
    (hFlagZero : hasFlagInput = false → flag = 0)
    (hFlagLt : flag < 16) (hvLt : v < u64Limit)
    (hLookOk : locals.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)))
    (hLookFl : hasFlagInput = true →
      locals.find? (·.1 == "_c_flag") = some ("_c_flag", .field ((if ok then flag else 0 : Nat) : F)))
    (hLookLo : locals.find? (·.1 == "_c_lo") =
      some ("_c_lo", .field ((if ok then (split56 v).1 else 0 : Nat) : F)))
    (hLookHi : locals.find? (·.1 == "_c_hi") =
      some ("_c_hi", .field ((if ok then (split56 v).2 else 0 : Nat) : F)))
    (hLookRest : locals.find? (·.1 == "_c_rest") = some ("_c_rest", restPtr))
    (hRestStr : ByteStreamRel h restBs restPtr)
    (ev : EvalExpr world [] locals (mkTagResultBody L sOut hasFlagInput) h r h') :
    Heap.Extends h h' ∧
    TVR P cert (scanFeatures P) h' (.data dOut) (L.firVal sOut ok flag v restBs) r := by
  let loN := if ok then (tagLimbs splitTagToU32 v).1 else 0
  let hiN := if ok then (tagLimbs splitTagToU32 v).2 else 0
  let flN := if ok then flag else 0
  have hFlLt : flN < min bNum natLimit := by
    have hbn := L.hbNum
    have h32 : 16 < U32.base := by decide
    have h56 : 16 < natLimit := by decide
    cases splitTagToU32 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbn <;>
      cases ok <;> simp only [flN, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hLoLt : loN < min bNum natLimit := by
    have hbn := L.hbNum
    have hsp := split56_to_u32_pair hvLt
    have h32 : U32.base < natLimit := by decide
    cases splitTagToU32 with
    | true =>
      simp only [↓reduceIte] at hbn
      cases ok with
      | false => simp only [loN, Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        simp only [loN, tagLimbs, ↓reduceIte]
        have hm : v % 4294967296 < U32.base := by unfold U32.base; exact Nat.mod_lt _ (by decide)
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbn
      cases ok with
      | false => simp only [loN, Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      | true =>
        simp only [loN, tagLimbs, Bool.false_eq_true, ↓reduceIte]
        have := hsp.1; omega
  have hHiLt : hiN < min bNum natLimit := by
    have hbn := L.hbNum
    have hsp := split56_to_u32_pair hvLt
    have h32 : U32.base < natLimit := by decide
    cases splitTagToU32 with
    | true =>
      simp only [↓reduceIte] at hbn
      cases ok with
      | false => simp only [hiN, Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        simp only [hiN, tagLimbs, ↓reduceIte]
        have hd : v / 4294967296 < U32.base := by unfold u64Limit U32.base at *; omega
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbn
      cases ok with
      | false => simp only [hiN, Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      | true =>
        simp only [hiN, tagLimbs, Bool.false_eq_true, ↓reduceIte]
        have := hsp.2.1; unfold natLimit at *; omega
  -- Helper proving the inner `mkOut` block once `(loVar, loN)` and `(hiVar, hiN)` are in `env`.
  have hMkOut : ∀ (env : Environment F Nat) (loVar hiVar : String),
      loVar ≠ "_c_ok_b" → loVar ≠ "_c_rest_w" → loVar ≠ "_c_fl0" →
      hiVar ≠ "_c_ok_b" → hiVar ≠ "_c_rest_w" → hiVar ≠ "_c_fl0" →
      env.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)) →
      (hasFlagInput = true → env.find? (·.1 == "_c_flag") = some ("_c_flag", .field (flN : F))) →
      env.find? (·.1 == loVar) = some (loVar, .field (loN : F)) →
      env.find? (·.1 == hiVar) = some (hiVar, .field (hiN : F)) →
      env.find? (·.1 == "_c_rest") = some ("_c_rest", restPtr) →
      EvalExpr world [] env
        (.letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
         .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
         if hasFlag then
           if hasFlagInput then
             .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
               [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
           else
             .letValue (.bind "_c_fl0") (.literal (0 : F)) <|
             .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
               [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
         else
           .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
             [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) h r h' →
      Heap.Extends h h' ∧
      TVR P cert (scanFeatures P) h' (.data dOut) (L.firVal sOut ok flag v restBs) r := by
    intro env loVar hiVar hLo1 hLo2 hLo3 hHi1 hHi2 hHi3 hEOk hEFl hELo hEHi hERest evOut
    obtain ⟨wOk, h1, evOk, evLetRest⟩ := evalExpr_let_bind_inv evOut
    obtain ⟨vOk1, hOk1, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hEOk evVarOk
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨wRest, h2, evRest, evBodyC⟩ := evalExpr_let_bind_inv evLetRest
    obtain ⟨sPtr, hR1, evVarRest, hWrapRest⟩ := sOut.eval_wrap _ _ evRest
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change env.find? _ = _; exact hERest) evVarRest
    obtain ⟨extRest, htvrRest⟩ := hWrapRest restBs hRestStr
    have htvrOk' := htvrOk.extend extRest
    have hFr := L.hFieldReps
    have hAr := L.arityEq
    cases hasFlag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at evBodyC hFr hAr
      obtain ⟨sOk, sLo, sHi, sRest, hflEq, rOkEq, rLoEq, rHiEq, rRestEq⟩ := hFr
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evBodyC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2 with | cons a3 t3 =>
      cases t3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
        (by simp [beq_false_of_ne hLo2.symm, beq_false_of_ne hLo1.symm, hELo]; rfl) a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
        (by simp [beq_false_of_ne hHi2.symm, beq_false_of_ne hHi1.symm, hEHi]; rfl) a2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a3
      have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut L.fl
          [L.okL.firBool ok, .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs]
          [wOk, .field (loN : F), .field (hiN : F), wRest] := by
        rw [hflEq]
        exact .consInline (by rw [rOkEq]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [rOkEq]; exact htvrOk') <|
          .consInline (by rw [rLoEq]; rfl) (by rw [rLoEq]; exact .nat hLoLt) <|
          .consInline (by rw [rHiEq]; rfl) (by rw [rHiEq]; exact .nat hHiLt) <|
          .consInline (by rw [rRestEq]; exact L.hRestNoPtr) (by rw [rRestEq]; exact htvrRest) .nil
      have htvr : TVR P cert (scanFeatures P) h2 (.data dOut)
          (.ctor cOut [L.okL.firBool ok, .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs])
          (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
            [wOk, .field (loN : F), .field (hiN : F), wRest]) :=
        .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
          (by simp [hAr]) (by simp [hflEq, hAr]) hFields
      exact ⟨extRest, by cases ok <;> simpa [ParseTagNLayout.firVal, loN, hiN] using htvr⟩
    | true =>
      simp only [↓reduceIte] at evBodyC hFr hAr
      obtain ⟨sOk, sFl, sLo, sHi, sRest, hflEq, rOkEq, rFlEq, rLoEq, rHiEq, rRestEq⟩ := hFr
      have hMake5 : ∀ (wFl : SourceValue F), wFl = .field (flN : F) →
          TVR P cert (scanFeatures P) h2 (.data dOut)
            (L.firVal sOut ok flag v restBs)
            (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
              [wOk, wFl, .field (loN : F), .field (hiN : F), wRest]) := by
        intro wFl hwFl
        subst hwFl
        have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut L.fl
            [L.okL.firBool ok, .lit (.nat flN), .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs]
            [wOk, .field (flN : F), .field (loN : F), .field (hiN : F), wRest] := by
          rw [hflEq]
          exact .consInline (by rw [rOkEq]; exact L.okL.dataFieldNeedsPtr_false dOut)
            (by rw [rOkEq]; exact htvrOk') <|
            .consInline (by rw [rFlEq]; rfl) (by rw [rFlEq]; exact .nat hFlLt) <|
            .consInline (by rw [rLoEq]; rfl) (by rw [rLoEq]; exact .nat hLoLt) <|
            .consInline (by rw [rHiEq]; rfl) (by rw [rHiEq]; exact .nat hHiLt) <|
            .consInline (by rw [rRestEq]; exact L.hRestNoPtr) (by rw [rRestEq]; exact htvrRest) .nil
        have htvr : TVR P cert (scanFeatures P) h2 (.data dOut)
            (.ctor cOut [L.okL.firBool ok, .lit (.nat flN), .lit (.nat loN), .lit (.nat hiN), sOut.firOut restBs])
            (.construct (dataQName dOut) (ctorNameOf idx cOut.key)
              [wOk, .field (flN : F), .field (loN : F), .field (hiN : F), wRest]) :=
          .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
            (by simp [hAr]) (by simp [hflEq, hAr]) hFields
        cases ok <;> simpa [ParseTagNLayout.firVal, flN, loN, hiN] using htvr
      cases hasFlagInput with
      | true =>
        simp only [↓reduceIte] at evBodyC
        obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evBodyC
        cases hargs with | cons a0 t0 =>
        cases t0 with | cons a1 t1 =>
        cases t1 with | cons a2 t2 =>
        cases t2 with | cons a3 t3 =>
        cases t3 with | cons a4 t4 =>
        cases t4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change env.find? _ = _; exact hEFl rfl) a1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hLo2.symm, beq_false_of_ne hLo1.symm, hELo]; rfl) a2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hHi2.symm, beq_false_of_ne hHi1.symm, hEHi]; rfl) a3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a4
        exact ⟨extRest, hMake5 _ rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at evBodyC
        have hfl0 : flN = 0 := by simp [flN, hFlagZero rfl]
        obtain ⟨wFl0, h3, evLit, evC⟩ := evalExpr_let_bind_inv evBodyC
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit
        obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
        cases hargs with | cons a0 t0 =>
        cases t0 with | cons a1 t1 =>
        cases t1 with | cons a2 t2 =>
        cases t2 with | cons a3 t3 =>
        cases t3 with | cons a4 t4 =>
        cases t4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hLo3.symm, beq_false_of_ne hLo2.symm,
            beq_false_of_ne hLo1.symm, hELo]; rfl) a2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
          (by simp [beq_false_of_ne hHi3.symm, beq_false_of_ne hHi2.symm,
            beq_false_of_ne hHi1.symm, hEHi]; rfl) a3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a4
        exact ⟨extRest, hMake5 _ (by simp [hfl0])⟩
  -- Dispatch on `splitTagToU32`
  unfold mkTagResultBody at ev
  cases splitTagToU32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ev
    exact hMkOut locals "_c_lo" "_c_hi" (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hLookOk hLookFl hLookLo hLookHi hLookRest ev
  | true =>
    simp only [↓reduceIte] at ev
    obtain ⟨vLo32, vHi32, hSplit, evSplit, evOut⟩ := evalExpr_let_tuple2_inv ev
    obtain ⟨a0, a1, _, _, evA0, evA1, calSplit⟩ := evalExpr_call2_inv evSplit
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookLo evA0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookHi evA1
    obtain ⟨rfl, lo56, hi8, hlo56, hhi8, heqLo, heqHi, hTup⟩ := hc.split_56_8_to_32_32 _ _ _ _ _ calSplit
    have hsp := split56_to_u32_pair hvLt
    have hLoInLt : (if ok then (split56 v).1 else 0) < natLimit := by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      · simpa using hsp.1
    have hHiInLt : (if ok then (split56 v).2 else 0) < natLimit := by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold natLimit; omega
      · have := hsp.2.1; simp only [↓reduceIte]; unfold natLimit; omega
    have hLoId : lo56 = if ok then (split56 v).1 else 0 :=
      (fc.natCast_inj56 hLoInLt hlo56 (Value.field.inj heqLo)).symm
    have hHiId : hi8 = if ok then (split56 v).2 else 0 :=
      (fc.natCast_inj56 hHiInLt (by unfold natLimit; omega) (Value.field.inj heqHi)).symm
    have hSum : lo56 + natLimit * hi8 = if ok then v else 0 := by
      rw [hLoId, hHiId]
      cases ok
      · simp
      · simpa using hsp.2.2.1
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨rfl, rfl⟩ := hTup
    have hLo32Eq : ((lo56 + natLimit * hi8) % 4294967296) = loN := by
      rw [hSum]; cases ok <;> simp [loN, tagLimbs]
    have hHi32Eq : ((lo56 + natLimit * hi8) / 4294967296) = hiN := by
      rw [hSum]; cases ok <;> simp [hiN, tagLimbs]
    rw [hLo32Eq, hHi32Eq] at evOut
    exact hMkOut
      (("_c_lo32", .field (loN : F)) :: ("_c_hi32", .field (hiN : F)) :: locals)
      "_c_lo32" "_c_hi32" (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by change locals.find? _ = _; exact hLookOk)
      (fun h => by change locals.find? _ = _; exact hLookFl h)
      rfl rfl
      (by change locals.find? _ = _; exact hLookRest) evOut

/-! ### 3.2 `ixvm.codec.read_tag0` (`IxCodec::read_tag0`) -/

/-- `ChipSpec` for `ixvm.codec.read_tag0` (works for both `Bytes::Stream` and `DataByteList`,
and both `splitTagToU32 = true` and `false`). -/
theorem codecPrim_read_tag0_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeTagN0 bs with
            | some (val, restBs) => L.firVal sOut true 0 val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple4_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calTag⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_tag0 bs sPtr h0 _ h1 hStr calTag
    rw [hRet]
    cases hD : decodeTagN0 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun _ => rfl) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := 0)
        (v := val) (fun _ => rfl) (by decide) hvLt
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true 0 val restBs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_tag0` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_tag0_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.3 `ixvm.codec.read_tag2` (`IxCodec::read_tag2`) -/

/-- `ChipSpec` for `ixvm.codec.read_tag2`. -/
theorem codecPrim_read_tag2_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeTagN2 bs with
            | some (fl, val, restBs) => L.firVal sOut true fl val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vFl, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple5_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calTag⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_tag2 bs sPtr h0 _ h1 hStr calTag
    rw [hRet]
    cases hD : decodeTagN2 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun h => by cases h) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨fl, val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hFlLt, hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := fl)
        (v := val) (fun h => by cases h) (by omega) hvLt
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true fl val restBs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_tag2` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_tag2_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_tag2_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.4 `ixvm.codec.read_tag4` (`IxCodec::read_tag4`) -/

/-- `ChipSpec` for `ixvm.codec.read_tag4`. -/
theorem codecPrim_read_tag4_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeTagN4 bs with
            | some (fl, val, restBs) => L.firVal sOut true fl val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vFl, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple5_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calTag⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_tag4 bs sPtr h0 _ h1 hStr calTag
    rw [hRet]
    cases hD : decodeTagN4 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun h => by cases h) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨fl, val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hFlLt, hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := fl)
        (v := val) (fun h => by cases h) hFlLt hvLt
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true fl val restBs, ⟨v0, bs, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_tag4` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_tag4_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.5 `ixvm.codec.read_u64_le` (`IxCodec::read_u64_le`) -/

/-- `ChipSpec` for `ixvm.codec.read_u64_le`. -/
theorem codecPrim_read_u64_le_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        v = match decodeU64LE n bs with
            | some (val, restBs) => L.firVal sOut true 0 val restBs
            | none => L.firVal sOut false 0 0 bs) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
    cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)) = true := by
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, isPlainExpr_mkTagResultBody]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vLo, vHi, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple4_inv evBody
    obtain ⟨vn, sPtr, hN1, hS1, evN, evUnwrap, calU64⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
      (by simp [beq_false_of_ne hns]) htvrS evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_u64_le n bs sPtr hS1 _ h1 hnLt hStr calU64
    rw [hRet]
    cases hD : decodeU64LE n bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hDec
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := false) (flag := 0)
        (v := 0) (fun _ => rfl) (by decide) (by unfold u64Limit; omega)
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hStr evPost
      exact ⟨L.firVal sOut false 0 0 bs, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩, htvrOut⟩
    | some p =>
      rcases p with ⟨val, restBs⟩
      rw [hD] at hDec
      obtain ⟨hvLt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hTup
      obtain ⟨_, htvrOut⟩ := eval_mkTagResultBody_sound fc hc L sOut (ok := true) (flag := 0)
        (v := val) (fun _ => rfl) (by decide) hvLt
        (by simp) (fun h => by cases h) (by simp) (by simp) (by simp) hRestStr evPost
      exact ⟨L.firVal sOut true 0 val restBs, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_u64_le` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_u64_le_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match decodeU64LE n bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_u64_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hns hwf hParam hRet)
    (fun _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vS bs hnLt hfb)
    hRed

/-! ### 3.6 `ixvm.codec.read_addr32` (`IxCodec::read_addr32`) -/

/-- Shape layout for `ParseAddrWords` (`(ok, addr, rest)` with unboxed 8-word `DigestWords`). -/
structure ParseAddrWordsLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (rOk : Rep) (dWords : Nat) (cWords : CtorInfo) (idxW : Nat) (eW : IxCC.Lam.CtorInfo)
    (bW : Nat) (rRest : Rep) where
  D : DataDecl CtorKey
  sOk : Shape
  sWords : Shape
  sRest : Shape
  okL : BoolOutLayout P cert rOk
  wordsL : DigestWordsLayout P cert dWords cWords idxW eW bW
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hWordsNoPtr : dataIsPtr P cert (scanFeatures P) dWords = false
  hWordsFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut (.data dWords) = false
  hRestFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hctor : (cOut.key, [sOk, sWords, sRest]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 3
  hOkRep : repOf P cert (scanFeatures P) sOk = rOk
  hWordsRep : repOf P cert (scanFeatures P) sWords = .data dWords
  hRestRep : repOf P cert (scanFeatures P) sRest = rRest

/-- Expression wrapping `_c_ws` (`[Field; 8]`) into an unboxed `DigestWords` struct,
matching `CodecPrimLink.wrapWords8E`. -/
def wrapWords8Body (dWords : Nat) (ctorW : String) (wsVar : String) : Aiur.Generic.Expr F :=
  .letValue (.bind "_c_w0") (.index (.var wsVar) 0) <|
  .letValue (.bind "_c_w1") (.index (.var wsVar) 1) <|
  .letValue (.bind "_c_w2") (.index (.var wsVar) 2) <|
  .letValue (.bind "_c_w3") (.index (.var wsVar) 3) <|
  .letValue (.bind "_c_w4") (.index (.var wsVar) 4) <|
  .letValue (.bind "_c_w5") (.index (.var wsVar) 5) <|
  .letValue (.bind "_c_w6") (.index (.var wsVar) 6) <|
  .letValue (.bind "_c_w7") (.index (.var wsVar) 7) <|
  .construct (dataQName dWords) (some []) ctorW
    [.var "_c_w0", .var "_c_w1", .var "_c_w2", .var "_c_w3",
     .var "_c_w4", .var "_c_w5", .var "_c_w6", .var "_c_w7"]

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_wrapWords8Body (dWords : Nat) (ctorW wsVar : String) :
    isPlainExpr (wrapWords8Body (F := F) dWords ctorW wsVar) = true := by
  simp [wrapWords8Body, isPlainExpr, isPlainList]

private theorem eval_wrapWords8Body_sound {world : World F} {locals : Environment F Nat}
    {dWords : Nat} {ctorW : String} {ns : List Nat} {h h' : Heap F} {r : SourceValue F}
    (hlen : ns.length = 8)
    (hLook : locals.find? (·.1 == "_c_ws") =
      some ("_c_ws", .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))))
    (ev : EvalExpr world [] locals (wrapWords8Body dWords ctorW "_c_ws") h r h') :
    h' = h ∧ r = .construct (dataQName dWords) ctorW
      (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  unfold wrapWords8Body at ev
  obtain ⟨v0, _, e0, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV0, hp0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLook evV0
  simp only [projectValue, List.map_cons, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hp0
  subst hp0
  obtain ⟨v1, _, e1, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV1, hp1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV1
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp1
  subst hp1
  obtain ⟨v2, _, e2, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV2, hp2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV2
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp2
  subst hp2
  obtain ⟨v3, _, e3, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV3, hp3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV3
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp3
  subst hp3
  obtain ⟨v4, _, e4, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV4, hp4⟩ := evalExpr_index_inv e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV4
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp4
  subst hp4
  obtain ⟨v5, _, e5, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV5, hp5⟩ := evalExpr_index_inv e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV5
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp5
  subst hp5
  obtain ⟨v6, _, e6, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV6, hp6⟩ := evalExpr_index_inv e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV6
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp6
  subst hp6
  obtain ⟨v7, _, e7, ev⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evV7, hp7⟩ := evalExpr_index_inv e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by change locals.find? _ = _; exact hLook) evV7
  simp only [projectValue, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pure, Except.pure, Except.ok.injEq] at hp7
  subst hp7
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0 with | cons a1 t1 =>
  cases t1 with | cons a2 t2 =>
  cases t2 with | cons a3 t3 =>
  cases t3 with | cons a4 t4 =>
  cases t4 with | cons a5 t5 =>
  cases t5 with | cons a6 t6 =>
  cases t6 with | cons a7 t7 =>
  cases t7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a7
  exact ⟨rfl, rfl⟩

/-- `ChipSpec` for `ixvm.codec.read_addr32`. -/
theorem codecPrim_read_addr32_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx dWords idxW bW : Nat} {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ v0 bs, vs = [v0] ∧ sIn.firBytes v0 bs ∧
        v = match decodeAddr32 bs with
            | some (ws, restBs) =>
              .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
            | none =>
              .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ v0 _ _ _ htvr0 rest =>
    cases rest
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]) = true := by
      have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
      have hRest := sOut.isPlain_wrap (.var "_c_rest") rfl
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, isPlainExpr_wrapWords8Body, hRest]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vWs, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple3_inv evBody
    obtain ⟨sPtr, h0, evUnwrap, calAddr⟩ := evalExpr_call1_inv evCall
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _ (by simp) htvr0 evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.read_addr32 bs sPtr h0 _ h1 hStr calAddr
    -- Shared post-call assembly for both `some` and `none`
    have hBuild : ∀ (ok : Bool) (ns : List Nat) (restBs : List UInt8) (restPtr : SourceValue F),
        ns.length = 8 → (∀ x ∈ ns, x < U32.base) →
        vOk = .field (if ok then (1 : F) else 0) →
        vWs = .tuple (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) →
        vRest = restPtr → ByteStreamRel h1 restBs restPtr →
        TVR P cert (scanFeatures P) h' (.data dOut)
          (.ctor cOut [L.okL.firBool ok, firDigestWordsNat cWords ns, sOut.firOut restBs]) r := by
      intro ok ns restBs restPtr hlen hlt hvOk hvWs hvRest hRStr
      subst hvOk; subst hvWs; subst hvRest
      obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
      obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
      obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
      obtain ⟨wWs, _, evWs, evPost3⟩ := evalExpr_let_bind_inv evPost2
      obtain ⟨rfl, rfl⟩ := eval_wrapWords8Body_sound hlen rfl evWs
      obtain ⟨wRest, hRestH, evRest, evC⟩ := evalExpr_let_bind_inv evPost3
      obtain ⟨_, _, evVarRest, hWrapRest⟩ := sOut.eval_wrap _ _ evRest
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
      obtain ⟨extRest, htvrRest⟩ := hWrapRest restBs hRStr
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
      have htvrWs := TVR_firDigestWordsNat_unboxed L.wordsL L.hWordsNoPtr hRestH hlen hlt
      have hFields : TVRDataFields P cert (scanFeatures P) hRestH dOut [L.sOk, L.sWords, L.sRest]
          [L.okL.firBool ok, firDigestWordsNat cWords ns, sOut.firOut restBs]
          [wOk, .construct (dataQName dWords) (ctorNameOf idxW cWords.key)
            (ns.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)), wRest] :=
        .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [L.hOkRep]; exact htvrOk.extend extRest) <|
        .consInline (by rw [L.hWordsRep]; exact L.hWordsFieldNoPtr)
          (by rw [L.hWordsRep]; exact htvrWs) <|
        .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
          (by rw [L.hRestRep]; exact htvrRest) .nil
      exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
        (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
    rw [hRet]
    cases hD : decodeAddr32 bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨hvOk, hvWs, hvRest⟩ := hDec
      have hRep0 : List.replicate 8 (Value.field (0 : F) : SourceValue F) =
          (List.replicate 8 0).map fun (n : Nat) => (Value.field (n : F) : SourceValue F) := by simp
      rw [hRep0] at hvWs
      exact ⟨_, ⟨v0, bs, rfl, hfb, by simp [hD]⟩,
        hBuild false (List.replicate 8 0) bs sPtr (by simp)
          (fun x hx => by simp only [List.mem_replicate] at hx; rw [hx.2]; unfold U32.base; omega)
          hvOk hvWs hvRest hStr⟩
    | some p =>
      rcases p with ⟨wsN, restBs⟩
      rw [hD] at hDec
      obtain ⟨hlen, hlt, restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvWs, hvRest⟩ := hTup
      have hvWs' : vWs = .tuple (wsN.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
        rw [hvWs]; congr 1
        clear hvOk hvWs hvRest hRestStr hD hlen hlt
        induction wsN with
        | nil => rfl
        | cons _ _ ih => simp at ih ⊢; exact ih
      exact ⟨_, ⟨v0, bs, rfl, hfb, by simp [hD]⟩,
        hBuild true wsN restBs restPtr hlen (fun x hx => by unfold U32.base; exact hlt x hx)
          hvOk hvWs' hvRest hRestStr⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_addr32` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_addr32_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {rIn rOk rRest : Rep}
    {dOut idx dWords idxW bW : Nat} {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, IxCC.Fir.run P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_addr32_chipSpec (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    (fun _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody v0 bs hfb)
    hRed

/-! ### 3.7 `ixvm.codec.read_bytes_slice` (`IxCodec::read_bytes_slice`) -/

/-- Shape layout for `ParseBytes` (`(ok, slice, rest)`). -/
structure ParseBytesLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (rOk rSlice rRest : Rep) where
  D : DataDecl CtorKey
  sOk : Shape
  sSlice : Shape
  sRest : Shape
  okL : BoolOutLayout P cert rOk
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hSliceFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rSlice = false
  hRestFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hctor : (cOut.key, [sOk, sSlice, sRest]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 3
  hOkRep : repOf P cert (scanFeatures P) sOk = rOk
  hSliceRep : repOf P cert (scanFeatures P) sSlice = rSlice
  hRestRep : repOf P cert (scanFeatures P) sRest = rRest

/-- `ChipSpec` for `ixvm.codec.read_bytes_slice`. -/
theorem codecPrim_read_bytes_slice_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rSlice rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sSlice : StreamOutBridge P cert world rSlice)
    (sRest : StreamOutBridge P cert world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        v = match takeBytesSlice n bs with
            | some (slBs, restBs) =>
              .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
            | none =>
              .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
    cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]) = true := by
      have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
      have hSl := sSlice.isPlain_wrap (.var "_c_sl") rfl
      have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hSl, hRest]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vSl, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple3_inv evBody
    obtain ⟨vn, sPtr, hN1, hS1, evN, evUnwrap, calSlice⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
      (by simp [beq_false_of_ne hns]) htvrS evUnwrap
    obtain ⟨ext1, hDec⟩ := hc.read_bytes_slice n bs sPtr hS1 _ h1 hnLt hStr calSlice
    have hBuild : ∀ (ok : Bool) (slBs restBs : List UInt8) (slPtr restPtr : SourceValue F),
        vOk = .field (if ok then (1 : F) else 0) → vSl = slPtr → vRest = restPtr →
        ByteStreamRel h1 slBs slPtr → ByteStreamRel h1 restBs restPtr →
        TVR P cert (scanFeatures P) h' (.data dOut)
          (.ctor cOut [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs]) r := by
      intro ok slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr
      subst hvOk; subst hvSl; subst hvRest
      obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
      obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
      obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
      obtain ⟨wSl, h2, evSl, evPost3⟩ := evalExpr_let_bind_inv evPost2
      obtain ⟨_, _, evVarSl, hWrapSl⟩ := sSlice.eval_wrap _ _ evSl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarSl
      obtain ⟨ext2, htvrSl⟩ := hWrapSl slBs hSlStr
      obtain ⟨wRest, h3, evRest, evC⟩ := evalExpr_let_bind_inv evPost3
      obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
      obtain ⟨ext3, htvrRest⟩ := hWrapRest restBs (ByteStreamRel.mono ext2 hRestStr)
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1 with | cons a2 t2 =>
      cases t2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
      have hFields : TVRDataFields P cert (scanFeatures P) h3 dOut [L.sOk, L.sSlice, L.sRest]
          [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs] [wOk, wSl, wRest] :=
        .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [L.hOkRep]; exact htvrOk.extend (ext2.trans ext3)) <|
        .consInline (by rw [L.hSliceRep]; exact L.hSliceFieldNoPtr)
          (by rw [L.hSliceRep]; exact htvrSl.extend ext3) <|
        .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
          (by rw [L.hRestRep]; exact htvrRest) .nil
      exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
        (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
    rw [hRet]
    cases hD : takeBytesSlice n bs with
    | none =>
      rw [hD] at hDec
      obtain ⟨emptyPtr, hEmptyStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild false [] bs emptyPtr sPtr hvOk hvSl hvRest hEmptyStr (ByteStreamRel.mono ext1 hStr)⟩
    | some p =>
      rcases p with ⟨slBs, restBs⟩
      rw [hD] at hDec
      obtain ⟨slPtr, restPtr, hSlStr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild true slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr⟩

/-- End-to-end `BoundSound` for `ixvm.codec.read_bytes_slice` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_read_bytes_slice_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {bIn : Nat}
    {rIn rOk rSlice rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_read_bytes_slice_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sSlice sRest L hns hwf hParam hRet)
    (fun _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vS bs hnLt hfb)
    hRed

/-! ### 3.8 `ixvm.codec.skip_bytes_n` (`IxCodec::skip_bytes_n`) -/

/-- Shape layout for `SkipRes` (`(ok, rest)`). -/
structure SkipResLayout (P : Program) (cert : ShapeCert)
    (dOut : Nat) (cOut : CtorInfo) (idx : Nat) (entry : IxCC.Lam.CtorInfo)
    (rOk rRest : Rep) where
  D : DataDecl CtorKey
  sOk : Shape
  sRest : Shape
  okL : BoolOutLayout P cert rOk
  hdata : cert.data? dOut = some D
  hnoPtr : dataIsPtr P cert (scanFeatures P) dOut = false
  hRestFieldNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOut rRest = false
  hctor : (cOut.key, [sOk, sRest]) ∈ D.ctors
  atIdx : P.ctors[idx]? = some entry
  keyEq : entry.key = cOut.key
  arityEq : entry.arity = 2
  hOkRep : repOf P cert (scanFeatures P) sOk = rOk
  hRestRep : repOf P cert (scanFeatures P) sRest = rRest

/-- `ChipSpec` for `ixvm.codec.skip_bytes_n`. -/
theorem codecPrim_skip_bytes_n_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sRest : StreamOutBridge P cert world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        v = match skipBytesN n bs with
            | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
            | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
    cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
    have hplain : isPlainExpr (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]) = true := by
      have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
      have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
      simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hRest]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨vOk, vRest, h1, evCall, evPost⟩ := evalExpr_let_tuple2_inv evBody
    obtain ⟨vn, sPtr, hN1, hS1, evN, evUnwrap, calSkip⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
    obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
      (by simp [beq_false_of_ne hns]) htvrS evUnwrap
    obtain ⟨rfl, hDec⟩ := hc.skip_bytes_n n bs sPtr hS1 _ h1 hnLt hStr calSkip
    have hBuild : ∀ (ok : Bool) (restBs : List UInt8) (restPtr : SourceValue F),
        vOk = .field (if ok then (1 : F) else 0) → vRest = restPtr →
        ByteStreamRel h1 restBs restPtr →
        TVR P cert (scanFeatures P) h' (.data dOut)
          (.ctor cOut [L.okL.firBool ok, sRest.firOut restBs]) r := by
      intro ok restBs restPtr hvOk hvRest hRStr
      subst hvOk; subst hvRest
      obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
      obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
      obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
      obtain ⟨wRest, h2, evRest, evC⟩ := evalExpr_let_bind_inv evPost2
      obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
      obtain ⟨ext2, htvrRest⟩ := hWrapRest restBs hRStr
      obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
      cases hargs with | cons a0 t0 =>
      cases t0 with | cons a1 t1 =>
      cases t1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
      have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut [L.sOk, L.sRest]
          [L.okL.firBool ok, sRest.firOut restBs] [wOk, wRest] :=
        .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
          (by rw [L.hOkRep]; exact htvrOk.extend ext2) <|
        .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
          (by rw [L.hRestRep]; exact htvrRest) .nil
      exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
        (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
    rw [hRet]
    cases hD : skipBytesN n bs with
    | none =>
      rw [hD] at hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
      obtain ⟨hvOk, hvRest⟩ := hDec
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild false bs sPtr hvOk hvRest hStr⟩
    | some restBs =>
      rw [hD] at hDec
      obtain ⟨restPtr, hRestStr, hTup⟩ := hDec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
      obtain ⟨hvOk, hvRest⟩ := hTup
      exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, by simp [hD]⟩,
        hBuild true restBs restPtr hvOk hvRest hRestStr⟩

/-- End-to-end `BoundSound` for `ixvm.codec.skip_bytes_n` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_skip_bytes_n_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {bIn : Nat} {rIn rOk rRest : Rep}
    {dOut idx : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_skip_bytes_n_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sRest L hns hwf hParam hRet)
    (fun _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vS bs hnLt hfb)
    hRed

/-! ### 3.9 `ixvm.codec.write_u32_le`, `write_tag0`, and `write_tag4` -/

/-- `ChipSpec` for `ixvm.codec.write_u32_le` (`IxCodec::write_u32_le`). -/
theorem codecPrim_write_u32_le_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip wNm tNm : String} {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
        n < 4294967296 ∧ vs = [.lit (.nat n), vTail] ∧ sIn.firBytes vTail tailBs ∧
        v = sOut.firOut (encodeU32LE n ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrW t1 =>
    cases t1 with | @cons _ _ vT _ _ _ htvrT t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrW
    have hplain : isPlainExpr (sOut.wrapExpr
        (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])) = true :=
      sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evCall, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨vw, tPtr, hW1, hT1, evW, evUnwrap, cal⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evW
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _
      (by simp [beq_false_of_ne hwt]) htvrT evUnwrap
    obtain ⟨n', hn'Lt, heqF, _, hOutStr⟩ := hc.write_u32_le tailBs _ tPtr hT1 sPtr h1 hTailStr cal
    have hnEq : n = n' :=
      fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj heqF)
    subst hnEq
    obtain ⟨_, htvrOut⟩ := hWrap _ hOutStr
    rw [hRet]
    exact ⟨sOut.firOut (encodeU32LE n ++ tailBs), ⟨n, vT, tailBs, hn'Lt, rfl, hfb, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.write_u32_le` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_write_u32_le_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip wNm tNm : String} {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_write_u32_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hwt hwf hParam hRet)
    (fun _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vT tailBs hnLt hfb)
    hRed

/-- `ChipSpec` for `ixvm.codec.write_tag0` (`IxCodec::write_tag0`). -/
theorem codecPrim_write_tag0_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip vNm tNm : String} {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vTail] ∧ sIn.firBytes vTail tailBs ∧
        v = sOut.firOut (encodeTagN0 n ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrV t1 =>
    cases t1 with | @cons _ _ vT _ _ _ htvrT t2 =>
    cases t2
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrV
    have hplain : isPlainExpr (sOut.wrapExpr
        (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])) = true :=
      sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evCall, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨vv, tPtr, hV1, hT1, evV, evUnwrap, cal⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evV
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _
      (by simp [beq_false_of_ne hvt]) htvrT evUnwrap
    obtain ⟨n', hn'Lt, heqF, _, hOutStr⟩ := hc.write_tag0 tailBs _ tPtr hT1 sPtr h1 hTailStr cal
    have hnEq : n = n' := fc.natCast_inj56 hnLt hn'Lt (Value.field.inj heqF)
    subst hnEq
    obtain ⟨_, htvrOut⟩ := hWrap _ hOutStr
    rw [hRet]
    exact ⟨sOut.firOut (encodeTagN0 n ++ tailBs), ⟨n, vT, tailBs, hnLt, rfl, hfb, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.write_tag0` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_write_tag0_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip vNm tNm : String} {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeTagN0 n ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_write_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hvt hwf hParam hRet)
    (fun _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody n vT tailBs hnLt hfb)
    hRed

/-- `ChipSpec` for `ixvm.codec.write_tag4` (`IxCodec::write_tag4`). -/
theorem codecPrim_write_tag4_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip fNm vNm tNm : String} {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hc : CodecPrimContracts world)
    (sIn : StreamInBridge P cert world rIn)
    (sOut : StreamOutBridge P cert world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
        fl < 16 ∧ n < natLimit ∧ vs = [.lit (.nat fl), .lit (.nat n), vTail] ∧
        sIn.firBytes vTail tailBs ∧
        v = sOut.firOut (encodeTagN4 fl n ++ tailBs)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ _ _ _ _ htvrF t1 =>
    cases t1 with | @cons _ _ _ _ _ _ htvrV t2 =>
    cases t2 with | @cons _ _ vT _ _ _ htvrT t3 =>
    cases t3
    obtain ⟨fl, _, hflLt, rfl, rfl⟩ := TVR_nat_inv htvrF
    obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrV
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hfv, hft⟩, hvt, _⟩ := hNodup
    have hplain : isPlainExpr (sOut.wrapExpr
        (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])) = true :=
      sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨sPtr, h1, evCall, hWrap⟩ := sOut.eval_wrap _ _ evBody
    obtain ⟨vf, vv, tPtr, _, _, hT1, evF, evV, evUnwrap, cal⟩ := evalExpr_call3_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evF
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [beq_false_of_ne hfv]; rfl) evV
    obtain ⟨_, tailBs, hfb, hTailStr⟩ := sIn.eval_unwrap tNm _
      (by simp [beq_false_of_ne hft, beq_false_of_ne hvt]) htvrT evUnwrap
    obtain ⟨fl', n', hfl'Lt, hn'Lt, heqFl, heqV, _, hOutStr⟩ :=
      hc.write_tag4 tailBs _ _ tPtr hT1 sPtr h1 hTailStr cal
    have hFlEq : fl = fl' :=
      fc.natCast_inj56 hflLt (by unfold natLimit; omega) (Value.field.inj heqFl)
    have hNEq : n = n' := fc.natCast_inj56 hnLt hn'Lt (Value.field.inj heqV)
    subst hFlEq; subst hNEq
    obtain ⟨_, htvrOut⟩ := hWrap _ hOutStr
    rw [hRet]
    exact ⟨sOut.firOut (encodeTagN4 fl n ++ tailBs),
      ⟨fl, n, vT, tailBs, hfl'Lt, hnLt, rfl, hfb, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.codec.write_tag4` directly from `checkCodecPrimWorld`. -/
theorem codecPrim_write_tag4_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip fNm vNm tNm : String} {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn s.world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      fl < 16 → n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, IxCC.Fir.run P k g [.lit (.nat fl), .lit (.nat n), vTail] =
        .ok (sOut.firOut (encodeTagN4 fl n ++ tailBs)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (codecPrim_write_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk)
      sIn sOut hNodup hwf hParam hRet)
    (fun _ _ ⟨fl, n, vT, tailBs, hflLt, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody fl n vT tailBs hflLt hnLt hfb)
    hRed

end CodecPrimInstantiation

/-! ## Section 4: `ContainerPrim` `ChipSpec` & `BoundSound` (All Live `addrMap` Bindings) -/

section ContainerPrimInstantiation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.1 `OptionOutLayout` (`Options::Option<V>` → Boxed or Unboxed `Prog::D<dOpt>`) -/

/-- Shape layout for a 2-constructor `Option` enum (`None () | Some (val)`), boxed or unboxed,
with inline payload field matching `ContainerPrimLink.wrapOptionResult`. -/
structure OptionOutLayout (P : Program) (cert : ShapeCert)
    (dOpt : Nat) (cNone cSome : CtorInfo) (idxNone idxSome : Nat)
    (eNone eSome : IxCC.Lam.CtorInfo) (rVal : Rep) where
  D : DataDecl CtorKey
  shVal : Shape
  hdata : cert.data? dOpt = some D
  hNoneCtor : (cNone.key, []) ∈ D.ctors
  hSomeCtor : (cSome.key, [shVal]) ∈ D.ctors
  atNone : P.ctors[idxNone]? = some eNone
  atSome : P.ctors[idxSome]? = some eSome
  keyNone : eNone.key = cNone.key
  keySome : eSome.key = cSome.key
  arityNone : eNone.arity = 0
  aritySome : eSome.arity = 1
  hValRep : repOf P cert (scanFeatures P) shVal = rVal
  hValNoPtr : dataFieldNeedsPtr P cert (scanFeatures P) dOpt rVal = false

/-- Fir value corresponding to `opt : Option IxCC.Fir.Val` under `OptionOutLayout`. -/
def OptionOutLayout.firOption {P : Program} {cert : ShapeCert}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (_ : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal) :
    Option IxCC.Fir.Val → IxCC.Fir.Val
  | none => .ctor cNone []
  | some v => .ctor cSome [v]

/-- Plain Formal Aiur expression matching `ContainerPrimLink.wrapOptionResult`. -/
def OptionOutLayout.wrapExpr {P : Program} {cert : ShapeCert}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (_ : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) (raw : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  let noneE : Aiur.Generic.Expr F :=
    .construct (dataQName dOpt) (some []) (ctorNameOf idxNone cNone.key) []
  let someE : Aiur.Generic.Expr F :=
    .construct (dataQName dOpt) (some []) (ctorNameOf idxSome cSome.key) [.var "_cp_ov"]
  let wrap (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
    if dataIsPtr P cert (scanFeatures P) dOpt then .store e else e
  .matchValue raw
    [ (.construct (.named "Options::Option" [valTy]) "None" [], wrap noneE)
    , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"], wrap someE) ]

omit [Field F] [DecidableEq F] in
theorem OptionOutLayout.isPlain_wrapExpr {P : Program} {cert : ShapeCert}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {raw : Aiur.Generic.Expr F} (hraw : isPlainExpr raw = true) :
    isPlainExpr (L.wrapExpr valTy raw) = true := by
  unfold OptionOutLayout.wrapExpr
  cases dataIsPtr P cert (scanFeatures P) dOpt <;>
    simp [isPlainExpr, isPlainArms, isPlainList, hraw]

/-- Inversion of the match arm of `OptionOutLayout.wrapExpr` over `Aiur.Library.RepOption` and `TVR`. -/
private theorem OptionOutLayout.eval_wrapExpr_arm_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {vRaw : SourceValue F} {h1 h' : Heap F} {r : SourceValue F}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world [] h1 vRaw
      [ (.construct (.named "Options::Option" [valTy]) "None" [],
          if dataIsPtr P cert (scanFeatures P) dOpt then
            .store (.construct (dataQName dOpt) (some []) (ctorNameOf idxNone cNone.key) [])
          else
            .construct (dataQName dOpt) (some []) (ctorNameOf idxNone cNone.key) [])
      , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"],
          if dataIsPtr P cert (scanFeatures P) dOpt then
            .store (.construct (dataQName dOpt) (some []) (ctorNameOf idxSome cSome.key) [.var "_cp_ov"])
          else
            .construct (dataQName dOpt) (some []) (ctorNameOf idxSome cSome.key) [.var "_cp_ov"]) ] =
      .ok (some (bs, body)))
    (evArm : EvalExpr world [] (bs ++ locals) body h1 r h')
    {opt : Option IxCC.Fir.Val}
    (hRep : RepOption (optionEnumName valTy)
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h1 opt vRaw) :
    Heap.Extends h1 h' ∧
    TVR P cert (scanFeatures P) h' (.data dOpt) (L.firOption opt) r := by
  have hCtorNm : constructorName [] (.named "Options::Option" [valTy]) = optionEnumName valTy := by
    simp [constructorName, Generic.Ty.toCore, optionEnumName]
  cases hRep with
  | none =>
    rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hnoM, _⟩
    · simp [World.matchPattern, matchPatternWith, hCtorNm, matchListWith] at hm
      subst hm
      cases hptr : dataIsPtr P cert (scanFeatures P) dOpt with
      | false =>
        simp only [hptr, Bool.false_eq_true, ↓reduceIte, List.nil_append] at evArm
        obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm
        cases hargs
        exact ⟨Heap.Extends.refl _,
          .dataVal hptr L.hdata L.hNoneCtor L.atNone L.keyNone
            (by simp [L.arityNone]) (by simp [L.arityNone]) .nil⟩
      | true =>
        simp only [hptr, ↓reduceIte, List.nil_append] at evArm
        obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evArm
        obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
        cases hargs
        have hat : (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxNone cNone.key) []])[h1.length]? =
            some (.construct (dataQName dOpt) (ctorNameOf idxNone cNone.key) []) := by simp
        have htvr : TVR P cert (scanFeatures P)
            (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxNone cNone.key) []])
            (.data dOpt) (L.firOption none) (.ptr (.enum (dataQName dOpt)) h1.length) :=
          .dataPtrVal hptr hat L.hdata L.hNoneCtor L.atNone L.keyNone
            (by simp [L.arityNone]) (by simp [L.arityNone]) .nil
        exact ⟨Heap.Extends.snoc h1 _, by simpa using htvr⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hCtorNm, matchListWith] at hnoM
  | @some x vx hvx =>
    rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hCtorNm] at hm1
    · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm, matchListWith] at hm2
        subst hm2
        cases hptr : dataIsPtr P cert (scanFeatures P) dOpt with
        | false =>
          simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evArm
          obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm
          cases hargs with | cons a0 t0 =>
          cases t0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
          have hFields : TVRDataFields P cert (scanFeatures P) h1 dOpt [L.shVal] [x] [vx] :=
            .consInline (by rw [L.hValRep]; exact L.hValNoPtr) (by rw [L.hValRep]; exact hvx) .nil
          exact ⟨Heap.Extends.refl _,
            .dataVal hptr L.hdata L.hSomeCtor L.atSome L.keySome
              (by simp [L.aritySome]) (by simp [L.aritySome]) hFields⟩
        | true =>
          simp only [hptr, ↓reduceIte] at evArm
          obtain ⟨_, _, evC, rfl, rfl⟩ := evalExpr_store_inv evArm
          obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
          cases hargs with | cons a0 t0 =>
          cases t0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
          have ext := Heap.Extends.snoc h1
            (.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx])
          have hFields : TVRDataFields P cert (scanFeatures P)
              (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]])
              dOpt [L.shVal] [x] [vx] :=
            .consInline (by rw [L.hValRep]; exact L.hValNoPtr)
              (by rw [L.hValRep]; exact hvx.extend ext) .nil
          have hat : (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]])[h1.length]? =
              some (.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]) := by simp
          have htvr : TVR P cert (scanFeatures P)
              (h1 ++ [.construct (dataQName dOpt) (ctorNameOf idxSome cSome.key) [vx]])
              (.data dOpt) (L.firOption (some x)) (.ptr (.enum (dataQName dOpt)) h1.length) :=
            .dataPtrVal hptr hat L.hdata L.hSomeCtor L.atSome L.keySome
              (by simp [L.aritySome]) (by simp [L.aritySome]) hFields
          exact ⟨ext, by simpa using htvr⟩
      · exfalso
        exact Blake3Spec.selectArm_nil_inv hsel3

/-- Inversion of `OptionOutLayout.wrapExpr` over `Aiur.Library.RepOption` and `TVR`. -/
theorem OptionOutLayout.eval_wrapExpr_inv {P : Program} {cert : ShapeCert} {world : World F}
    {locals : Environment F Nat}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {raw : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (L.wrapExpr valTy raw) h r h') :
    ∃ vRaw h1,
      EvalExpr world [] locals raw h vRaw h1 ∧
      ∀ opt : Option IxCC.Fir.Val,
        RepOption (optionEnumName valTy)
          (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h1 opt vRaw →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOpt) (L.firOption opt) r := by
  unfold OptionOutLayout.wrapExpr at ev
  obtain ⟨vRaw, h1, _, _, evRaw, hsel, evArm⟩ := evalExpr_match_inv ev
  exact ⟨vRaw, h1, evRaw, fun _ hRep => L.eval_wrapExpr_arm_inv valTy hsel evArm hRep⟩

/-- Depth-indexed inversion of `OptionOutLayout.wrapExpr` over `Aiur.Library.RepOption` and `TVR`. -/
theorem OptionOutLayout.eval_wrapExprN_inv {P : Program} {cert : ShapeCert} {world : World F}
    {d : Nat} {locals : Environment F Nat}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    {rVal : Rep} (L : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (valTy : Generic.Ty) {raw : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [] locals (L.wrapExpr valTy raw) h r h') :
    ∃ vRaw h1,
      Backward.EvalExprN world d [] locals raw h vRaw h1 ∧
      ∀ opt : Option IxCC.Fir.Val,
        RepOption (optionEnumName valTy)
          (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h1 opt vRaw →
        Heap.Extends h1 h' ∧
        TVR P cert (scanFeatures P) h' (.data dOpt) (L.firOption opt) r := by
  unfold OptionOutLayout.wrapExpr at ev
  obtain ⟨vRaw, h1, _, _, evRaw, hsel, evArm⟩ := evalExprN_match_inv ev
  exact ⟨vRaw, h1, evRaw, fun _ hRep => L.eval_wrapExpr_arm_inv valTy hsel evArm.toEvalExpr hRep⟩

/-! ### 4.2 `AddrKeyInBridge` & `RadixMapBridge` -/

/-- Unified 32-byte address key input bridge (supports both unboxed 8-word `DigestWords` unpacked
via `ContainerPrim::addr_of_words8` and direct `Bytes::AddressRef`), with depth-preserving
`eval_wrapN`. -/
structure AddrKeyInBridge (P : Program) (cert : ShapeCert) (world : World F) (rKey : Rep) where
  firAddr : IxCC.Fir.Val → Aiur.Library.Bytes.Address → Prop
  boundNames : String → List String
  wrapKey : String → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  keyExpr : String → Aiur.Generic.Expr F
  isPlain_wrap : ∀ pNm body, isPlainExpr body = true → isPlainExpr (wrapKey pNm body) = true
  isPlain_key : ∀ pNm, isPlainExpr (keyExpr pNm) = true
  eval_wrapN : ∀ (d : Nat) (pNm : String) (body : Aiur.Generic.Expr F) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == pNm) = some (pNm, w) →
    TVR P cert (scanFeatures P) h rKey v w →
    Backward.EvalExprN world d [] locals (wrapKey pNm body) h r h' →
    ∃ extEnv : Environment F Nat,
      (∀ x ∈ extEnv, x.1 ∈ boundNames pNm) ∧
      Backward.EvalExprN world d [] (extEnv ++ locals) body h r h' ∧
      ∀ pk h1, EvalExpr world [] (extEnv ++ locals) (keyExpr pNm) h pk h1 →
        Heap.Extends h h1 ∧ ∃ k, firAddr v k ∧ AddrRefRel h1 k pk

theorem AddrKeyInBridge.eval_wrap {P : Program} {cert : ShapeCert} {world : World F} {rKey : Rep}
    (kB : AddrKeyInBridge P cert world rKey) (pNm : String) (body : Aiur.Generic.Expr F)
    (locals : Environment F Nat) {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == pNm) = some (pNm, w))
    (htvr : TVR P cert (scanFeatures P) h rKey v w)
    (ev : EvalExpr world [] locals (kB.wrapKey pNm body) h r h') :
    ∃ extEnv : Environment F Nat,
      (∀ x ∈ extEnv, x.1 ∈ kB.boundNames pNm) ∧
      EvalExpr world [] (extEnv ++ locals) body h r h' ∧
      ∀ pk h1, EvalExpr world [] (extEnv ++ locals) (kB.keyExpr pNm) h pk h1 →
        Heap.Extends h h1 ∧ ∃ k, kB.firAddr v k ∧ AddrRefRel h1 k pk := by
  obtain ⟨d, evN⟩ := Backward.EvalExprN.ofEvalExpr ev
  obtain ⟨extEnv, hB, evBodyN, hKey⟩ := kB.eval_wrapN d pNm body locals hlook htvr evN
  exact ⟨extEnv, hB, evBodyN.toEvalExpr, hKey⟩

omit [Field F] [DecidableEq F] in
private theorem find?_behind_extEnv {extEnv locals : Environment F Nat}
    {bound : List String} {nm : String}
    (hBound : ∀ x ∈ extEnv, x.1 ∈ bound) (hFresh : nm ∉ bound) :
    (extEnv ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm) := by
  rw [List.find?_append]
  have hNone : extEnv.find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq; subst heq; exact hFresh (hBound p hp)
  rw [hNone, Option.none_or]

/-- Direct `Bytes::AddressRef` key input bridge. -/
def AddrKeyInBridge.ofAddressRef {P : Program} {cert : ShapeCert} {world : World F} {rKey : Rep}
    (firAddr : IxCC.Fir.Val → Aiur.Library.Bytes.Address → Prop)
    (hBridge : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
      TVR P cert (scanFeatures P) h rKey v w →
      ∃ k, firAddr v k ∧ AddrRefRel h k w) :
    AddrKeyInBridge P cert world rKey where
  firAddr := firAddr
  boundNames := fun _ => []
  wrapKey := fun _ body => body
  keyExpr := Aiur.Generic.Expr.var
  isPlain_wrap := fun _ _ hb => hb
  isPlain_key := fun _ => rfl
  eval_wrapN := fun _ _ _ _ _ _ _ _ _ hlook htvr ev =>
    ⟨[], (fun _ h => by cases h), ev, (fun pk h1 evK => by
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evK
      exact ⟨Heap.Extends.refl _, hBridge _ _ _ htvr⟩)⟩

/-- Unboxed 8-word `DigestWords` key input bridge matching `ContainerPrimLink.unwrapAddrKeyParam`
(unpacks 8 fields via `.letValue` and converts via `ContainerPrim::addr_of_words8`). -/
def AddrKeyInBridge.ofDigestWords {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hc : ContainerPrimContracts world)
    {dKey idx b : Nat} {cKey : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsInLayout P cert dKey cKey idx entry b)
    (hnoPtr : dataIsPtr P cert (scanFeatures P) dKey = false) :
    AddrKeyInBridge P cert world (.data dKey) where
  firAddr := fun v k => ∃ (c' : CtorInfo) (n0 n1 n2 n3 n4 n5 n6 n7 : Nat),
    c'.key = cKey.key ∧
    n0 < U32.base ∧ n1 < U32.base ∧ n2 < U32.base ∧ n3 < U32.base ∧
    n4 < U32.base ∧ n5 < U32.base ∧ n6 < U32.base ∧ n7 < U32.base ∧
    v = firDigestWordsNat c' [n0, n1, n2, n3, n4, n5, n6, n7] ∧
    k = addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7
  boundNames := fun pNm =>
    (List.range 8).map fun i => "_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)
  wrapKey := fun pNm body =>
    let varNames := (List.range 8).map fun i => "_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)
    .letValue (.construct (.named (dataQName dKey) []) (ctorNameOf idx cKey.key) (varNames.map .bind))
      (.var pNm) body
  keyExpr := fun pNm =>
    let varNames := (List.range 8).map fun i => "_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)
    .call "ContainerPrim::addr_of_words8" (some []) (varNames.map .var)
  isPlain_wrap := fun _ _ hb => by simp [isPlainExpr, hb]
  isPlain_key := fun _ => by simp only [isPlainExpr]; exact isPlainList_vars _
  eval_wrapN := fun _ pNm body locals v w r h h' hlook htvr ev => by
    cases ev with
    | letValue evScr hm evBody =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evScr.toEvalExpr
      obtain ⟨c', idx', ns, hk, hlen, hlt, hv, rfl⟩ :=
        TVR_digestWords_node_inv hlay (TVR_data_noPtr_inv hnoPtr htvr)
      rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hlen; done)
      have hCtorNm : constructorName [] (.named (dataQName dKey) []) = dataQName dKey := by
        simp [constructorName, Generic.Ty.toCore, Instance.symbol]
      have hlen8 : ([n0, n1, n2, n3, n4, n5, n6, n7].map fun (n : Nat) => (Value.field (n : F) : SourceValue F)).length = 8 := rfl
      simp only [World.matchPattern, matchPatternWith, hCtorNm, bne_self_eq_false, Bool.false_or,
        List.length_map, List.length_range, hlen8, Bool.or_false] at hm
      split at hm
      · simp at hm
      · have hrange8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
        rw [hrange8] at hm
        dsimp only [List.map, List.attach, List.attachWith, List.pmap, matchListWith] at hm
        simp only [matchPatternWith, bind, Except.bind, pure, Except.pure,
          List.cons_append, List.nil_append, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        let extEnv : Environment F Nat :=
          [("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 0), .field (n0 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 1), .field (n1 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 2), .field (n2 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 3), .field (n3 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 4), .field (n4 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 5), .field (n5 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 6), .field (n6 : F)),
           ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits 7), .field (n7 : F))]
        refine ⟨extEnv, ?_, evBody, ?_⟩
        · intro x hx
          simp only [extEnv, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hrange8]
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro pk h1 evKey
          simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
            List.map_cons, List.map_nil] at evKey
          obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, _, _, _, _, _, _, _, _,
            e0, e1, e2, e3, e4, e5, e6, e7, calAddr⟩ := evalExpr_call8_inv evKey
          have hNe : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
              (("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits i)) ==
               ("_cp_dw_" ++ pNm ++ "_" ++ String.ofList (natDigits j))) = false := by
            intro i j hi hj hij
            rw [beq_eq_false_iff_ne]
            intro heq
            have hDig : natDigits i = natDigits j := by
              have hL := congrArg String.toList heq
              simp only [String.toList_append, String.toList_ofList] at hL
              exact List.append_cancel_left hL
            have hnd : ∀ k < 10, natDigits k = [Nat.digitChar k] := fun k hk => by
              unfold natDigits
              exact dite_eq_left hk
            rw [hnd i (by omega), hnd j (by omega)] at hDig
            simp only [List.cons.injEq, and_true] at hDig
            have hInj : ∀ x : Fin 10, ∀ y : Fin 10,
                Nat.digitChar x.1 = Nat.digitChar y.1 → x = y := by decide
            exact hij (congrArg Fin.val (hInj ⟨i, by omega⟩ ⟨j, by omega⟩ hDig))
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [extEnv]; rfl) e0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
            (by simp [extEnv, hNe 0 1 (by omega) (by omega) (by omega)]; rfl) e1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 2 (by omega) (by omega) (by omega),
              hNe 1 2 (by omega) (by omega) (by omega)]; rfl) e2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 3 (by omega) (by omega) (by omega),
              hNe 1 3 (by omega) (by omega) (by omega),
              hNe 2 3 (by omega) (by omega) (by omega)]; rfl) e3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 4 (by omega) (by omega) (by omega),
              hNe 1 4 (by omega) (by omega) (by omega), hNe 2 4 (by omega) (by omega) (by omega),
              hNe 3 4 (by omega) (by omega) (by omega)]; rfl) e4
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 5 (by omega) (by omega) (by omega),
              hNe 1 5 (by omega) (by omega) (by omega), hNe 2 5 (by omega) (by omega) (by omega),
              hNe 3 5 (by omega) (by omega) (by omega),
              hNe 4 5 (by omega) (by omega) (by omega)]; rfl) e5
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 6 (by omega) (by omega) (by omega),
              hNe 1 6 (by omega) (by omega) (by omega), hNe 2 6 (by omega) (by omega) (by omega),
              hNe 3 6 (by omega) (by omega) (by omega), hNe 4 6 (by omega) (by omega) (by omega),
              hNe 5 6 (by omega) (by omega) (by omega)]; rfl) e6
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by
            simp [extEnv, hNe 0 7 (by omega) (by omega) (by omega),
              hNe 1 7 (by omega) (by omega) (by omega), hNe 2 7 (by omega) (by omega) (by omega),
              hNe 3 7 (by omega) (by omega) (by omega), hNe 4 7 (by omega) (by omega) (by omega),
              hNe 5 7 (by omega) (by omega) (by omega),
              hNe 6 7 (by omega) (by omega) (by omega)]; rfl) e7
          obtain ⟨ext1, m0, m1, m2, m3, m4, m5, m6, m7,
            hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
            hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hAddr⟩ :=
            hc.addr_of_words8 _ _ _ _ _ _ _ _ _ _ _ calAddr
          have h32 : U32.base < natLimit := by decide
          have hEq0 : n0 = m0 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n0 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm0 h32) (Value.field.inj hq0)
          have hEq1 : n1 = m1 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n1 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm1 h32) (Value.field.inj hq1)
          have hEq2 : n2 = m2 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n2 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm2 h32) (Value.field.inj hq2)
          have hEq3 : n3 = m3 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n3 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm3 h32) (Value.field.inj hq3)
          have hEq4 : n4 = m4 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n4 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm4 h32) (Value.field.inj hq4)
          have hEq5 : n5 = m5 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n5 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm5 h32) (Value.field.inj hq5)
          have hEq6 : n6 = m6 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n6 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm6 h32) (Value.field.inj hq6)
          have hEq7 : n7 = m7 := fc.natCast_inj56
            (lt_of_lt_of_le (hlt n7 (by simp)) (Nat.min_le_right _ _)) (lt_trans hm7 h32) (Value.field.inj hq7)
          subst hEq0; subst hEq1; subst hEq2; subst hEq3
          subst hEq4; subst hEq5; subst hEq6; subst hEq7
          exact ⟨ext1, addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7,
            ⟨c', n0, n1, n2, n3, n4, n5, n6, n7, hk, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hv, rfl⟩,
            hAddr⟩

/-- Representation bridge connecting a `Fir` address map at `rMap` to `ContainerPrimSpec.RepRadixMap`
with value relation `TVR P cert (scanFeatures P) · rVal`. -/
structure RadixMapBridge (P : Program) (cert : ShapeCert) (rMap : Rep)
    (valTy : Generic.Ty) (rVal : Rep) where
  firMap : IxCC.Fir.Val → RadixMap IxCC.Fir.Val → Prop
  firMapOut : RadixMap IxCC.Fir.Val → IxCC.Fir.Val
  toRadix : ∀ (h : Heap F) v w, TVR P cert (scanFeatures P) h rMap v w →
    ∃ pref t, firMap v t ∧ RadixMap.Wf pref 0 t ∧
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy)
        (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h t w
  ofRadix : ∀ (h : Heap F) pref t w, RadixMap.Wf pref 0 t →
    RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy)
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h t w →
    TVR P cert (scanFeatures P) h rMap (firMapOut t) w

/-! ### 4.3 `ixvm.map.addr_empty` (`ContainerPrim::addr_empty<V>`) -/

/-- `ChipSpec` for `ixvm.map.addr_empty<valTy>`. -/
theorem containerPrim_addr_empty_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {rMap rVal : Rep} {valTy : Generic.Ty}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap) :
    ChipSpec P cert world g chip
      (fun vs v => vs = [] ∧ v = mB.firMapOut .empty) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs
    have hplain : isPlainExpr (.call "ContainerPrim::addr_empty" (some [valTy]) [] : Aiur.Generic.Expr F) = true := by
      simp [isPlainExpr, isPlainList]
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    have cal := evalExpr_generic_call0_inv evBody
    obtain ⟨_, hRep⟩ := hc.addr_empty valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) h r h' cal
    rw [hRet]
    exact ⟨mB.firMapOut .empty, ⟨rfl, rfl⟩,
      mB.ofRadix h' (fun _ => 0) .empty r (RadixMap.wf_empty _ 0) hRep⟩

/-- End-to-end `BoundSound` for `ixvm.map.addr_empty<valTy>` directly from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_empty_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip : String} {rMap rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn s.world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∃ k, IxCC.Fir.run P k g [] = .ok (mB.firMapOut .empty))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_empty_chipSpec (ContainerPrimContracts.ofCheck fc hchk) mB hwf hParam hRet)
    (fun _ _ ⟨hvs, hv⟩ => by subst hvs; subst hv; exact hBody)
    hRed

/-! ### 4.4 `ixvm.map.addr_insert` (`ContainerPrim::addr_insert<V>`) -/

/-- `ChipSpec` for `ixvm.map.addr_insert<valTy>` (covers both `IxonWire.addrNatInsert` and
`ClaimVerify.constTrieInsert`). -/
theorem containerPrim_addr_insert_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm vNm : String} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey vVal t t' k,
        vs = [vMap, vKey, vVal] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = mB.firMapOut t' ∧
        ∀ q, t'.find q = if q = k then some vVal else t.find q) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2 with | @cons _ _ vV _ wV _ htvrV t3 =>
    cases t3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hmk, hmv⟩, hkv, _⟩ := hNodup
    have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])) = true :=
      kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨pm, pk, pv, h1, h2, h3, evM, evK, evV, calIns⟩ := evalExpr_generic_call3_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    have hLookV : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == vNm) = some (vNm, wV) := by
      rw [find?_behind_extEnv hBound hvFresh]
      simp [beq_false_of_ne hmv, beq_false_of_ne hkv]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookV evV
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert rVal
    obtain ⟨t', _, hRepT', hwfT', hFindEq⟩ := hc.addr_insert valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) hMono pref t k vV wM pk wV h2 r h'
      hwfT (hRepT.mono hMono ext1) hAddr (htvrV.extend ext1) calIns
    rw [hRet]
    exact ⟨mB.firMapOut t', ⟨vM, vK, vV, t, t', k, rfl, hfm, hfa, rfl, hFindEq⟩,
      mB.ofRadix h' pref t' r hwfT' hRepT'⟩

/-- End-to-end `BoundSound` for `ixvm.map.addr_insert<valTy>` directly from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_insert_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm vNm : String}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ vMap vKey vVal t t' k,
      mB.firMap vMap t → kB.firAddr vKey k →
      (∀ q, t'.find q = if q = k then some vVal else t.find q) →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey, vVal] = .ok (mB.firMapOut t'))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_insert_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hvFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, vV, t, t', k, hvs, hfm, hfa, hv, hFindEq⟩ => by
      subst hvs; subst hv; exact hBody vM vK vV t t' k hfm hfa hFindEq)
    hRed

/-! ### 4.5 `ixvm.map.addr_find` (`ContainerPrim::addr_find<V>` + `OptionOutLayout`) -/

/-- `ChipSpec` for `ixvm.map.addr_find<valTy>` (covers `ClaimVerify.constTrieLookup`). -/
theorem containerPrim_addr_find_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm : String} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey t k,
        vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = oL.firOption (t.find k)) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2
    have hplain : isPlainExpr (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))) = true :=
      kB.isPlain_wrap _ _ (oL.isPlain_wrapExpr valTy (by simp [isPlainExpr, isPlainList, kB.isPlain_key]))
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evOpt, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨vRaw, hRaw, evCall, hWrapOpt⟩ := oL.eval_wrapExpr_inv valTy evOpt
    obtain ⟨pm, pk, h1, h2, evM, evK, calFind⟩ := evalExpr_generic_call2_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert rVal
    obtain ⟨rfl, hOptRep⟩ := hc.addr_find valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k wM pk h2 vRaw hRaw
      hwfT (hRepT.mono hMono ext1) hAddr calFind
    obtain ⟨_, htvrOut⟩ := hWrapOpt (t.find k) hOptRep
    rw [hRet]
    exact ⟨oL.firOption (t.find k), ⟨vM, vK, t, k, rfl, hfm, hfa, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for `ixvm.map.addr_find<valTy>` directly from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_find_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt)
    (hBody : ∀ vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey] = .ok (oL.firOption (t.find k)))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_find_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB oL hmk hmFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by subst hvs; subst hv; exact hBody vM vK t k hfm hfa)
    hRed

/-! ### 4.6 `ixvm.map.addr_find_or_default` (3-Arg & 2-Arg Zero-Default Forms) -/

/-- `ChipSpec` for 3-arg `ixvm.map.addr_find_or_default<valTy>` (`(map, key, default)`). -/
theorem containerPrim_addr_find_or_default_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm dNm : String} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey vDef t k,
        vs = [vMap, vKey, vDef] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = (t.find k).getD vDef) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2 with | @cons _ _ vD _ wD _ htvrD t3 =>
    cases t3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
    obtain ⟨⟨hmk, hmd⟩, hkd, _⟩ := hNodup
    have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
        (some [valTy]) [.var mNm, kB.keyExpr kNm, .var dNm])) = true :=
      kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨pm, pk, pd, h1, h2, h3, evM, evK, evD, calFind⟩ := evalExpr_generic_call3_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    have hLookD : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == dNm) = some (dNm, wD) := by
      rw [find?_behind_extEnv hBound hdFresh]
      simp [beq_false_of_ne hmd, beq_false_of_ne hkd]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookD evD
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert rVal
    obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default valTy
      (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k vD wM pk wD h2 r h'
      hwfT (hRepT.mono hMono ext1) hAddr (htvrD.extend ext1) calFind
    rw [hRet]
    exact ⟨(t.find k).getD vD, ⟨vM, vK, vD, t, k, rfl, hfm, hfa, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for 3-arg `ixvm.map.addr_find_or_default<valTy>` directly from
`checkContainerPrimWorld`. -/
theorem containerPrim_addr_find_or_default_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm dNm : String}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal)
    (hBody : ∀ vMap vKey vDef t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey, vDef] = .ok ((t.find k).getD vDef))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_find_or_default_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hdFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, vD, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody vM vK vD t k hfm hfa)
    hRed

/-- `ChipSpec` for 2-arg zero-default `ixvm.map.addr_find_or_default<Field>` (`IxonWire.addrNatLookup`,
passing literal `0` as default value). -/
theorem containerPrim_addr_find_or_zero_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip mNm kNm : String} {rMap rKey : Rep} {bVal : Nat}
    (hc : ContainerPrimContracts world)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal) :
    ChipSpec P cert world g chip
      (fun vs v => ∃ vMap vKey t k,
        vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        v = (t.find k).getD (.lit (.nat 0))) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [hParam fd hfun] at htvrs
    cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
    cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
    cases t2
    have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
        (some [.field]) [.var mNm, kB.keyExpr kNm, .literal (0 : F)])) = true :=
      kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrap kNm _ _
      (by simp [beq_false_of_ne hmk]) htvrK evBody
    obtain ⟨pm, pk, pd, h1, h2, h3, evM, evK, ev0, calFind⟩ := evalExpr_generic_call3_inv evCall
    have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
      rw [find?_behind_extEnv hBound hmFresh]; simp
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookM evM
    obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK
    obtain ⟨rfl, h3Eq⟩ := evalExpr_literal_inv ev0
    rw [h3Eq] at calFind
    obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
    have hMono := TVR_heapMono₂ (F := F) P cert (.nat bVal)
    have hZeroTVR : TVR P cert (scanFeatures P) h2 (.nat bVal) (.lit (.nat 0)) (.field (0 : F)) := by
      have hlt : 0 < min bVal natLimit := by unfold natLimit; omega
      simpa using TVR.nat (F := F) (P := P) (cert := cert) (feat := scanFeatures P) (h := h2) hlt
    obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default .field
      (fun h v w => TVR P cert (scanFeatures P) h (.nat bVal) v w) pref t k (.lit (.nat 0))
      wM pk (.field (0 : F)) h2 r h' hwfT (hRepT.mono hMono ext1) hAddr hZeroTVR calFind
    rw [hRet]
    exact ⟨(t.find k).getD (.lit (.nat 0)), ⟨vM, vK, t, k, rfl, hfm, hfa, rfl⟩, htvrOut⟩

/-- End-to-end `BoundSound` for 2-arg zero-default `ixvm.map.addr_find_or_default<Field>` directly
from `checkContainerPrimWorld`. -/
theorem containerPrim_addr_find_or_zero_boundSound_of_check {P : Program} {cert : ShapeCert}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm : String} {rMap rKey : Rep} {bVal : Nat}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal)
    (hBody : ∀ vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, IxCC.Fir.run P kFuel g [vMap, vKey] = .ok ((t.find k).getD (.lit (.nat 0))))
    (hRed : ∀ ws h r h', EvalFn s.world (qualified (Lower.funName g)) ws h r h' →
      EvalFn s.world chip ws h r h') :
    BoundSound P cert s.world g chip :=
  BoundSound.ofChipAndBody
    (containerPrim_addr_find_or_zero_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hbVal hmk hmFresh hwf hParam hRet)
    (fun _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by subst hvs; subst hv; exact hBody vM vK t k hfm hfa)
    hRed

end ContainerPrimInstantiation

/-! ## Section 5: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_digest_words_eq_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_digest_words_eq_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_byte_crumbs4_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_byte_crumbs4_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_blake3_hash_leaf33_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_blake3_hash_leaf33_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_blake3_hash_node65_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_blake3_hash_node65_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_blake3_hash_proj_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_blake3_hash_proj_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_tag0_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_tag0_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_tag4_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_tag4_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_addr32_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_addr32_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_bytes_slice_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_bytes_slice_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_write_tag4_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_write_tag4_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_insert_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_insert_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_find_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_find_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_find_or_zero_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_find_or_zero_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_codecDataByteListToStream_of_TVR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_codecDataByteListToStream_of_TVR

/-! ## Section 6: Call-Relative `BigBoundCallRel` Bridges (`H5` / `H7` / `C3-2`) -/

section BigNatCallRelativeBridges

open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BTVR BTVRs paramBigReps retBigRep BigBoundHook)
open IxCC.AiurBackend.TypedBackward (ClockBound dummyEnc)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC RepSignedNat KernelPrimIxCKContracts checkKernelPrimWorld)

variable {F : Type} [Field F] [DecidableEq F]

/-- Slot conversion bridge relating `BigNatWholeProof.BTVR`/`BTVRs` to `TypedBackward.TVR`/`TVRs`
for a single function `g` under a (possibly non-empty) `BigNatPlan`. Discharged automatically
whenever `g`'s parameter and return slots are un-upgraded `.base _` representations. -/
structure BigSlotBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (g : FunId) : Prop where
  params_to_tvr : ∀ fd, P.fun? g = some fd →
    ∀ (h : Heap F) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws
  ret_to_btvr : ∀ (h : Heap F) (v : IxCC.Fir.Val) (r : SourceValue F),
    TVR P cert (scanFeatures P) h (funRetRep P cert g) v r →
    BTVR P cert plan (bigFast P cert) h (retBigRep cert plan (bigFast P cert) g) v r

/-- Call-depth-relative BigNat binding soundness (`BigBoundCallRel`):
connects `BigNatWholeProof.BTVR`/`BTVRs` and `EvalFnN world d'` directly to `Fir.evalCall P k g vs = .ok v`
with Fir clock `k ≤ budget d'` (supporting both constant-time `budget d' = B` and recursive
`budget d' = (slope + 1) * (d' + 1) + slack`, closing `H5` / `C3-5`). -/
def BigBoundCallRel (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (budget : Nat → Nat) : Prop :=
  ∃ (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (d' : Nat) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
        (r : SourceValue F) (h' : Heap F),
        BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
        ValsOk cert dummyEnc (cert.fn g).params vs →
        EvalFnN world d' chip ws h r h' →
        ∃ v, firSpec d' vs v ∧
          BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r) ∧
    (∀ (d' : Nat) (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v) ∧
    (∀ (d' : Nat) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h')

/-- Lift a depth-independent `BoundLink.ChipSpec` (for O(1) non-recursive chips) into
`BigBoundCallRel` over an arbitrary `BigNatPlan`. For recursive chips, prefer the depth-indexed
`*_bigBoundSoundRelative` theorems in Section 8, which expose `EvalFnN`-derived input bounds
inside `hBody`. -/
theorem BigBoundCallRel.ofChipSpec {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hbody : ∀ d' vs v, firSpec vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  ⟨fun _ => firSpec,
   fun fd hfun _ vs ws h r h' hbtvrs hvsOk evN => by
     obtain ⟨v, hsp, htvr⟩ :=
       hchip.chip_spec fd hfun vs ws h r h' (hslots.params_to_tvr fd hfun h vs ws hbtvrs) hvsOk evN.toEvalFn
     exact ⟨v, hsp, hslots.ret_to_btvr h' v r htvr⟩,
   hbody, hred⟩

/-- Lift any `BoundLink.BoundSoundCallRel` into `BigBoundCallRel` via `BigSlotBridge`. -/
theorem BigBoundCallRel.ofBoundSoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    (hb : BoundLink.BoundSoundCallRel P cert world g chip budget)
    (hslots : BigSlotBridge (F := F) P cert plan g) :
    BigBoundCallRel P cert plan world g chip budget := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec,
    fun fd hfun d' vs ws h r h' hbtvrs hvsOk evN => by
      obtain ⟨v, hsp, htvr⟩ :=
        hchip fd hfun d' vs ws h r h' (hslots.params_to_tvr fd hfun h vs ws hbtvrs) hvsOk evN
      exact ⟨v, hsp, hslots.ret_to_btvr h' v r htvr⟩,
    hbody, hred⟩

/-- Monotonicity of `BigBoundCallRel` under pointwise larger call-depth budgets. -/
theorem BigBoundCallRel.mono_budget {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {b₁ b₂ : Nat → Nat}
    (hle : ∀ d, b₁ d ≤ b₂ d)
    (hb : BigBoundCallRel P cert plan world g chip b₁) :
    BigBoundCallRel P cert plan world g chip b₂ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨firSpec, hchip, fun d' vs v hs => ?_, hred⟩
  obtain ⟨k, hk, hcall⟩ := hbody d' vs v hs
  exact ⟨k, hk.trans (hle d'), hcall⟩

/-- Soundness step for `BigBoundCallRel`: any `EvalFnN world d'` call to `Prog::f<g>` simulates
`Fir.evalCall P k g vs = .ok v` with `k ≤ budget d'`. -/
theorem BigBoundCallRel.evalFnN_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    (hmono : ∀ d₁ d₂, d₁ ≤ d₂ → budget d₁ ≤ budget d₂)
    (hb : BigBoundCallRel P cert plan world g chip budget)
    {fd : Fun} (hfun : P.fun? g = some fd)
    {d' : Nat} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (evN : EvalFnN world d' (qualified (funName g)) ws h r h') :
    ∃ k v, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨d'', hd'', evChip⟩ := hred d' ws h r h' evN
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d'' vs ws h r h' hbtvrs hvsOk evChip
  obtain ⟨k, hk, hcall⟩ := hbody d'' vs v hspec
  exact ⟨k, v, hk.trans (hmono d'' d' hd''), hcall, hbtvr⟩

/-- Assemble `BigNatWholeProof.BigBoundHook P cert plan world (bindings.map Prod.fst) (some (slope, slack))`
directly from a per-binding list of `BigBoundCallRel` proofs with call-relative budget
`(slope + 1) * (d' + 1) + slack`. -/
theorem bigBoundHook_of_callRel_list {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {slope slack : Nat}
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundCallRel P cert plan world g chip (fun d' => (slope + 1) * (d' + 1) + slack)) :
    BigBoundHook P cert plan world (bindings.map Prod.fst) (some (slope, slack)) := by
  intro f hf fd hfun _ d' vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  exact (hAll g chip hmem).evalFnN_sound
    (fun _ _ hle => Nat.add_le_add_right (Nat.mul_le_mul_left (slope + 1) (Nat.add_le_add_right hle 1)) slack)
    hfun hbtvrs hvsOk evN

/-- Assemble `BigNatWholeProof.BigBoundHook` in unbounded mode (`oB = none`) from arbitrary
per-binding `BigBoundCallRel` proofs with any monotone budget function `budget g`. -/
theorem bigBoundHook_none_of_callRel_list {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {budget : FunId → Nat → Nat}
    (hmono : ∀ g d₁ d₂, d₁ ≤ d₂ → budget g d₁ ≤ budget g d₂)
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundCallRel P cert plan world g chip (budget g)) :
    BigBoundHook P cert plan world (bindings.map Prod.fst) none := by
  intro f hf fd hfun _ d' vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    (hAll g chip hmem).evalFnN_sound (hmono g) hfun hbtvrs hvsOk evN
  exact ⟨k, v, trivial, hcall, hbtvr⟩

/-! ### Section 6.1: Call-Relative BigNat Lifting for ALL 23 Existing `BytesPrim` / `Blake3` / `CodecPrim` / `ContainerPrim` Templates -/

/-- `BigBoundCallRel` for `ixvm.bytes.digest_words_eq` (`BytesPrim::digest_words_eq`). -/
theorem bytesPrim_digest_words_eq_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip aNm bNm : String} {budget : Nat → Nat} {rBool : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ d' (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
          .ok (LBool.firBool (decide (nsA = nsB))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_digest_words_eq_chipSpec fc hbp
      hlay LBool hab hbFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨cA, cB, nsA, nsB, hkA, hkB, hlenA, hlenB, hltA, hltB, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody d' cA cB nsA nsB hkA hkB hlenA hlenB hltA hltB)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.byte_crumbs4` (`BytesPrim::byte_crumbs4`). -/
theorem bytesPrim_byte_crumbs4_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip argNm : String} {budget : Nat → Nat} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat), n < 256 →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat n)] =
          .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_byte_crumbs4_chipSpec fc hbp
      hlay hIn hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' n hn)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.digest_to_stream` (`BytesPrim::digest_to_stream`). -/
theorem bytesPrim_digest_to_stream_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {budget : Nat → Nat} {rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_digest_to_stream_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sOut hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨c', ws, hk, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' c' ws hk)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.prepend_digest` (`BytesPrim::prepend_digest`). -/
theorem bytesPrim_prepend_digest_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip dNm tNm : String} {budget : Nat → Nat}
    {rTail rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_prepend_digest_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sIn sOut hdt htFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨c', ws, vT, tailBs, hk, hfb, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody d' c' ws vT tailBs hk hfb)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_leaf33` (`BytesPrim::blake3_hash_leaf33`). -/
theorem bytesPrim_blake3_hash_leaf33_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip dNm : String} {budget : Nat → Nat}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_blake3_hash_leaf33_chipSpec fc hbp
      hIn hOut hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨c', ws, hk, hvs, hv, _⟩ => by subst hvs; subst hv; exact hBody d' c' ws hk)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_node65` (`BytesPrim::blake3_hash_node65`). -/
theorem bytesPrim_blake3_hash_node65_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip lNm rNm : String} {budget : Nat → Nat}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel
            ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_blake3_hash_node65_chipSpec fc hbp
      hL hR hOut hlr hrFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨cL', cR', wsL, wsR, hkL, hkR, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody d' cL' cR' wsL wsR hkL hkR)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_proj` (`BytesPrim::blake3_hash_proj`). -/
theorem bytesPrim_blake3_hash_proj_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip tbNm iNm hcNm cNm bNm : String} {budget : Nat → Nat}
    {rTb rI rHc rC : Rep}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn s.world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
           .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
           firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_blake3_hash_proj_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hIn hOut hRepTb hRepI hRepHc hRepC hNodup hFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨tb, ib, cb, hasCidx, c', ws, hk, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody d' tb ib cb hasCidx c' ws hk)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, O(1)). -/
theorem bytesPrim_pack_16bytes_mod_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16) (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
            (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
          .ok (firQuad4 cOut
            (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
            (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
            (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
            (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_pack_16bytes_mod_chipSpec fc hbp hlay hPLen hPND hRLen hRIns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody d' b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
    hRed

/-- `BigBoundCallRel` for `b2m16.compress64` (`BytesPrim::b2m16_compress64`, O(1)). -/
theorem bytesPrim_b2m16_compress64_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String} {budget : Nat → Nat}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
        (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
      cHL'.key = cHL.key → cHH'.key = cHH.key →
      cM0'.key = cM0.key → cM1'.key = cM1.key → cM2'.key = cM2.key → cM3'.key = cM3.key →
      tLoN < natLimit → tHiN < natLimit → isLastN < natLimit →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
          , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
          , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
          , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
          , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
          , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
          , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] =
          .ok (firAddr64 cOut cLo cHi
            (Cryptix.CertiBlake2b.compress
              (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
              (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_b2m16_compress64_chipSpec fc hbp
      hHL hHH hM0 hM1 hM2 hM3 hOut hRepTL hRepTH hRepIL hNodup hFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨cHL', cHH', cM0', cM1', cM2', cM3', hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, isLastN,
      hkHL, hkHH, hkM0, hkM1, hkM2, hkM3, htLo, htHi, hisLast, hvs, hv⟩ => by
      subst hvs; subst hv
      exact hBody d' cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
        hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_words` (`Blake3::hash` + `pack_digest`, ready for
`PureVerify.blake3PureWords` once `H1` unifies on `PureVerify`). -/
theorem blake3_hash_words_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {budget : Nat → Nat}
    {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hwf : WorldHasFn s.world chip [argNm]
      (BoundLink.blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) argNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Blake3Spec.Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes)
    (hBody : ∀ d' v0 bytes, firBytes v0 bytes → Blake3.Pure.NativeInput bytes →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (BoundLink.blake3_hash_words_chipSpec (Blake3Spec.Blake3Contracts.ofCheck64 fc hchk)
      hlay hwf hParam hRet hInput)
    hslots
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hnat, hv, _⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hnat)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_tag0` (`IxCodec::read_tag0`). -/
theorem codecPrim_read_tag0_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_tag2` (`IxCodec::read_tag2`). -/
theorem codecPrim_read_tag2_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_tag2_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_tag4` (`IxCodec::read_tag4`). -/
theorem codecPrim_read_tag4_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_u64_le` (`IxCodec::read_u64_le`). -/
theorem codecPrim_read_u64_le_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {budget : Nat → Nat}
    {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [.lit (.nat n), vS] = .ok
        (match decodeU64LE n bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_u64_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_addr32` (`IxCodec::read_addr32`). -/
theorem codecPrim_read_addr32_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx dWords idxW bW : Nat}
    {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_addr32_chipSpec (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_bytes_slice` (`IxCodec::read_bytes_slice`, closing `H5`
for variable-length slice parsing). -/
theorem codecPrim_read_bytes_slice_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {budget : Nat → Nat}
    {bIn : Nat} {rIn rOk rSlice rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_bytes_slice_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sSlice sRest L hns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.skip_bytes_n` (`IxCodec::skip_bytes_n`, closing `H5`
for variable-length skip loops). -/
theorem codecPrim_skip_bytes_n_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {budget : Nat → Nat}
    {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [.lit (.nat n), vS] = .ok
        (match skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_skip_bytes_n_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sRest L hns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.write_u32_le` (`IxCodec::write_u32_le`). -/
theorem codecPrim_write_u32_le_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip wNm tNm : String} {budget : Nat → Nat}
    {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_write_u32_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hwt hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vT tailBs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.write_tag0` (`IxCodec::write_tag0`). -/
theorem codecPrim_write_tag0_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip vNm tNm : String} {budget : Nat → Nat}
    {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeTagN0 n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_write_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hvt hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vT tailBs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.write_tag4` (`IxCodec::write_tag4`). -/
theorem codecPrim_write_tag4_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip fNm vNm tNm : String} {budget : Nat → Nat}
    {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn s.world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      fl < 16 → n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat fl), .lit (.nat n), vTail] =
          .ok (sOut.firOut (encodeTagN4 fl n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_write_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk)
      sIn sOut hNodup hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨fl, n, vT, tailBs, hflLt, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' fl n vT tailBs hflLt hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.map.addr_empty<valTy>` (`ContainerPrim::addr_empty`). -/
theorem containerPrim_addr_empty_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip : String} {budget : Nat → Nat}
    {rMap rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn s.world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ d', ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [] = .ok (mB.firMapOut .empty))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_empty_chipSpec (ContainerPrimContracts.ofCheck fc hchk) mB hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨hvs, hv⟩ => by subst hvs; subst hv; exact hBody d')
    hRed

/-- `BigBoundCallRel` for `ixvm.map.addr_insert<valTy>` (`ContainerPrim::addr_insert`),
closing `H5` for recursive radix-trie bucket insertion. -/
theorem containerPrim_addr_insert_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm vNm : String} {budget : Nat → Nat}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ d' vMap vKey vVal t t' k,
      mB.firMap vMap t → kB.firAddr vKey k →
      (∀ q, t'.find q = if q = k then some vVal else t.find q) →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey, vVal] = .ok (mB.firMapOut t'))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_insert_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hvFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, vV, t, t', k, hvs, hfm, hfa, hv, hFindEq⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vV t t' k hfm hfa hFindEq)
    hRed

/-- `BigBoundCallRel` for `ixvm.map.addr_find<valTy>` (`ContainerPrim::addr_find`). -/
theorem containerPrim_addr_find_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm : String} {budget : Nat → Nat}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey] = .ok (oL.firOption (t.find k)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_find_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB oL hmk hmFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa)
    hRed

/-- `BigBoundCallRel` for 3-arg `ixvm.map.addr_find_or_default<valTy>` (`(map, key, default)`). -/
theorem containerPrim_addr_find_or_default_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm dNm : String}
    {budget : Nat → Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal)
    (hBody : ∀ d' vMap vKey vDef t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey, vDef] = .ok ((t.find k).getD vDef))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_find_or_default_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hdFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, vD, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vD t k hfm hfa)
    hRed

/-- `BigBoundCallRel` for 2-arg zero-default `ixvm.map.addr_find_or_default<Field>` (`addrNatLookup`). -/
theorem containerPrim_addr_find_or_zero_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {budget : Nat → Nat} {rMap rKey : Rep} {bVal : Nat}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey] = .ok ((t.find k).getD (.lit (.nat 0))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_find_or_zero_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hbVal hmk hmFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa)
    hRed

/-! ## Section 7: All 17 `ixvm.prim.*` `BigBoundCallRel` Soundness Theorems (`C3-6` / `H7`) -/

/-- BigNat representation bridge for `Ix.Kernel.SignedNat` (`RepSignedNat`) under `BTVR`.

Domain / negative-zero note (`C3b-7`): `RepSignedNat h a w` relates `w` to the canonical integer
denotation `a.toInt` (`KernelPrimSpec.RepInt`, enforcing `mag = 0 → sign = 0` on the circuit
representation). Both `⟨false, 0⟩` and `⟨true, 0⟩` map to `toInt = 0` (`repSignedNat_norm_iff`),
and every `Ix.Kernel.primInt*` depends only on `toInt` and outputs a normalized `SignedNat`.
Instantiations over `IxCC.Fir.Val` should pair `firSignedNat` / `firOut` consistently with
`SignedNat.norm` (so `firOut` produces canonical `(false, 0)` for zero). -/
structure SignedNatBigBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rInt : BigRep) where
  firSignedNat : IxCC.Fir.Val → Ix.Kernel.SignedNat → Prop
  firOut : Ix.Kernel.SignedNat → IxCC.Fir.Val
  toSignedNat : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
    BTVR P cert plan (bigFast P cert) h rInt v w →
    ∃ a : Ix.Kernel.SignedNat, firSignedNat v a ∧ RepSignedNat h a w
  ofSignedNat : ∀ (h : Heap F) (a : Ix.Kernel.SignedNat) (w : SourceValue F),
    RepSignedNat h a w →
    BTVR P cert plan (bigFast P cert) h rInt (firOut a) w

/-- BigNat representation bridge for `Bytes::Stream` (`ByteStreamRel`) under `BTVR`. -/
structure ByteStreamBigBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rStream : BigRep) where
  firBytes : IxCC.Fir.Val → List UInt8 → Prop
  firOut : List UInt8 → IxCC.Fir.Val
  toStream : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
    BTVR P cert plan (bigFast P cert) h rStream v w →
    ∃ bs : List UInt8, firBytes v bs ∧ ByteStreamRel h bs w
  ofStream : ∀ (h : Heap F) (bs : List UInt8) (w : SourceValue F),
    ByteStreamRel h bs w →
    BTVR P cert plan (bigFast P cert) h rStream (firOut bs) w

/-- BigNat output bridge for `Bool`-as-`Field` (`0`/`1`) results under `BTVR`. -/
structure BoolBigOutBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rOut : BigRep) where
  firBool : Bool → IxCC.Fir.Val
  ofBool : ∀ (h : Heap F) (b : Bool),
    BTVR P cert plan (bigFast P cert) h rOut (firBool b) (.field (if b then 1 else 0))

/-- Canonical `BoolBigOutBridge` for un-upgraded `.base (.nat bOut)` with `2 ≤ bOut`. -/
def BoolBigOutBridge.ofNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {bOut : Nat}
    (hb : 2 ≤ bOut) : BoolBigOutBridge (F := F) P cert plan (.base (.nat bOut)) where
  firBool b := .lit (.nat (if b then 1 else 0))
  ofBool h b := by
    have hlt : (if b then 1 else 0) < min bOut natLimit := by
      have hnl : 2 < natLimit := by decide
      cases b <;> simp <;> omega
    have h := BTVR.nat (F := F) (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert) (h := h) hlt
    cases b <;> simpa using h

/-- BigNat input bridge for valid Unicode scalar `Char` passed as `.field (ch.toNat : F)`. -/
structure CharBigInBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rCh : BigRep) where
  firChar : IxCC.Fir.Val → Char → Prop
  toChar : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
    BTVR P cert plan (bigFast P cert) h rCh v w →
    ∃ ch : Char, firChar v ch ∧ w = .field (ch.toNat : F)

/-- 1. `ixvm.prim.int_neg` (`Ix.Kernel.primIntNeg` ↔ `KernelPrim::int_neg`). -/
theorem kernelPrim_int_neg_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (iB.firOut (Ix.Kernel.primIntNeg a)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_neg" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_neg" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a, vs = [vA] ∧ iB.firSignedNat vA a ∧ v = iB.firOut (Ix.Kernel.primIntNeg a),
    ?_, fun d' _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntNeg a _ h r h' hrA evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntNeg a), ⟨_, a, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 2. `ixvm.prim.int_nat_abs` (`Ix.Kernel.primIntNatAbs` ↔ `KernelPrim::int_nat_abs`). -/
theorem kernelPrim_int_nat_abs_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_nat_abs" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_nat_abs" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a, vs = [vA] ∧ iB.firSignedNat vA a ∧ v = .lit (.nat (Ix.Kernel.primIntNatAbs a)),
    ?_, fun d' _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntNatAbs a _ h r h' hrA evN.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primIntNatAbs a)), ⟨_, a, rfl, ha, rfl⟩, .bigNat hrOut.toRepLimbs⟩

/-- 3. `ixvm.prim.int_add` (`Ix.Kernel.primIntAdd` ↔ `KernelPrim::int_add`). -/
theorem kernelPrim_int_add_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntAdd a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_add" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_add" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntAdd a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntAdd a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntAdd a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 4. `ixvm.prim.int_sub` (`Ix.Kernel.primIntSub` ↔ `KernelPrim::int_sub`). -/
theorem kernelPrim_int_sub_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntSub a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_sub" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_sub" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntSub a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntSub a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntSub a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 5. `ixvm.prim.int_mul` (`Ix.Kernel.primIntMul` ↔ `KernelPrim::int_mul`). -/
theorem kernelPrim_int_mul_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntMul a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_mul" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_mul" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntMul a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntMul a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntMul a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 6. `ixvm.prim.int_ediv` (`Ix.Kernel.primIntEdiv` ↔ `KernelPrim::int_ediv`). -/
theorem kernelPrim_int_ediv_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEdiv a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_ediv" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_ediv" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntEdiv a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntEdiv a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntEdiv a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 7. `ixvm.prim.int_emod` (`Ix.Kernel.primIntEmod` ↔ `KernelPrim::int_emod`). -/
theorem kernelPrim_int_emod_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEmod a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_emod" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_emod" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntEmod a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntEmod a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntEmod a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 8. `ixvm.prim.int_bdiv` (`Ix.Kernel.primIntBdiv` ↔ `KernelPrim::int_bdiv`). -/
theorem kernelPrim_int_bdiv_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBdiv a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bdiv" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_bdiv" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a m, vs = [vA, .lit (.nat m)] ∧ iB.firSignedNat vA a ∧
      v = iB.firOut (Ix.Kernel.primIntBdiv a m),
    ?_, fun d' _ _ ⟨vA, a, m, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a m ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h2 with | bigNat hm =>
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntBdiv a _ _ _ h r h' hrA hm evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntBdiv a _), ⟨_, a, _, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 9. `ixvm.prim.int_bmod` (`Ix.Kernel.primIntBmod` ↔ `KernelPrim::int_bmod`). -/
theorem kernelPrim_int_bmod_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBmod a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bmod" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_bmod" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a m, vs = [vA, .lit (.nat m)] ∧ iB.firSignedNat vA a ∧
      v = iB.firOut (Ix.Kernel.primIntBmod a m),
    ?_, fun d' _ _ ⟨vA, a, m, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a m ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h2 with | bigNat hm =>
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntBmod a _ _ _ h r h' hrA hm evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntBmod a _), ⟨_, a, _, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 10. `ixvm.prim.int_pow` (`Ix.Kernel.primIntPow` ↔ `KernelPrim::int_pow`). -/
theorem kernelPrim_int_pow_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a e, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, .lit (.nat e)] = .ok (iB.firOut (Ix.Kernel.primIntPow a e)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_pow" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_pow" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a e, vs = [vA, .lit (.nat e)] ∧ iB.firSignedNat vA a ∧
      v = iB.firOut (Ix.Kernel.primIntPow a e),
    ?_, fun d' _ _ ⟨vA, a, e, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a e ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h2 with | bigNat he =>
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntPow a _ _ _ h r h' hrA he evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntPow a _), ⟨_, a, _, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 11. `ixvm.prim.bitvec_to_nat` (`Ix.Kernel.primBitVecToNat` ↔ `KernelPrim::bitvec_to_nat`). -/
theorem kernelPrim_bitvec_to_nat_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' w n,
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_to_nat" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bitvec_to_nat" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ w n, vs = [.lit (.nat w), .lit (.nat n)] ∧
      v = .lit (.nat (Ix.Kernel.primBitVecToNat w n)),
    ?_, fun d' _ _ ⟨w, n, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' w n, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h1 with | bigNat hw =>
  cases h2 with | bigNat hn =>
  obtain ⟨_, hrOut⟩ := kc.primBitVecToNat _ _ _ _ h r h' hw hn evN.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBitVecToNat _ _)), ⟨_, _, rfl, rfl⟩, .bigNat hrOut.toRepLimbs⟩

/-- 12. `ixvm.prim.bitvec_ult` (`Ix.Kernel.primBitVecUlt` ↔ `KernelPrim::bitvec_ult`). -/
theorem kernelPrim_bitvec_ult_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' w l r_,
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_ult" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bitvec_ult" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ w l r_, vs = [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] ∧
      v = bOut.firBool (Ix.Kernel.primBitVecUlt w l r_),
    ?_, fun d' _ _ ⟨w, l, r_, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' w l r_, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3
  cases h1 with | bigNat hw =>
  cases h2 with | bigNat hl =>
  cases h3 with | bigNat hr =>
  obtain ⟨_, rfl⟩ := kc.primBitVecUlt _ _ _ _ _ _ h r h' hw hl hr evN.toEvalFn
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBitVecUlt _ _ _), ⟨_, _, _, rfl, rfl⟩, bOut.ofBool h' _⟩

/-- 13. `ixvm.prim.str_eq` (`Ix.Kernel.primBytesEq` ↔ `KernelPrim::bytestream_eq`). -/
theorem kernelPrim_str_eq_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_eq" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bytestream_eq" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
      v = bOut.firBool (Ix.Kernel.primBytesEq sa sb),
    ?_, fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨rfl, rfl⟩ := kc.primBytesEq sa sb _ _ h r h' hsA hsB evN.toEvalFn
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBytesEq sa sb), ⟨_, _, sa, sb, rfl, ha, hb, rfl⟩, bOut.ofBool h' _⟩

/-- 14. `ixvm.prim.str_append` (`Ix.Kernel.primBytesAppend` ↔ `KernelPrim::bytestream_concat`). -/
theorem kernelPrim_str_append_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [vA, vB] = .ok (sB.firOut (Ix.Kernel.primBytesAppend sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_concat" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bytestream_concat" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
      v = sB.firOut (Ix.Kernel.primBytesAppend sa sb),
    ?_, fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨_, hsOut⟩ := kc.primBytesAppend sa sb _ _ h r h' hsA hsB evN.toEvalFn
  rw [hRet]
  exact ⟨sB.firOut (Ix.Kernel.primBytesAppend sa sb), ⟨_, _, sa, sb, rfl, ha, hb, rfl⟩, sB.ofStream h' _ r hsOut⟩

/-- 15. `ixvm.prim.str_byte_size` (`Ix.Kernel.primBytesLen` ↔ `KernelPrim::bytestream_len`). -/
theorem kernelPrim_str_byte_size_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hLenBound : ∀ (h : Heap F) (sa : List UInt8) (pa : SourceValue F),
      ByteStreamRel h sa pa → Ix.Kernel.primBytesLen sa < min bOut natLimit)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sB.firBytes vA sa →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_len" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bytestream_len" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA sa, vs = [vA] ∧ sB.firBytes vA sa ∧
      v = .lit (.nat (Ix.Kernel.primBytesLen sa)),
    ?_, fun d' _ _ ⟨vA, sa, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA sa ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, rfl⟩ := kc.primBytesLen sa _ h r h' hsA evN.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, ha, rfl⟩,
    .nat (hLenBound h' sa _ hsA)⟩

/-- 16. `ixvm.prim.str_last_char` (`Ix.Kernel.primUtf8LastChar` ↔ `KernelPrim::utf8_last_codepoint`).
Unconditionally discharges `< min bOut natLimit` from Unicode scalar range `< 0x110000`
whenever `1114112 ≤ bOut`. -/
theorem kernelPrim_str_last_char_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hbOut : 1114112 ≤ bOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sB.firBytes vA bs → KernelPrimSpec.ValidUtf8Bytes bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_last_codepoint" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::utf8_last_codepoint" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA bs, vs = [vA] ∧ sB.firBytes vA bs ∧ KernelPrimSpec.ValidUtf8Bytes bs ∧
      v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ?_, fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by subst hvs; subst hv; exact hBody d' vA bs ha hutf, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨bs, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, hutf, rfl⟩ := kc.primUtf8LastChar bs _ h r h' hsA evN.toEvalFn
  have hltMax : Ix.Kernel.primUtf8LastChar bs < 1114112 := by
    obtain ⟨cs, hcs⟩ := hutf
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')
  have hlt : Ix.Kernel.primUtf8LastChar bs < min bOut natLimit := by
    have hnl : 1114112 < natLimit := by decide
    omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)), ⟨_, bs, rfl, ha, hutf, rfl⟩, .nat hlt⟩

/-- 17. `ixvm.prim.str_utf8_encode` (`Ix.Kernel.primUtf8EncodePrepend` ↔ `KernelPrim::utf8_encode_prepend`). -/
theorem kernelPrim_str_utf8_encode_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cB : CharBigInBridge (F := F) P cert plan rCh)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vCh vTl (ch : Char) bs, cB.firChar vCh ch → sB.firBytes vTl bs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [vCh, vTl] = .ok (sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_encode_prepend" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::utf8_encode_prepend" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ (vCh vTl : IxCC.Fir.Val) (ch : Char) (bs : List UInt8),
      vs = [vCh, vTl] ∧ cB.firChar vCh ch ∧ sB.firBytes vTl bs ∧
      v = sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs),
    ?_, fun d' _ _ ⟨vCh, vTl, ch, bs, hvs, hc, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vCh vTl ch bs hc hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨ch, hch, rfl⟩ := cB.toChar h _ _ h1
  obtain ⟨bs, hbs, hsTl⟩ := sB.toStream h _ _ h2
  obtain ⟨_, hsOut⟩ := kc.primUtf8EncodePrepend ch bs _ h r h' hsTl evN.toEvalFn
  rw [hRet]
  exact ⟨sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs),
    ⟨_, _, ch, bs, rfl, hch, hbs, rfl⟩, sB.ofStream h' _ r hsOut⟩

end BigNatCallRelativeBridges

/-! ### Axiom Fences for Sections 6–7 (`BigBoundCallRel` & All 17 `ixvm.prim.*` Bindings) -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bigBoundHook_of_callRel_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHook_of_callRel_list

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_digest_words_eq_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_digest_words_eq_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_bytes_slice_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_bytes_slice_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_words_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_insert_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_insert_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_int_add_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_int_add_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_int_pow_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_int_pow_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_bitvec_ult_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_bitvec_ult_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_last_char_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_last_char_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_utf8_encode_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_utf8_encode_bigBoundCallRel

/-! ## Section 8: Headline `BigNatChainBridge.BigBoundSoundRelative` Certifiers (`C3b-1`, `C3b-2`, `C3b-3`, `H7`)

Bridges all 41 binding templates (7 `BytesPrim` + 2 `Blake3` stream-hash incl. pure `Blake3::hash` +
10 `CodecPrim` + 5 `ContainerPrim` + 17 `KernelPrim`) directly into the headline theorem's exact
`IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative` predicate, with genuine `EvalFnN`
depth-indexed input-size / traversal-step bounds proved from the operational chip definitions for
all 12 recursive binding templates. -/

section HeadlineBigBoundSoundRelative

open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BTVR BTVRs paramBigReps retBigRep)
open IxCC.AiurBackend.BigNatChainBridge
  (BigChipSpecN BigBoundSoundRelative evalFnN_redirect_of_le)
open IxCC.AiurBackend.TypedBackward (dummyEnc)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC RepSignedNat KernelPrimIxCKContracts KernelPrimIxCKContractsN
   checkKernelPrimWorld bytesCommonPrefixLen)

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Section 8.0: Generic Conversion `BigBoundCallRel` → `BigBoundSoundRelative` (`C3b-1`) -/

/-- **Direct Bridge (`C3b-1`):** Every `BigBoundCallRel` proof at linear call-relative budget
`fun d' => (slope + 1) * (d' + 1) + slack` immediately yields the headline theorem's exact
`BigNatChainBridge.BigBoundSoundRelative P cert plan world g chip slope slack`. -/
theorem BigBoundCallRel.toBigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (hb : BigBoundCallRel P cert plan world g chip (fun d' => (slope + 1) * (d' + 1) + slack)) :
    BigBoundSoundRelative P cert plan world g chip slope slack := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨firSpec, hchip, ?_, evalFnN_redirect_of_le hred⟩
  intro d' vs v hspec
  exact hbody d' vs v hspec

/-- Lift any depth-indexed `BoundLink.ChipSpecN` + `BigSlotBridge` directly into
`BigNatChainBridge.BigBoundSoundRelative`. -/
theorem BigBoundSoundRelative.ofChipSpecN {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BoundLink.ChipSpecN P cert world g chip firSpec)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hbody : ∀ d' vs v, firSpec d' vs v →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  BigBoundSoundRelative.ofChipAndBodyLe
    { chip_specN := fun fd hfun d' vs ws h r h' hbtvrs hvsOk evN => by
        obtain ⟨v, hsp, htvr⟩ :=
          hchip.chip_specN fd hfun d' vs ws h r h'
            (hslots.params_to_tvr fd hfun h vs ws hbtvrs) hvsOk evN
        exact ⟨v, hsp, hslots.ret_to_btvr h' v r htvr⟩ }
    hbody hred

/-- Lift an O(1) depth-independent `BoundLink.ChipSpec` + `BigSlotBridge` directly into
`BigNatChainBridge.BigBoundSoundRelative` (only for non-recursive chips whose Fir clock is
uniformly bounded by `slack`). -/
theorem BigBoundSoundRelative.ofChipSpecConst {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hbody : ∀ vs v, firSpec vs v → ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  BigBoundSoundRelative.ofChipSpecN hchip.toChipSpecN hslots
    (fun _ vs v hs => let ⟨k, hk, hrun⟩ := hbody vs v hs; ⟨k, by omega, hrun⟩)
    hred

/-! ### Section 8.1: Genuine `EvalFnN` Depth-Indexed Operational Bounds (`C3b-2`) -/

/-! #### 8.1.1 `CodecPrim`: `IxCodec::skip_bytes_n` and `IxCodec::read_bytes_slice` -/

omit [Field F] in
private theorem selectArm_lit_step_loc {world : World F} {h : Heap F} {x k : F}
    {body : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hsel : selectArm world [] h (.field x) ((.literal k, body) :: rest) = .ok (some (bs, arm))) :
    (x = k ∧ bs = [] ∧ arm = body) ∨
    (x ≠ k ∧ selectArm world [] h (.field x) rest = .ok (some (bs, arm))) := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, hrest⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      pure, Except.pure] at hm
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at hm
      exact .inl ⟨hkx.symm, hm.symm, rfl⟩
    · simp only [hkx, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at hm
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      pure, Except.pure] at hno
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at hno
    · exact .inr ⟨Ne.symm hkx, hrest⟩

omit [Field F] in
private theorem selectArm_wild_only_loc {world : World F} {h : Heap F} {v : SourceValue F}
    {body : Aiur.Generic.Expr F} {bs : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hsel : selectArm world [] h v [(.wildcard, body)] = .ok (some (bs, arm))) :
    bs = [] ∧ arm = body := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, _⟩
  · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hm
    exact ⟨hm.symm, rfl⟩
  · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hno

private theorem evalExprN_popOne_stream_loc {world : World F} {d : Nat}
    {locals : Environment F Nat} {bs : List UInt8} {sPtr : SourceValue F}
    {curNm bVar rVar : String} {failExpr contExpr : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == curNm) = some (curNm, sPtr))
    (hbs : ByteStreamRel h bs sPtr)
    (ev : Backward.EvalExprN world d [] locals
      (.matchValue (.load (.var curNm))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar], contExpr)])
      h r h') :
    bs = [] ∨
    (∃ hd tl vhd vtl, bs = hd :: tl ∧ ByteStreamRel h tl vtl ∧
      Backward.EvalExprN world d [] ((bVar, vhd) :: (rVar, vtl) :: locals) contExpr h r h') := by
  rcases KernelPrimSpec.evalExprN_match_list_var_inv hlook hbs ev with
    ⟨hNil, _⟩ | ⟨hd, tl, vhd, vtl, hbsEq, _, htl, evCont⟩
  · exact .inl hNil
  · exact .inr ⟨hd, tl, vhd, vtl, hbsEq, htl, evCont⟩

private theorem evalExprN_pop8_stream_loc {world : World F} {d : Nat}
    {locals : Environment F Nat} {bs : List UInt8} {sPtr : SourceValue F}
    {failExpr contExpr : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == "s") = some ("s", sPtr))
    (hbs : ByteStreamRel h bs sPtr)
    (ev : Backward.EvalExprN world d [] locals
      (.matchValue (.load (.var "s"))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b0", .bind "b0_r"],
          .matchValue (.load (.var "b0_r"))
            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b1", .bind "b1_r"],
              .matchValue (.load (.var "b1_r"))
                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b2", .bind "b2_r"],
                  .matchValue (.load (.var "b2_r"))
                    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b3", .bind "b3_r"],
                      .matchValue (.load (.var "b3_r"))
                        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b4", .bind "b4_r"],
                          .matchValue (.load (.var "b4_r"))
                            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b5", .bind "b5_r"],
                              .matchValue (.load (.var "b5_r"))
                                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b6", .bind "b6_r"],
                                  .matchValue (.load (.var "b6_r"))
                                    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                                     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b7", .bind "r8"],
                                      contExpr)])])])])])])])])
      h r h') :
    bs.length < 8 ∨
    (∃ tl r8Ptr pfx, bs.length = 8 + tl.length ∧ ByteStreamRel h tl r8Ptr ∧
      (∀ p ∈ pfx, p.1 ∈ ["b0", "b0_r", "b1", "b1_r", "b2", "b2_r", "b3", "b3_r",
        "b4", "b4_r", "b5", "b5_r", "b6", "b6_r", "b7", "r8"]) ∧
      (pfx ++ locals).find? (·.1 == "r8") = some ("r8", r8Ptr) ∧
      Backward.EvalExprN world d [] (pfx ++ locals) contExpr h r h') := by
  rcases evalExprN_popOne_stream_loc hlook hbs ev with rfl | ⟨_, tl0, vb0, vr0, rfl, htl0, ev1⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl0 ev1 with rfl | ⟨_, tl1, vb1, vr1, rfl, htl1, ev2⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl1 ev2 with rfl | ⟨_, tl2, vb2, vr2, rfl, htl2, ev3⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl2 ev3 with rfl | ⟨_, tl3, vb3, vr3, rfl, htl3, ev4⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl3 ev4 with rfl | ⟨_, tl4, vb4, vr4, rfl, htl4, ev5⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl4 ev5 with rfl | ⟨_, tl5, vb5, vr5, rfl, htl5, ev6⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl5 ev6 with rfl | ⟨_, tl6, vb6, vr6, rfl, htl6, ev7⟩
  · exact .inl (by simp)
  rcases evalExprN_popOne_stream_loc rfl htl6 ev7 with rfl | ⟨_, tl7, vb7, vr8, rfl, htl7, ev8⟩
  · exact .inl (by simp)
  refine .inr ⟨tl7, vr8,
    [("b7", vb7), ("r8", vr8), ("b6", vb6), ("b6_r", vr6), ("b5", vb5), ("b5_r", vr5),
     ("b4", vb4), ("b4_r", vr4), ("b3", vb3), ("b3_r", vr3), ("b2", vb2), ("b2_r", vr2),
     ("b1", vb1), ("b1_r", vr1), ("b0", vb0), ("b0_r", vr0)],
    by simp only [List.length_cons]; omega, htl7, ?_, rfl, ev8⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private def pop8StreamNat (failExpr contExpr : Lower.Expr) : Lower.Expr :=
  .matchValue (.load (.var "s"))
    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b0", .bind "b0_r"],
      .matchValue (.load (.var "b0_r"))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b1", .bind "b1_r"],
          .matchValue (.load (.var "b1_r"))
            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b2", .bind "b2_r"],
              .matchValue (.load (.var "b2_r"))
                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b3", .bind "b3_r"],
                  .matchValue (.load (.var "b3_r"))
                    [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                     (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b4", .bind "b4_r"],
                      .matchValue (.load (.var "b4_r"))
                        [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b5", .bind "b5_r"],
                          .matchValue (.load (.var "b5_r"))
                            [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                             (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b6", .bind "b6_r"],
                              .matchValue (.load (.var "b6_r"))
                                [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr),
                                 (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b7", .bind "r8"],
                                  contExpr)])])])])])])]) ]

omit [DecidableEq F] in
private theorem pop8StreamNat_map (failExpr contExpr : Lower.Expr) :
    (pop8StreamNat failExpr contExpr).map (Nat.cast : Nat → F) =
    .matchValue (.load (.var "s"))
      [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
       (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b0", .bind "b0_r"],
        .matchValue (.load (.var "b0_r"))
          [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
           (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b1", .bind "b1_r"],
            .matchValue (.load (.var "b1_r"))
              [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
               (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b2", .bind "b2_r"],
                .matchValue (.load (.var "b2_r"))
                  [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                   (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b3", .bind "b3_r"],
                    .matchValue (.load (.var "b3_r"))
                      [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                       (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b4", .bind "b4_r"],
                        .matchValue (.load (.var "b4_r"))
                          [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                           (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b5", .bind "b5_r"],
                            .matchValue (.load (.var "b5_r"))
                              [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                               (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b6", .bind "b6_r"],
                                .matchValue (.load (.var "b6_r"))
                                  [(.construct (.named "Lists::Node" [.field]) "Nil" [], failExpr.map (Nat.cast : Nat → F)),
                                   (.construct (.named "Lists::Node" [.field]) "Cons" [.bind "b7", .bind "r8"],
                                    contExpr.map (Nat.cast : Nat → F))])])])])])])]) ] := by
  simp only [pop8StreamNat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]

private def skipWildFailNat : Lower.Expr :=
  .tuple [.literal 0, .var "s"]

private def skipWildContNat : Lower.Expr :=
  .letValue (.tuple [.bind "ok", .bind "rest"])
    (.call "IxCodec::skip_bytes_n" (some []) [.binary .sub (.var "n") (.literal 8), .var "r8"])
    (.matchValue (.var "ok")
      [(.literal 1, .tuple [.literal 1, .var "rest"]),
       (.wildcard, skipWildFailNat)])

private def readCons8Nat : Lower.Expr :=
  ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"].foldr
    (fun b acc => .store (.construct "Lists::Node" (some [.field]) "Cons" [.var b, acc]))
    (.var "tl")

private def readWildFailNat : Lower.Expr :=
  .tuple [.literal 0, .store (.construct "Lists::Node" (some [.field]) "Nil" []), .var "s"]

private def readWildContNat : Lower.Expr :=
  .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
    (.call "IxCodec::read_bytes_slice" (some []) [.binary .sub (.var "n") (.literal 8), .var "r8"])
    (.matchValue (.var "ok")
      [(.literal 1, .tuple [.literal 1, readCons8Nat, .var "rest"]),
       (.wildcard, .tuple [.literal 0, .var "tl", .var "s"])])

private theorem codecWorld_skip_bytes_n_fn {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    WorldHasFn world "IxCodec::skip_bytes_n" ["n", "s"]
      ((CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field).map
        (Nat.cast : Nat → F)) :=
  w.hasFn _ (by
    apply List.mem_map_of_mem
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))))))))

private theorem codecWorld_read_bytes_slice_fn {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    WorldHasFn world "IxCodec::read_bytes_slice" ["n", "s"]
      ((CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field).map
        (Nat.cast : Nat → F)) :=
  w.hasFn _ (by
    apply List.mem_map_of_mem
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))

/-- **Depth-indexed input-size bound for `IxCodec::skip_bytes_n` (`C3b-2`):**
any `EvalFnN world d` call on `(n, bs)` with `n < natLimit` satisfies
`Nat.min n bs.length ≤ 8 * (d + 1)`. -/
theorem eval_skip_bytes_n_N_bound (fc : FieldCompatible F) {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    ∀ (d : Nat) {n : Nat} (_ : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world d "IxCodec::skip_bytes_n" [.field (n : F), sPtr] h r h' →
      Nat.min n bs.length ≤ 8 * (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro n hn bs sPtr r h h' hbs ev
    have hfn := codecWorld_skip_bytes_n_fn w
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
    simp only [CodecPrimSpec.codecSkipBytesNBody, Lower.matchE, Lower.vE, Lower.litE,
      Lower.subE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evN
    rcases selectArm_lit_step_loc hsel with ⟨hn0, _, _⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn0
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel1 with ⟨hn1, _, _⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn1
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel2 with ⟨hn2, _, _⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel3 with ⟨hn3, _, _⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel4 with ⟨hn4, _, _⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel5 with ⟨hn5, _, _⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn5
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel6 with ⟨hn6, _, _⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn6
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel7 with ⟨hn7, _, _⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn7
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    obtain ⟨rfl, rfl⟩ := selectArm_wild_only_loc hselW
    rw [List.nil_append] at evArm
    have hnGe8 : 8 ≤ n := by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
        ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
         fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
         fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
      omega
    change Backward.EvalExprN world d [] [("n", .field (n : F)), ("s", sPtr)]
      ((pop8StreamNat skipWildFailNat skipWildContNat).map (Nat.cast : Nat → F)) h r h' at evArm
    rw [pop8StreamNat_map] at evArm
    rcases evalExprN_pop8_stream_loc rfl hbs evArm with
      hlt8 | ⟨tl, r8Ptr, pfx, hlenEq, htl, hpfx, hr8, evCont⟩
    · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
    · simp only [skipWildContNat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evCont
      have hN' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "n") =
          some ("n", .field (n : F)) := by
        rw [find?_behind_extEnv hpfx (by decide)]; simp
      obtain ⟨_, _, _, evRec, _⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv evCont
      obtain ⟨d', vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
      obtain ⟨_, _, _, eNv, e8, opSub⟩ := Backward.evalExprN_binary_inv eSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hN' eNv
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
      simp only [evalBinOp, Except.ok.injEq] at opSub
      subst opSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hr8 eR8
      have hsubEq : (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hnGe8]
      rw [hsubEq] at calRec
      have hrec := ih d' hlt (n := n - 8) (by omega) htl calRec
      simp only [Nat.min_def] at hrec ⊢
      split at hrec <;> split <;> omega

private theorem evalExprN_let_tuple3_val_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ v hm, Backward.EvalExprN world d types locals e h v hm := by
  cases ev with
  | letValue evE _ _ => exact ⟨_, _, evE⟩

/-- **Depth-indexed input-size bound for `IxCodec::read_bytes_slice` (`C3b-2`):**
any `EvalFnN world d` call on `(n, bs)` with `n < natLimit` satisfies
`Nat.min n bs.length ≤ 8 * (d + 1)`. -/
theorem eval_read_bytes_slice_N_bound (fc : FieldCompatible F) {world : World F}
    (w : CodecPrimSpec.CodecPrimWorld world) :
    ∀ (d : Nat) {n : Nat} (_ : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world d "IxCodec::read_bytes_slice" [.field (n : F), sPtr] h r h' →
      Nat.min n bs.length ≤ 8 * (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro n hn bs sPtr r h h' hbs ev
    have hfn := codecWorld_read_bytes_slice_fn w
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) ev
    simp only [CodecPrimSpec.codecReadBytesSliceBody, Lower.matchE, Lower.vE, Lower.litE,
      Lower.subE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evN
    rcases selectArm_lit_step_loc hsel with ⟨hn0, _, _⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn0
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel1 with ⟨hn1, _, _⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn1
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel2 with ⟨hn2, _, _⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel3 with ⟨hn3, _, _⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel4 with ⟨hn4, _, _⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel5 with ⟨hn5, _, _⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn5
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel6 with ⟨hn6, _, _⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn6
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rcases selectArm_lit_step_loc hsel7 with ⟨hn7, _, _⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn7
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    obtain ⟨rfl, rfl⟩ := selectArm_wild_only_loc hselW
    rw [List.nil_append] at evArm
    have hnGe8 : 8 ≤ n := by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
        ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
         fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
         fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
      omega
    change Backward.EvalExprN world d [] [("n", .field (n : F)), ("s", sPtr)]
      ((pop8StreamNat readWildFailNat readWildContNat).map (Nat.cast : Nat → F)) h r h' at evArm
    rw [pop8StreamNat_map] at evArm
    rcases evalExprN_pop8_stream_loc rfl hbs evArm with
      hlt8 | ⟨tl, r8Ptr, pfx, hlenEq, htl, hpfx, hr8, evCont⟩
    · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
    · simp only [readWildContNat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evCont
      have hN' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "n") =
          some ("n", .field (n : F)) := by
        rw [find?_behind_extEnv hpfx (by decide)]; simp
      obtain ⟨_, _, evRec⟩ := evalExprN_let_tuple3_val_inv evCont
      obtain ⟨d', vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
      obtain ⟨_, _, _, eNv, e8, opSub⟩ := Backward.evalExprN_binary_inv eSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hN' eNv
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
      simp only [evalBinOp, Except.ok.injEq] at opSub
      subst opSub
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hr8 eR8
      have hsubEq : (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hnGe8]
      rw [hsubEq] at calRec
      have hrec := ih d' hlt (n := n - 8) (by omega) htl calRec
      simp only [Nat.min_def] at hrec ⊢
      split at hrec <;> split <;> omega

/-! #### 8.1.2 `Blake3`: `Blake3::hash_blocks` and `Blake3::hash` -/

private abbrev b3GByte (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private def b3NilPat : Aiur.Generic.Pattern F :=
  .construct (.named "Lists::Node" [.field]) "Nil" []

private def b3HashBlocksBody : Aiur.Generic.Expr F :=
  .matchValue (.call "Blake3::take_block" (some []) [.var "input"])
    [(.construct (.named "Blake3::BlockRead" []) "Short" [],
       .call "Blake3::compress_chunks" (some [])
         [.var "input",
          .store (.construct "Lists::Node" (some [.field]) "Nil" []),
          .literal (0 : F),
          .binary .mul (.literal (64 : F)) (.var "block_no"),
          .var "chunk_count", .var "cv", .var "layer"]),
     (.construct (.named "Blake3::BlockRead" []) "Full" [.bind "block", .bind "rest"],
       .letValue (.bind "CHUNK_START") (.literal (1 : F)) <|
       .letValue (.bind "CHUNK_END") (.literal (2 : F)) <|
       .letValue (.bind "ROOT") (.literal (8 : F)) <|
       .letValue (.bind "empty")
         (.matchValue (.load (.var "rest"))
           [(b3NilPat, .literal (1 : F)), (.wildcard, .literal (0 : F))]) <|
       .letValue (.bind "at15")
         (.call "Fields::is_zero" (some []) [.binary .sub (.var "block_no") (.literal (15 : F))]) <|
       .letValue (.bind "start_flag")
         (.call "Fields::is_zero" (some []) [.var "block_no"]) <|
       .letValue (.bind "end_flag")
         (.binary .sub (.binary .add (.var "empty") (.var "at15"))
                       (.binary .mul (.var "empty") (.var "at15"))) <|
       .letValue (.bind "root_flag")
         (.binary .mul (.var "empty")
           (.call "UInt64::is_zero" (some []) [.load (.var "chunk_count")])) <|
       .letValue (.bind "flags")
         (.binary .add
           (.binary .add (.binary .mul (.var "CHUNK_START") (.var "start_flag"))
                         (.binary .mul (.var "CHUNK_END") (.var "end_flag")))
           (.binary .mul (.var "ROOT") (.var "root_flag"))) <|
       .letValue (.bind "digest")
         (.call "Blake3::compress_init" (some [])
           [.load (.var "cv"), .var "block", .load (.var "chunk_count"),
            .literal (64 : F), .var "flags"]) <|
       .matchValue (.tuple [.var "empty", .var "at15"])
         [(.tuple [.literal (1 : F), .wildcard],
            .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])),
          (.tuple [.wildcard, .literal (1 : F)],
            .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
            .call "Blake3::hash_blocks" (some [])
              [.var "rest", .literal (0 : F),
               .store (.call "UInt64::wrapping_succ" (some []) [.load (.var "chunk_count")]),
               .store (.var "IV"),
               .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])]),
          (.tuple [.wildcard, .wildcard],
            .call "Blake3::hash_blocks" (some [])
              [.var "rest",
               .binary .add (.var "block_no") (.literal (1 : F)),
               .var "chunk_count",
               .store (.var "digest"),
               .var "layer"])])]

private def b3HashBody : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .call "Blake3::compress_layer" (some [])
    [.call "Blake3::hash_blocks" (some [])
      [.var "input", .literal (0 : F),
       .store (.repeat (b3GByte 0) 8),
       .store (.var "IV"),
       .store (.construct "Blake3::LayerNode" (some []) "Nil" [])]]

omit [Field F] in
private theorem match_tuple2_lw_loc (world : World F) (h : Heap F) (a x : F) (y : SourceValue F) :
    world.matchPattern [] h (.tuple [.literal a, .wildcard]) (.tuple [.field x, y]) =
      .ok (if a = x then some [] else none) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  simp only [Aiur.Pattern.bindings, pure, Except.pure]
  by_cases ha : a = x <;> simp [ha]

omit [Field F] in
private theorem match_tuple2_wl_val_loc (world : World F) (h : Heap F) (b : F) (x y : SourceValue F)
    {bs : Environment F Nat}
    (hm : world.matchPattern [] h (.tuple [.wildcard, .literal b]) (.tuple [x, y]) = .ok (some bs)) :
    bs = [] := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _ at hm
  rw [matchPatternWith] at hm
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure] at hm
  rw [matchPatternWith, matchPatternWith] at hm
  cases y with
  | field y' =>
    simp only [Aiur.Pattern.bindings, pure, Except.pure] at hm
    by_cases hby : b = y'
    · simp only [hby, ↓reduceIte, List.nil_append, Except.ok.injEq, Option.some.injEq] at hm
      exact hm.symm
    · simp only [hby, ↓reduceIte] at hm; cases hm
  | tuple _ | ptr _ _ | construct _ _ _ =>
    simp only [Aiur.Pattern.bindings, pure, Except.pure] at hm; cases hm

omit [Field F] in
private theorem match_tuple2_ww_loc (world : World F) (h : Heap F) (x y : SourceValue F) :
    world.matchPattern [] h (.tuple [.wildcard, .wildcard]) (.tuple [x, y]) = .ok (some []) := by
  change matchPatternWith world.constant world.constDepth [] h _ _ = _
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, matchListWith,
    bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith, matchPatternWith]
  rfl

private theorem evalFnN_noControl_inv {world : World F} {d : Nat} {name : String}
    {paramNames : List String} {body : Aiur.Generic.Expr F} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hfn : WorldHasFn world name paramNames body)
    (hnc : Blake3Spec.hasNoControl body = true)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    Backward.EvalExprN world d [] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro hprep hev =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn _ _ _ _ hprep
    exact ⟨hlen, hev⟩
  | returned hprep hex =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn _ _ _ _ hprep
    exact False.elim (Blake3Spec.no_evalExit_of_noControl hnc hex.toEvalExit)

/-- **Depth-indexed input-size bound for `Blake3::hash_blocks` (`C3b-2`):**
every `EvalFnN world d` call to `Blake3::hash_blocks` on a byte stream `bytes` satisfies
`bytes.length ≤ 64 * (d + 1)`. -/
theorem eval_blake3_hash_blocks_N_bound {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) :
    ∀ (d : Nat) {bytes : List UInt8} {inp vBlockNo vChunkCount vCV vLayer r : SourceValue F}
      {h h' : Heap F},
      ByteStreamRel h bytes inp →
      EvalFnN world d "Blake3::hash_blocks" [inp, vBlockNo, vChunkCount, vCV, vLayer] h r h' →
      bytes.length ≤ 64 * (d + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro bytes inp vBlockNo vChunkCount vCV vLayer r h h' hs ev
    have hfn : WorldHasFn world "Blake3::hash_blocks"
        ["input", "block_no", "chunk_count", "cv", "layer"] b3HashBlocksBody :=
      lib.blake3_hash_blocks
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn rfl ev
    obtain ⟨vTB, hTB, bsTB, armTB, evTB, hselTB, dbTB⟩ := evalExprN_match_inv body
    obtain ⟨_, vinp', _, _, evinp', calTB⟩ := evalExprN_call1_inv evTB
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evinp'
    obtain ⟨rfl, hTBRes⟩ := Blake3Spec.eval_take_block lib hs calTB.toEvalFn
    rcases hTBRes with ⟨hlt64, _⟩ | ⟨hle64, tailPtr, rfl, htail⟩
    · omega
    · rcases selectArm_cons_inv hselTB with ⟨hm1, _⟩ | ⟨_, hselTB2⟩
      · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
          Instance.symbol] at hm1
      · rcases selectArm_cons_inv hselTB2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
            Instance.symbol, matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨_, _, evCS, k1⟩ := Backward.evalExprN_let_bind_inv dbTB
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evCS
          obtain ⟨_, _, evCE, k2⟩ := Backward.evalExprN_let_bind_inv k1
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evCE
          obtain ⟨_, _, evRT, k3⟩ := Backward.evalExprN_let_bind_inv k2
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evRT
          obtain ⟨vEm, _, evEm, k4⟩ := Backward.evalExprN_let_bind_inv k3
          rcases KernelPrimSpec.evalExprN_match_list_nil_wild_var_inv rfl htail evEm with
            ⟨hDropNil, _⟩ | ⟨_, evZero⟩
          · have hDropLen : (bytes.drop 64).length = 0 := by simp [hDropNil]
            rw [List.length_drop] at hDropLen
            omega
          · obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evZero
            obtain ⟨vAt, h5, ev5, k5⟩ := Backward.evalExprN_let_bind_inv k4
            obtain ⟨_, h6, ev6, k6⟩ := Backward.evalExprN_let_bind_inv k5
            obtain ⟨_, h7, ev7, k7⟩ := Backward.evalExprN_let_bind_inv k6
            obtain ⟨_, h8, ev8, k8⟩ := Backward.evalExprN_let_bind_inv k7
            obtain ⟨_, h9, ev9, k9⟩ := Backward.evalExprN_let_bind_inv k8
            obtain ⟨_, h10, ev10, k10⟩ := Backward.evalExprN_let_bind_inv k9
            have ext10 :=
              ((((ev5.heap_extends.trans ev6.heap_extends).trans ev7.heap_extends).trans
                ev8.heap_extends).trans ev9.heap_extends).trans ev10.heap_extends
            obtain ⟨vsc, _, bsSc, armSc, evSc, hselSc, dbSc⟩ := evalExprN_match_inv k10
            obtain ⟨vem', vat', _, evem', evat', rfl⟩ := KernelPrimSpec.evalExprN_tuple2_inv evSc
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evem'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evat'
            rcases selectArm_cons_inv hselSc with ⟨hmc1, _⟩ | ⟨_, hselSc2⟩
            · rw [match_tuple2_lw_loc] at hmc1
              simp [one_ne_zero] at hmc1
            · rcases selectArm_cons_inv hselSc2 with ⟨hmc2, rfl⟩ | ⟨_, hselSc3⟩
              · have hbsNil : bsSc = [] := match_tuple2_wl_val_loc _ _ _ _ _ hmc2
                subst hbsNil
                simp only [List.nil_append] at dbSc
                obtain ⟨_, _, evIV, k11⟩ := Backward.evalExprN_let_bind_inv dbSc
                obtain ⟨d', vs, hCall, hlt, hArgs, calRec⟩ := Backward.evalExprN_call_inv k11
                cases hArgs with | cons e0 r1 =>
                cases r1 with | cons e1 r2 =>
                cases r2 with | cons e2 r3 =>
                cases r3 with | cons e3 r4 =>
                cases r4 with | cons e4 r5 =>
                cases r5
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl e0
                have extAll :=
                  ((((ext10.trans evIV.heap_extends).trans e1.heap_extends).trans
                    e2.heap_extends).trans e3.heap_extends).trans e4.heap_extends
                have hrec := ih d' hlt (htail.mono extAll) calRec
                rw [List.length_drop] at hrec
                omega
              · rcases selectArm_cons_inv hselSc3 with ⟨hmc3, rfl⟩ | ⟨_, hselSc4⟩
                · rw [match_tuple2_ww_loc] at hmc3
                  cases hmc3
                  simp only [List.nil_append] at dbSc
                  obtain ⟨d', vs, hCall, hlt, hArgs, calRec⟩ := Backward.evalExprN_call_inv dbSc
                  cases hArgs with | cons e0 r1 =>
                  cases r1 with | cons e1 r2 =>
                  cases r2 with | cons e2 r3 =>
                  cases r3 with | cons e3 r4 =>
                  cases r4 with | cons e4 r5 =>
                  cases r5
                  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl e0
                  have extAll :=
                    (((ext10.trans e1.heap_extends).trans e2.heap_extends).trans
                      e3.heap_extends).trans e4.heap_extends
                  have hrec := ih d' hlt (htail.mono extAll) calRec
                  rw [List.length_drop] at hrec
                  omega
                · exact False.elim (Blake3Spec.selectArm_nil_inv hselSc4)
        · exfalso
          simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
            Instance.symbol, matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Depth-indexed input-size bound for `Blake3::hash` (`C3b-2` / `C3b-3`):**
every `EvalFnN world d` call to `Blake3::hash` on a byte stream `bytes` satisfies
`bytes.length ≤ 64 * d` (hence `bytes.length ≤ 64 * (d + 1)`). -/
theorem eval_blake3_hash_N_bound {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) {d : Nat}
    {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (hs : ByteStreamRel h bytes inp)
    (ev : EvalFnN world d "Blake3::hash" [inp] h r h') :
    bytes.length ≤ 64 * d := by
  have hfn : WorldHasFn world "Blake3::hash" ["input"] b3HashBody := lib.blake3_hash
  obtain ⟨_, body⟩ := evalFnN_noControl_inv hfn rfl ev
  obtain ⟨_, _, evIV, k1⟩ := Backward.evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, evLay, _⟩ := evalExprN_call1_inv k1
  obtain ⟨d', vs, hCall, hlt, hArgs, calHB⟩ := Backward.evalExprN_call_inv evLay
  cases hArgs with | cons e0 r1 =>
  cases r1 with | cons e1 r2 =>
  cases r2 with | cons e2 r3 =>
  cases r3 with | cons e3 r4 =>
  cases r4 with | cons e4 r5 =>
  cases r5
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl e0
  have extAll :=
    (((evIV.heap_extends.trans e1.heap_extends).trans e2.heap_extends).trans
      e3.heap_extends).trans e4.heap_extends
  have hrec := eval_blake3_hash_blocks_N_bound lib d' (hs.mono extAll) calHB
  omega

/-! #### 8.1.3 `ContainerPrim`: Bucket & Radix-Trie Traversal Step Bounds -/

/-- Exact number of bucket-list comparison steps performed before hitting `q` or `Nil`. -/
def bucketSearchSteps {α : Type*} (q : Aiur.Library.Bytes.Address) :
    List (Aiur.Library.Bytes.Address × α) → Nat
  | [] => 0
  | (ek, _) :: rest => if ek = q then 0 else bucketSearchSteps q rest + 1

/-- Exact number of radix-branch descents plus bucket-list steps performed for key `q` starting at
radix depth `depth` (`depth ≤ 4`). -/
def radixSearchStepsGo {α : Type*} (depth : Nat) :
    RadixMap α → Aiur.Library.Bytes.Address → Nat
  | .empty, _ => 0
  | .leaf _ _, _ => 0
  | .branch cs, q =>
    if depth < 4 then
      radixSearchStepsGo (depth + 1)
        (cs ⟨ContainerPrimSpec.addrNibble q depth, ContainerPrimSpec.addrNibble_lt16 q depth⟩) q + 1
    else 0
  | .bucket es, q => bucketSearchSteps q es

/-- Total radix + bucket traversal steps for key `q` in `t : RadixMap α`. -/
def radixSearchSteps {α : Type*} (t : RadixMap α) (q : Aiur.Library.Bytes.Address) : Nat :=
  radixSearchStepsGo 0 t q

private def cpQualLoc : String → String
  | "pick4" => "ContainerPrim::pick4"
  | "set4" => "ContainerPrim::set4"
  | "branch_pick" => "ContainerPrim::branch_pick"
  | "branch_set" => "ContainerPrim::branch_set"
  | "nibble_bits" => "ContainerPrim::nibble_bits"
  | "addr_head2" => "ContainerPrim::addr_head2"
  | "AddrBucket" => "ContainerPrim::AddrBucket"
  | "RadixNode" => "ContainerPrim::RadixNode"
  | "bucket_find" => "ContainerPrim::bucket_find"
  | "bucket_insert" => "ContainerPrim::bucket_insert"
  | "addr_empty" => "ContainerPrim::addr_empty"
  | "addr_find_go" => "ContainerPrim::addr_find_go"
  | "addr_find" => "ContainerPrim::addr_find"
  | "addr_find_or_default" => "ContainerPrim::addr_find_or_default"
  | "addr_mk_branch" => "ContainerPrim::addr_mk_branch"
  | "addr_split_leaf" => "ContainerPrim::addr_split_leaf"
  | "addr_insert_go" => "ContainerPrim::addr_insert_go"
  | "addr_insert" => "ContainerPrim::addr_insert"
  | nm => "ContainerPrim::" ++ nm

private theorem evalFnN_generic_plain_inv {world : World F} {d : Nat} {name tp : String}
    {paramNames : List String} {body : Aiur.Generic.Expr F} {ty : Aiur.Generic.Ty}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hfn : ContainerPrimSpec.WorldHasGenericFn world name tp paramNames body)
    (hplain : isPlainExpr body = true)
    (ev : EvalFnN world d (genericFnSym name ty) args h r h') :
    args.length = paramNames.length ∧
      Backward.EvalExprN world d [(tp, ty)] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro hprep hev =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn ty args _ _ _ hprep
    exact ⟨hlen, hev⟩
  | returned hprep hex =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn ty args _ _ _ hprep
    exact False.elim (Gadgets.no_evalExit_of_plain hplain hex.toEvalExit)

private theorem evalExprN_gcall1_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0
    exact ⟨_, _, _, hlt, h0, hcal⟩

private theorem evalExprN_gcall2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1
    exact ⟨_, _, _, _, _, hlt, h0, h1, hcal⟩

private theorem evalExprN_gcall3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d types locals e2 h2 v2 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    exact ⟨_, _, _, _, _, _, _, hlt, h0, h1, h2, hcal⟩

private theorem evalExprN_gcall5_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 h1 h2 h3 h4 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d types locals e2 h2 v2 h3 ∧
      Backward.EvalExprN world d types locals e3 h3 v3 h4 ∧
      Backward.EvalExprN world d types locals e4 h4 v4 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3 with | cons h4 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, h0, h1, h2, h3, h4, hcal⟩

private theorem evalExprN_gcall6_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Generic.Ty)}
    {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4, e5]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm, d' < d ∧
      Backward.EvalExprN world d types locals e0 h v0 h1 ∧
      Backward.EvalExprN world d types locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d types locals e2 h2 v2 h3 ∧
      Backward.EvalExprN world d types locals e3 h3 v3 h4 ∧
      Backward.EvalExprN world d types locals e4 h4 v4 h5 ∧
      Backward.EvalExprN world d types locals e5 h5 v5 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4, v5] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3 with | cons h4 t4 =>
    cases t4 with | cons h5 t5 =>
    cases t5
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlt, h0, h1, h2, h3, h4, h5, hcal⟩

omit [Field F] [DecidableEq F] in
private theorem cpProjTuple_eq {vs : List (SourceValue F)} {i : Nat} {v w : SourceValue F}
    (hget : vs[i]? = some v) (hp : projectValue (.tuple vs) i = .ok w) : w = v := by
  simp only [projectValue, hget, pure, Except.pure, Except.ok.injEq] at hp
  exact hp.symm

private theorem cpWorld_mono {world : World F} (w : ContainerPrimSpec.ContainerPrimWorld world)
    {nm : String} {ps : List String} {body : Lower.Expr}
    (hmem : (nm, ps, body) ∈ ContainerPrimSpec.expectedMonoContainerFnsNat) :
    WorldHasFn world nm ps (body.map (Nat.cast : Nat → F)) := by
  have hIn : (nm, ps, body.map (Nat.cast : Nat → F)) ∈ ContainerPrimSpec.expectedMonoContainerFns := by
    rw [ContainerPrimSpec.expectedMonoContainerFns]
    generalize ContainerPrimSpec.expectedMonoContainerFnsNat = xs at hmem ⊢
    exact List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩
  exact w.hasMono _ hIn

private theorem mem_map_quad_loc {α β γ δ ε : Type*} (f : δ → ε)
    {l : List (α × β × γ × δ)} {a : α} {b : β} {c : γ} {d : δ}
    (h : (a, b, c, d) ∈ l) :
    (a, b, c, f d) ∈ l.map (fun e => (e.1, e.2.1, e.2.2.1, f e.2.2.2)) :=
  List.mem_map.mpr ⟨(a, b, c, d), h, rfl⟩

private theorem cpWorld_gen {world : World F} (w : ContainerPrimSpec.ContainerPrimWorld world)
    {nm tp : String} {ps : List String} {body : Lower.Expr}
    (hmem : (nm, tp, ps, body) ∈ ContainerPrimSpec.expectedGenericContainerFnsNat) :
    ContainerPrimSpec.WorldHasGenericFn world nm tp ps (body.map (Nat.cast : Nat → F)) :=
  w.hasGeneric (nm, tp, ps, body.map (Nat.cast : Nat → F))
    (mem_map_quad_loc (fun e : Lower.Expr => e.map (Nat.cast : Nat → F)) hmem)

private theorem cpGenLen_eq : ContainerPrimSpec.expectedGenericContainerFnsNat.length = 26 := rfl

private theorem cpWorld_gen_at {world : World F} (w : ContainerPrimSpec.ContainerPrimWorld world)
    (i : Nat) (hi : i < ContainerPrimSpec.expectedGenericContainerFnsNat.length)
    {nm tp : String} {ps : List String} {body : Lower.Expr}
    (heq : ContainerPrimSpec.expectedGenericContainerFnsNat[i]'hi = (nm, tp, ps, body)) :
    ContainerPrimSpec.WorldHasGenericFn world nm tp ps (body.map (Nat.cast : Nat → F)) :=
  cpWorld_gen w (heq ▸ List.getElem_mem hi)

private theorem eval_cp_addr_head2 {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world)
    {a : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddrRefRel h a pa)
    (ev : EvalFn world "ContainerPrim::addr_head2" [pa] h r h') :
    h' = h ∧ r = .tuple [bv a[0], bv a[1]] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : WorldHasFn world "ContainerPrim::addr_head2" ["key"]
      (ContainerPrimSpec.cpAddrHead2Body.map (Nat.cast : Nat → F)) :=
    cpWorld_mono w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrHead2Body, Lower.letE, Lower.vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨varr, _, evLd, k1⟩ := Backward.evalExprN_let_bind_inv body
  obtain ⟨vpa', evpa', hld⟩ := evalExprN_load_inv evLd
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evpa'
  rw [ContainerPrimSpec.addrRefRel_load ha, Except.ok.injEq] at hld; subst hld
  obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := KernelPrimSpec.evalExprN_tuple2_inv k1
  obtain ⟨_, ea0, p0⟩ := KernelPrimSpec.evalExprN_index_inv ev0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl ea0
  rw [Blake3Spec.proj_digestV a 0 (by omega), Except.ok.injEq] at p0; subst p0
  obtain ⟨_, ea1, p1⟩ := KernelPrimSpec.evalExprN_index_inv ev1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl ea1
  rw [Blake3Spec.proj_digestV a 1 (by omega), Except.ok.injEq] at p1; subst p1
  exact ⟨rfl, rfl⟩

private theorem eval_cp_pick4 {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {v0 v1 v2 v3 r : SourceValue F} {b0 b1 : Nat} (hb0 : b0 < 2) (hb1 : b1 < 2)
    {h h' : Heap F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::pick4" ty)
      [.tuple [v0, v1, v2, v3], .field (b0 : F), .field (b1 : F)] h r h') :
    h' = h ∧
    r = match b0 + 2 * b1 with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3 := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::pick4" "T"
      ["q", "b0", "b1"] (ContainerPrimSpec.cpPick4Body.map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 0 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpPick4Body, Lower.matchE, Lower.vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨vp0, vp1, hm, evM0, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨vb0, _, evb0, hcase0⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv evM0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0
  have hmid : hm = h ∧ ((b0 = 0 ∧ vp0 = v0 ∧ vp1 = v2) ∨ (b0 = 1 ∧ vp0 = v1 ∧ vp1 = v3)) := by
    rcases hcase0 with ⟨h0, evT⟩ | ⟨hne, evT⟩
    · have hb0z : b0 = 0 := by
        rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
        · rfl
        · exact absurd (by simpa using Value.field.inj h0) (one_ne_zero (α := F))
      subst hb0z
      obtain ⟨xa, xb, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evT
      obtain ⟨_, evqa, pa⟩ := KernelPrimSpec.evalExprN_index_inv eva
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqa
      obtain rfl := cpProjTuple_eq rfl pa
      obtain ⟨_, evqb, pb⟩ := KernelPrimSpec.evalExprN_index_inv evb
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqb
      obtain rfl := cpProjTuple_eq rfl pb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inl ⟨rfl, ht.1, ht.2⟩⟩
    · have hb0o : b0 = 1 := by
        rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
        · exact absurd (by simp) hne
        · rfl
      subst hb0o
      obtain ⟨xa, xb, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evT
      obtain ⟨_, evqa, pa⟩ := KernelPrimSpec.evalExprN_index_inv eva
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqa
      obtain rfl := cpProjTuple_eq rfl pa
      obtain ⟨_, evqb, pb⟩ := KernelPrimSpec.evalExprN_index_inv evb
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqb
      obtain rfl := cpProjTuple_eq rfl pb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inr ⟨rfl, ht.1, ht.2⟩⟩
  obtain ⟨rfl, hpair⟩ := hmid
  obtain ⟨vb1, _, evb1, hcase1⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv k1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1
  rcases hcase1 with ⟨h1, evRes⟩ | ⟨hne1, evRes⟩
  · have hb1z : b1 = 0 := by
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
      · rfl
      · exact absurd (by simpa using Value.field.inj h1) (one_ne_zero (α := F))
    subst hb1z
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evRes
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · have hb1o : b1 = 1 := by
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
      · exact absurd (by simp) hne1
      · rfl
    subst hb1o
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evRes
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem eval_cp_branch_pick {α : Type*} {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {elemCoreTy : Aiur.Ty} {R : Heap F → α → SourceValue F → Prop}
    {c : Fin 16 → α} {qs r : SourceValue F} {b0 b1 b2 b3 : Nat}
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2) {h h' : Heap F}
    (hbr : ContainerPrimSpec.RepBranch16 elemCoreTy R h c qs)
    (ev : EvalFn world (genericFnSym "ContainerPrim::branch_pick" ty)
      [qs, .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]] h r h') :
    h' = h ∧ R h (c ⟨b0 + 2 * b1 + 4 * b2 + 8 * b3, by omega⟩) r := by
  obtain ⟨q0, q1, q2, q3, rfl, hq0, hq1, hq2, hq3⟩ := hbr
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::branch_pick" "T"
      ["qs", "nib"] ((ContainerPrimSpec.cpBranchPickBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 2 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpBranchPickBody, Lower.letE, Lower.vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨vqp, hQp, evQp, k1⟩ := Backward.evalExprN_let_bind_inv body
  obtain ⟨_, vqs', vb2', vb3', ha, hb, hc, _, evqs', evb2', evb3', calP1⟩ := evalExprN_gcall3_inv evQp
  obtain ⟨rfl, hha⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqs'; subst ha
  obtain ⟨_, en2, pn2⟩ := KernelPrimSpec.evalExprN_index_inv evb2'
  obtain ⟨rfl, hhb⟩ := KernelPrimSpec.evalExprN_var_eq rfl en2; subst hb
  obtain rfl := cpProjTuple_eq rfl pn2
  obtain ⟨_, en3, pn3⟩ := KernelPrimSpec.evalExprN_index_inv evb3'
  obtain ⟨rfl, hhc⟩ := KernelPrimSpec.evalExprN_var_eq rfl en3; subst hc
  obtain rfl := cpProjTuple_eq rfl pn3
  have hInst1 : instanceName [("T", ty)] "ContainerPrim::pick4" (some [.ptr (.array (.param "T") 4)]) =
      genericFnSym "ContainerPrim::pick4" (.ptr (.array ty 4)) := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world _ (instanceName [("T", ty)] "ContainerPrim::pick4"
    (some [.ptr (.array (.param "T") 4)])) _ _ _ _ at calP1
  rw [hInst1] at calP1
  obtain ⟨hhQp, hvqp⟩ := eval_cp_pick4 w (.ptr (.array ty 4)) hb2 hb3 calP1.toEvalFn
  subst hQp
  obtain ⟨_, vqLoad, vb0', vb1', ha2, hb2h, hc2, _, evqLoad, evb0', evb1', calP2⟩ := evalExprN_gcall3_inv k1
  obtain ⟨vqp', evqp', hld⟩ := evalExprN_load_inv evqLoad
  obtain ⟨rfl, hha2⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqp'; subst ha2
  obtain ⟨_, en0, pn0⟩ := KernelPrimSpec.evalExprN_index_inv evb0'
  obtain ⟨rfl, hhb2h⟩ := KernelPrimSpec.evalExprN_var_eq rfl en0; subst hb2h
  obtain rfl := cpProjTuple_eq rfl pn0
  obtain ⟨_, en1, pn1⟩ := KernelPrimSpec.evalExprN_index_inv evb1'
  obtain ⟨rfl, hhc2⟩ := KernelPrimSpec.evalExprN_var_eq rfl en1; subst hc2
  obtain rfl := cpProjTuple_eq rfl pn1
  have hInst2 : instanceName [("T", ty)] "ContainerPrim::pick4" (some [.param "T"]) =
      genericFnSym "ContainerPrim::pick4" ty := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world _ (instanceName [("T", ty)] "ContainerPrim::pick4"
    (some [.param "T"])) _ _ _ _ at calP2
  rw [hInst2] at calP2
  have hqSel : ∀ (k : Nat) (hk : k < 4) (hqk : ContainerPrimSpec.RepQuad4Ptr elemCoreTy R h
      (fun j => c ⟨4 * k + j.1, by omega⟩) vqp),
      h' = h ∧ R h (c ⟨b0 + 2 * b1 + 4 * k, by omega⟩) r := by
    intro k hk hqk
    obtain ⟨addr, e0, e1, e2, e3, rfl, hcell, ht0, ht1, ht2, ht3, hr0, hr1, hr2, hr3⟩ := hqk
    obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell
      (by simp [ContainerPrimSpec.quadCoreTy, ht0, ht1, ht2, ht3]) hld
    obtain ⟨rfl, rfl⟩ := eval_cp_pick4 w ty hb0 hb1 calP2.toEvalFn
    refine ⟨rfl, ?_⟩
    rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
    · simpa using hr0
    · simpa [Nat.add_comm] using hr2
    · simpa [Nat.add_comm] using hr1
    · simpa [Nat.add_comm] using hr3
  rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
    rcases (by omega : b3 = 0 ∨ b3 = 1) with rfl | rfl
  · subst hvqp; simpa using hqSel 0 (by omega) hq0
  · subst hvqp; simpa using hqSel 2 (by omega) hq2
  · subst hvqp; simpa using hqSel 1 (by omega) hq1
  · subst hvqp; simpa using hqSel 3 (by omega) hq3

private theorem eval_cp_nibble_bits (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world)
    {b0 b1 : UInt8} {depth : Nat} (hd : depth < 4) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "ContainerPrim::nibble_bits" [bv b0, bv b1, .field (depth : F)] h r h') :
    h' = h ∧
    ∃ c0 c1 c2 c3 : Nat, c0 < 2 ∧ c1 < 2 ∧ c2 < 2 ∧ c3 < 2 ∧
      c0 + 2 * c1 + 4 * c2 + 8 * c3 = ContainerPrimSpec.nibble2 b0 b1 depth ∧
      r = .tuple [.field (c0 : F), .field (c1 : F), .field (c2 : F), .field (c3 : F)] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  have hfn : WorldHasFn world "ContainerPrim::nibble_bits" ["b0", "b1", "depth"]
      (ContainerPrimSpec.cpNibbleBitsBody.map (Nat.cast : Nat → F)) :=
    cpWorld_mono w List.mem_cons_self
  obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpNibbleBitsBody, Lower.matchE, Lower.letE, Lower.vE, Lower.litE,
    Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vbyte, vhi, hm, evM0, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨vdep, _, _, _, evDep, hsel0, evArm0⟩ := evalExprN_match_inv evM0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evDep
  have hbyteHi : ∃ (selB : UInt8) (hi : Nat),
      vbyte = bv selB ∧ vhi = .field (hi : F) ∧ hi < 2 ∧
      (if hi = 0 then selB.toNat % 16 else selB.toNat / 16) =
        ContainerPrimSpec.nibble2 b0 b1 depth ∧ hm = h := by
    have hne : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b → (a : F) ≠ (b : F) := fun a b ha hb hab e =>
      hab (fc.natCast_inj (by omega) (by omega) e)
    interval_cases depth
    · rcases selectArm_lit_step_loc hsel0 with ⟨_, rfl, rfl⟩ | ⟨h0, _⟩
      · rw [List.nil_append] at evArm0
        obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
        exact ⟨b0, 0, ht.1, ht.2, by omega, rfl, rfl⟩
      · exact absurd rfl h0
    · rcases selectArm_lit_step_loc hsel0 with ⟨h10, _, _⟩ | ⟨_, hsel1⟩
      · exact absurd h10 (hne 1 0 (by omega) (by omega) (by omega))
      · rcases selectArm_lit_step_loc hsel1 with ⟨_, rfl, rfl⟩ | ⟨h1, _⟩
        · rw [List.nil_append] at evArm0
          obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
          exact ⟨b0, 1, ht.1, ht.2, by omega, rfl, rfl⟩
        · exact absurd rfl h1
    · rcases selectArm_lit_step_loc hsel0 with ⟨h20, _, _⟩ | ⟨_, hsel1⟩
      · exact absurd h20 (hne 2 0 (by omega) (by omega) (by omega))
      · rcases selectArm_lit_step_loc hsel1 with ⟨h21, _, _⟩ | ⟨_, hsel2⟩
        · exact absurd h21 (hne 2 1 (by omega) (by omega) (by omega))
        · rcases selectArm_lit_step_loc hsel2 with ⟨_, rfl, rfl⟩ | ⟨h2, _⟩
          · rw [List.nil_append] at evArm0
            obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
            exact ⟨b1, 0, ht.1, ht.2, by omega, rfl, rfl⟩
          · exact absurd rfl h2
    · rcases selectArm_lit_step_loc hsel0 with ⟨h30, _, _⟩ | ⟨_, hsel1⟩
      · exact absurd h30 (hne 3 0 (by omega) (by omega) (by omega))
      · rcases selectArm_lit_step_loc hsel1 with ⟨h31, _, _⟩ | ⟨_, hsel2⟩
        · exact absurd h31 (hne 3 1 (by omega) (by omega) (by omega))
        · rcases selectArm_lit_step_loc hsel2 with ⟨h32, _, _⟩ | ⟨_, hsel3⟩
          · exact absurd h32 (hne 3 2 (by omega) (by omega) (by omega))
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_loc hsel3
            rw [List.nil_append] at evArm0
            obtain ⟨_, _, _, eva, evb, ht⟩ := KernelPrimSpec.evalExprN_tuple2_inv evArm0
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eva
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evb
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
            exact ⟨b1, 1, ht.1, ht.2, by omega, rfl, rfl⟩
  obtain ⟨selB, hi, rfl, rfl, hhi, hnibEq, rfl⟩ := hbyteHi
  obtain ⟨vbits, _, evBD, k2⟩ := Backward.evalExprN_let_bind_inv k1
  obtain ⟨_, vba, _, _, evba, calBD⟩ := evalExprN_gcall1_inv evBD
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evba
  have hInstBD : instanceName [] "UInt8::bit_decomposition" (some []) = "UInt8::bit_decomposition" := by
    simp [instanceName, Instance.symbol]
  rw [hInstBD] at calBD
  obtain ⟨rfl, bn, hbn, hbeq, rfl⟩ := w.base.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
  have hbnEq : bn = selB.toNat :=
    fc.natCast_inj (by omega) (by have := selB.toNat_lt; omega) (Value.field.inj hbeq).symm
  subst hbnEq
  obtain ⟨vhi', _, evhi', hcaseHi⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv k2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evhi'
  have hProjBit : ∀ (i : Nat), i < 8 →
      projectValue (.tuple ((List.range 8).map fun j =>
        (Value.field (((selB.toNat / 2 ^ j) % 2 : Nat) : F) : SourceValue F))) i =
        .ok (.field (((selB.toNat / 2 ^ i) % 2 : Nat) : F)) := by
    intro i hi8
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr8]; interval_cases i <;> rfl
  rcases hcaseHi with ⟨hhi0, evA⟩ | ⟨hhiNe, evA⟩
  · have hhiz : hi = 0 := by
      rcases (by omega : hi = 0 ∨ hi = 1) with rfl | rfl
      · rfl
      · exact absurd (by simpa using Value.field.inj hhi0) (one_ne_zero (α := F))
    subst hhiz
    obtain ⟨c0, c1, c2, c3, _, _, _, e0, e1, e2, e3, rfl⟩ := KernelPrimSpec.evalExprN_array4_inv evA
    obtain ⟨_, eb0, p0⟩ := KernelPrimSpec.evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb0
    rw [hProjBit 0 (by omega), Except.ok.injEq] at p0; subst p0
    obtain ⟨_, eb1, p1⟩ := KernelPrimSpec.evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb1
    rw [hProjBit 1 (by omega), Except.ok.injEq] at p1; subst p1
    obtain ⟨_, eb2, p2⟩ := KernelPrimSpec.evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb2
    rw [hProjBit 2 (by omega), Except.ok.injEq] at p2; subst p2
    obtain ⟨_, eb3, p3⟩ := KernelPrimSpec.evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb3
    rw [hProjBit 3 (by omega), Except.ok.injEq] at p3; subst p3
    have hlt256 : selB.toNat < 256 := selB.toNat_lt
    exact ⟨rfl, _, _, _, _, by omega, by omega, by omega, by omega, by simp at hnibEq; omega, rfl⟩
  · have hhio : hi = 1 := by
      rcases (by omega : hi = 0 ∨ hi = 1) with rfl | rfl
      · exact absurd rfl hhiNe
      · rfl
    subst hhio
    obtain ⟨c0, c1, c2, c3, _, _, _, e0, e1, e2, e3, rfl⟩ := KernelPrimSpec.evalExprN_array4_inv evA
    obtain ⟨_, eb0, p0⟩ := KernelPrimSpec.evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb0
    rw [hProjBit 4 (by omega), Except.ok.injEq] at p0; subst p0
    obtain ⟨_, eb1, p1⟩ := KernelPrimSpec.evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb1
    rw [hProjBit 5 (by omega), Except.ok.injEq] at p1; subst p1
    obtain ⟨_, eb2, p2⟩ := KernelPrimSpec.evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb2
    rw [hProjBit 6 (by omega), Except.ok.injEq] at p2; subst p2
    obtain ⟨_, eb3, p3⟩ := KernelPrimSpec.evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eb3
    rw [hProjBit 7 (by omega), Except.ok.injEq] at p3; subst p3
    have hlt256 : selB.toNat < 256 := selB.toNat_lt
    exact ⟨rfl, _, _, _, _, by omega, by omega, by omega, by omega, by simp at hnibEq; omega, rfl⟩

private theorem evalExprN_match_addrBucket_inv {world : World F} {d : Nat} {valTy : Generic.Ty}
    {locals : Environment F Nat} {varNm : String}
    {bNil bCons : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [("V", valTy)] locals
      (.matchValue (.load (.var varNm))
        [(.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Nil" [], bNil),
         (.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Cons"
            [.bind "ek", .bind "ev", .bind "rest"], bCons)])
      h r h') :
    ∃ v hm bs body,
      Backward.EvalExprN world d [("V", valTy)] locals (.load (.var varNm)) h v hm ∧
      selectArm world [("V", valTy)] hm v
        [(.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Nil" [], bNil),
         (.construct (.named "ContainerPrim::AddrBucket" [.param "V"]) "Cons"
            [.bind "ek", .bind "ev", .bind "rest"], bCons)] = .ok (some (bs, body)) ∧
      Backward.EvalExprN world d [("V", valTy)] (bs ++ locals) body hm r h' :=
  evalExprN_match_inv ev

private theorem evalExprN_match_radixNode_inv {world : World F} {d : Nat} {valTy : Generic.Ty}
    {locals : Environment F Nat} {varNm : String}
    {bEmpty bLeaf bBranch bBucket : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [("V", valTy)] locals
      (.matchValue (.load (.var varNm))
        [(.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Empty" [], bEmpty),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Leaf"
            [.bind "ek", .bind "ev"], bLeaf),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Branch"
            [.bind "qs"], bBranch),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Bucket"
            [.bind "es"], bBucket)])
      h r h') :
    ∃ v hm bs body,
      Backward.EvalExprN world d [("V", valTy)] locals (.load (.var varNm)) h v hm ∧
      selectArm world [("V", valTy)] hm v
        [(.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Empty" [], bEmpty),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Leaf"
            [.bind "ek", .bind "ev"], bLeaf),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Branch"
            [.bind "qs"], bBranch),
         (.construct (.named "ContainerPrim::RadixNode" [.param "V"]) "Bucket"
            [.bind "es"], bBucket)] = .ok (some (bs, body)) ∧
      Backward.EvalExprN world d [("V", valTy)] (bs ++ locals) body hm r h' :=
  evalExprN_match_inv ev

/-- **Depth-indexed step bound for `ContainerPrim::bucket_find<V>` (`C3b-2`):**
`bucketSearchSteps q es ≤ d`. -/
theorem eval_bucket_find_N_bound {α : Type*} {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {es : List (Aiur.Library.Bytes.Address × α)} {q : Aiur.Library.Bytes.Address}
      {pes pq r : SourceValue F} {h h' : Heap F},
      ContainerPrimSpec.RepAddrBucket (addrBucketEnum valTy) R h es pes → AddrRefRel h q pq →
      EvalFnN world d (genericFnSym "ContainerPrim::bucket_find" valTy) [pes, pq] h r h' →
      bucketSearchSteps q es ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro es q pes pq r h h' hes hq evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::bucket_find" "V"
        ["es", "key"] ((ContainerPrimSpec.cpBucketFindBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 16 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpBucketFindBody, Lower.matchE, Lower.vE, Lower.callE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::AddrBucket" [.param "V"]) =
        addrBucketEnum valTy := by
      simp [constructorName, addrBucketEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_addrBucket_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases hes with
    | nil _ => exact Nat.zero_le _
    | @cons _ ek evVal rest vek vev vrest hcell hek _ hrest =>
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨veq, _, evEq, hcase⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv evArm
          obtain ⟨_, vek', vq', _, _, _, evek', evq', calEq⟩ := evalExprN_gcall2_inv evEq
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evek'
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
          have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
              "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
          rw [hInstEq] at calEq
          obtain ⟨rfl, rfl⟩ := w.base.bytes_address_eq ek q vek pq _ _ _ hek hq calEq.toEvalFn
          unfold bucketSearchSteps
          rcases hcase with ⟨h1, _⟩ | ⟨hne, evRec⟩
          · have heq : ek = q := by
              by_contra h
              simp only [h, ↓reduceIte, Value.field.injEq] at h1
              exact zero_ne_one h1
            simp [heq]
          · have hne' : ek ≠ q := fun h => hne (by simp [h])
            obtain ⟨d', vr', vq'', _, _, hlt, evr', evq'', calRec⟩ := evalExprN_gcall2_inv evRec
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evr'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq''
            have hInstRec : instanceName [("V", valTy)] "ContainerPrim::bucket_find" (some [.param "V"]) =
                genericFnSym "ContainerPrim::bucket_find" valTy := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_find"
              (some [.param "V"])) _ _ _ _ at calRec
            rw [hInstRec] at calRec
            have hrec := ih d' hlt hrest hq calRec
            simp only [hne', ↓reduceIte]; omega
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Depth-indexed step bound for `ContainerPrim::bucket_insert<V>` (`C3b-2`):**
`bucketSearchSteps k es ≤ d`. -/
theorem eval_bucket_insert_N_bound {α : Type*} {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {es : List (Aiur.Library.Bytes.Address × α)}
      {k : Aiur.Library.Bytes.Address} {pes pk pv r : SourceValue F} {h h' : Heap F},
      ContainerPrimSpec.RepAddrBucket (addrBucketEnum valTy) R h es pes → AddrRefRel h k pk →
      EvalFnN world d (genericFnSym "ContainerPrim::bucket_insert" valTy) [pes, pk, pv] h r h' →
      bucketSearchSteps k es ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro es k pes pk pv r h h' hes hk evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::bucket_insert" "V"
        ["es", "key", "val"] ((ContainerPrimSpec.cpBucketInsertBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 17 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpBucketInsertBody, Lower.matchE, Lower.vE, Lower.callE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::AddrBucket" [.param "V"]) =
        addrBucketEnum valTy := by
      simp [constructorName, addrBucketEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_addrBucket_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases hes with
    | nil _ => exact Nat.zero_le _
    | @cons _ ek evVal rest vek vev vrest hcell hek _ hrest =>
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨veq, hEq, evEq, hcase⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv evArm
          obtain ⟨_, vek', vk', ha, hb, _, evek', evk', calEq⟩ := evalExprN_gcall2_inv evEq
          obtain ⟨rfl, hha⟩ := KernelPrimSpec.evalExprN_var_eq rfl evek'; subst ha
          obtain ⟨rfl, hhb⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'; subst hb
          have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
              "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
          rw [hInstEq] at calEq
          obtain ⟨rfl, hhEq⟩ := w.base.bytes_address_eq ek k vek pk _ _ _ hek hk calEq.toEvalFn
          subst hEq
          unfold bucketSearchSteps
          rcases hcase with ⟨h1, _⟩ | ⟨hne, evMiss⟩
          · have heq : ek = k := by
              by_contra h
              simp only [h, ↓reduceIte, Value.field.injEq] at h1
              exact zero_ne_one h1
            simp [heq]
          · have hne' : ek ≠ k := fun h => hne (by simp [h])
            obtain ⟨_, _, evC, _, _⟩ := evalExprN_store_inv evMiss
            cases evC with
            | construct hargs =>
              cases hargs with | cons evek'' r1 =>
              cases r1 with | cons evev'' r2 =>
              cases r2 with | cons evRec r3 =>
              cases r3
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evek''
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evev''
              obtain ⟨d', vr', vk'', vv'', _, _, _, hlt, evr', evk'', evv'', calRec⟩ :=
                evalExprN_gcall3_inv evRec
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evr'
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk''
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv''
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::bucket_insert" (some [.param "V"]) =
                  genericFnSym "ContainerPrim::bucket_insert" valTy := by
                simp [instanceName, genericFnSym, Generic.Ty.subst]
              change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_insert"
                (some [.param "V"])) _ _ _ _ at calRec
              rw [hInstRec] at calRec
              have hrec := ih d' hlt hrest hk calRec
              simp only [hne', ↓reduceIte]; omega
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

private theorem eval_addr_find_go_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {pref : Nat → Nat} {depth : Nat} {t : RadixMap α}
      {q : Aiur.Library.Bytes.Address} {p pq r : SourceValue F} {h h' : Heap F},
      RadixMap.Wf pref depth t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p → AddrRefRel h q pq →
      EvalFnN world d (genericFnSym "ContainerPrim::addr_find_go" valTy)
        [p, pq, bv q[0], bv q[1], .field (depth : F)] h r h' →
      radixSearchStepsGo depth t q ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth t q p pq r h h' hwf ht hq evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_find_go" "V"
        ["node", "key", "b0", "b1", "depth"]
        ((ContainerPrimSpec.cpAddrFindGoBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 19 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpAddrFindGoBody, Lower.matchE, Lower.letE, Lower.vE,
      Lower.addE, Lower.litE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, cpQualLoc] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::RadixNode" [.param "V"]) =
        radixNodeEnum valTy := by
      simp [constructorName, radixNodeEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_radixNode_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases t with
    | empty => exact Nat.zero_le _
    | leaf _ _ => exact Nat.zero_le _
    | branch cs =>
      obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
      change ContainerPrimSpec.RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
        (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h cs vqs at hbr
      obtain ⟨hd4, hwfCs⟩ := hwf
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm3
            subst hm3
            obtain ⟨vnib, _, evNib, k1⟩ := Backward.evalExprN_let_bind_inv evArm
            obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
              evalExprN_gcall3_inv evNib
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd'
            have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []))
              _ _ _ _ at calNib
            rw [hInstNib] at calNib
            obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
              eval_cp_nibble_bits fc w hd4 calNib.toEvalFn
            obtain ⟨vch, _, evPick, k2⟩ := Backward.evalExprN_let_bind_inv k1
            obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqs'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evnib'
            have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])]) =
                genericFnSym "ContainerPrim::branch_pick"
                  (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::branch_pick"
              (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])])) _ _ _ _ at calPick
            rw [hInstPick] at calPick
            obtain ⟨rfl, hch⟩ := eval_cp_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
            obtain ⟨d', vch', vq', vb0'', vb1'', vd'', _, _, _, _, _, hlt,
              evch', evq', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall5_inv k2
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evch'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1''
            obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := Backward.evalExprN_binary_inv evd''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd1
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev1'
            simp only [evalBinOp, Except.ok.injEq] at opa
            subst opa
            have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_find_go" (some [.param "V"]) =
                genericFnSym "ContainerPrim::addr_find_go" valTy := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_find_go"
              (some [.param "V"])) _ _ _ _ at calRec
            rw [hInstRec, show (depth : F) + ((1 : Nat) : F) = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
            have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) =
                ⟨ContainerPrimSpec.addrNibble q depth, ContainerPrimSpec.addrNibble_lt16 q depth⟩ :=
              Fin.ext hnibEq
            rw [hIdxEq] at hch
            have hrec := ih d' hlt (hwfCs _) hch hq calRec
            simp only [radixSearchStepsGo, hd4, ↓reduceIte]
            omega
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno3
    | bucket es =>
      obtain ⟨addr, ves, rfl, hcell, hes⟩ := ht
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, _⟩ | ⟨_, hsel4⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm3
          · rcases selectArm_cons_inv hsel4 with ⟨hm4, rfl⟩ | ⟨hno4, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm4
              subst hm4
              obtain ⟨d', ves', vq', _, _, hlt, eves', evq', calBF⟩ := evalExprN_gcall2_inv evArm
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eves'
              obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
              have hInstBF : instanceName [("V", valTy)] "ContainerPrim::bucket_find" (some [.param "V"]) =
                  genericFnSym "ContainerPrim::bucket_find" valTy := by
                simp [instanceName, genericFnSym, Generic.Ty.subst]
              change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_find"
                (some [.param "V"])) _ _ _ _ at calBF
              rw [hInstBF] at calBF
              have hbf := eval_bucket_find_N_bound w valTy d' hes hq calBF
              simp only [radixSearchStepsGo]; omega
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno4

/-- **Depth-indexed step bound for `ContainerPrim::addr_find<V>` (`C3b-2`):**
`radixSearchSteps t q ≤ d`. -/
theorem eval_addr_find_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {q : Aiur.Library.Bytes.Address}
    {d : Nat} {p pq r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hq : AddrRefRel h q pq)
    (evN : EvalFnN world d (genericFnSym "ContainerPrim::addr_find" valTy) [p, pq] h r h') :
    radixSearchSteps t q ≤ d := by
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_find" "V"
      ["node", "key"] ((ContainerPrimSpec.cpAddrFindBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 20 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrFindBody, Lower.vE, Lower.litE, Lower.callE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨vb0, vb1, _, evH2, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨_, vq', _, _, evq', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨rfl, htup⟩ := eval_cp_addr_head2 w hq calH2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨d', vp', vq'', vb0', vb1', v0', _, _, _, _, _, hlt,
    evp', evq'', evb0', evb1', ev0', calGo⟩ := evalExprN_gcall5_inv k1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq''
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::addr_find_go" (some [.param "V"]) =
      genericFnSym "ContainerPrim::addr_find_go" valTy := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_find_go"
    (some [.param "V"])) _ _ _ _ at calGo
  rw [hInstGo] at calGo
  have hgo := eval_addr_find_go_N_bound fc w valTy d' hwf ht hq calGo
  unfold radixSearchSteps; omega

/-- **Depth-indexed step bound for `ContainerPrim::addr_find_or_default<V>` (`C3b-2`):**
`radixSearchSteps t q ≤ d`. -/
theorem eval_addr_find_or_default_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {q : Aiur.Library.Bytes.Address}
    {d : Nat} {p pq pd r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hq : AddrRefRel h q pq)
    (evN : EvalFnN world d (genericFnSym "ContainerPrim::addr_find_or_default" valTy)
      [p, pq, pd] h r h') :
    radixSearchSteps t q ≤ d := by
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_find_or_default" "V"
      ["node", "key", "default"]
      ((ContainerPrimSpec.cpAddrFindOrDefaultBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 21 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrFindOrDefaultBody, Lower.matchE, Lower.vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨_, _, _, _, evFind, _, _⟩ := evalExprN_match_inv body
  obtain ⟨d', vp', vq', _, _, hlt, evp', evq', calFind⟩ := evalExprN_gcall2_inv evFind
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evq'
  have hInstF : instanceName [("V", valTy)] "ContainerPrim::addr_find" (some [.param "V"]) =
      genericFnSym "ContainerPrim::addr_find" valTy := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_find"
    (some [.param "V"])) _ _ _ _ at calFind
  rw [hInstF] at calFind
  have hf := eval_addr_find_N_bound fc w valTy hwf ht hq calFind
  omega

private theorem eval_addr_insert_go_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {pref : Nat → Nat} {depth : Nat} {t : RadixMap α}
      {k : Aiur.Library.Bytes.Address} {p pk pv r : SourceValue F} {h h' : Heap F},
      RadixMap.Wf pref depth t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p → AddrRefRel h k pk →
      EvalFnN world d (genericFnSym "ContainerPrim::addr_insert_go" valTy)
        [p, pk, pv, bv k[0], bv k[1], .field (depth : F)] h r h' →
      radixSearchStepsGo depth t k ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth t k p pk pv r h h' hwf ht hk evN
    have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_insert_go" "V"
        ["node", "key", "val", "b0", "b1", "depth"]
        ((ContainerPrimSpec.cpAddrInsertGoBody cpQualLoc).map (Nat.cast : Nat → F)) :=
      cpWorld_gen_at w 24 (by rw [cpGenLen_eq]; omega) rfl
    obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
    simp only [ContainerPrimSpec.cpAddrInsertGoBody, Lower.matchE, Lower.letE, Lower.vE,
      Lower.addE, Lower.litE, Lower.callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, cpQualLoc] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::RadixNode" [.param "V"]) =
        radixNodeEnum valTy := by
      simp [constructorName, radixNodeEnum, Generic.Ty.subst, Generic.Ty.toCore]
    obtain ⟨_, _, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_radixNode_inv body
    obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
    cases t with
    | empty => exact Nat.zero_le _
    | leaf _ _ => exact Nat.zero_le _
    | branch cs =>
      obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
      change ContainerPrimSpec.RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
        (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h cs vqs at hbr
      obtain ⟨hd4, hwfCs⟩ := hwf
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm3
            subst hm3
            obtain ⟨vnib, _, evNib, k1⟩ := Backward.evalExprN_let_bind_inv evArm
            obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
              evalExprN_gcall3_inv evNib
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd'
            have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []))
              _ _ _ _ at calNib
            rw [hInstNib] at calNib
            obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
              eval_cp_nibble_bits fc w hd4 calNib.toEvalFn
            obtain ⟨vold, _, evPick, k2⟩ := Backward.evalExprN_let_bind_inv k1
            obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evqs'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evnib'
            have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])]) =
                genericFnSym "ContainerPrim::branch_pick"
                  (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world _ (instanceName [("V", valTy)] "ContainerPrim::branch_pick"
              (some [.ptr (.named "ContainerPrim::RadixNode" [.param "V"])])) _ _ _ _ at calPick
            rw [hInstPick] at calPick
            obtain ⟨rfl, hold⟩ := eval_cp_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
            obtain ⟨_, _, evRec, _⟩ := Backward.evalExprN_let_bind_inv k2
            obtain ⟨d', vo', vk', vv', vb0'', vb1'', vd'', _, _, _, _, _, _, hlt,
              evo', evk', evv', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall6_inv evRec
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evo'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv'
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1''
            obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := Backward.evalExprN_binary_inv evd''
            obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evd1
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev1'
            simp only [evalBinOp, Except.ok.injEq] at opa
            subst opa
            have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [.param "V"]) =
                genericFnSym "ContainerPrim::addr_insert_go" valTy := by
              simp [instanceName, genericFnSym, Generic.Ty.subst]
            change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_insert_go"
              (some [.param "V"])) _ _ _ _ at calRec
            rw [hInstRec, show (depth : F) + ((1 : Nat) : F) = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
            have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) =
                ⟨ContainerPrimSpec.addrNibble k depth, ContainerPrimSpec.addrNibble_lt16 k depth⟩ :=
              Fin.ext hnibEq
            rw [hIdxEq] at hold
            have hrec := ih d' hlt (hwfCs _) hold hk calRec
            simp only [radixSearchStepsGo, hd4, ↓reduceIte]
            omega
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno3
    | bucket es =>
      obtain ⟨addr, ves, rfl, hcell, hes⟩ := ht
      obtain rfl := ContainerPrimSpec.loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
        · rcases selectArm_cons_inv hsel3 with ⟨hm3, _⟩ | ⟨_, hsel4⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm3
          · rcases selectArm_cons_inv hsel4 with ⟨hm4, rfl⟩ | ⟨hno4, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm4
              subst hm4
              obtain ⟨_, _, evCB, _, _⟩ := evalExprN_store_inv evArm
              cases evCB with
              | construct hargs =>
                cases hargs with | cons evBI r1 =>
                cases r1
                obtain ⟨d', ves', vk', vv', _, _, _, hlt, eves', evk', evv', calBI⟩ :=
                  evalExprN_gcall3_inv evBI
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl eves'
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv'
                have hInstBI : instanceName [("V", valTy)] "ContainerPrim::bucket_insert" (some [.param "V"]) =
                    genericFnSym "ContainerPrim::bucket_insert" valTy := by
                  simp [instanceName, genericFnSym, Generic.Ty.subst]
                change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::bucket_insert"
                  (some [.param "V"])) _ _ _ _ at calBI
                rw [hInstBI] at calBI
                have hbi := eval_bucket_insert_N_bound w valTy d' hes hk calBI
                simp only [radixSearchStepsGo]; omega
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno4

/-- **Depth-indexed step bound for `ContainerPrim::addr_insert<V>` (`C3b-2`):**
`radixSearchSteps t k ≤ d`. -/
theorem eval_addr_insert_N_bound {α : Type*} (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimSpec.ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {k : Aiur.Library.Bytes.Address}
    {d : Nat} {p pk pv r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hk : AddrRefRel h k pk)
    (evN : EvalFnN world d (genericFnSym "ContainerPrim::addr_insert" valTy) [p, pk, pv] h r h') :
    radixSearchSteps t k ≤ d := by
  have hfn : ContainerPrimSpec.WorldHasGenericFn world "ContainerPrim::addr_insert" "V"
      ["node", "key", "val"] ((ContainerPrimSpec.cpAddrInsertBody cpQualLoc).map (Nat.cast : Nat → F)) :=
    cpWorld_gen_at w 25 (by rw [cpGenLen_eq]; omega) rfl
  obtain ⟨_, body⟩ := evalFnN_generic_plain_inv hfn (by rw [Lower.isPlainExpr_map]; rfl) evN
  simp only [ContainerPrimSpec.cpAddrInsertBody, Lower.vE, Lower.litE, Lower.callE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQualLoc] at body
  obtain ⟨vb0, vb1, _, evH2, k1⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv body
  obtain ⟨_, vk', _, _, evk', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk'
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨rfl, htup⟩ := eval_cp_addr_head2 w hk calH2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨d', vp', vk'', vv', vb0', vb1', v0', _, _, _, _, _, _, hlt,
    evp', evk'', evv', evb0', evb1', ev0', calGo⟩ := evalExprN_gcall6_inv k1
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evp'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evk''
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evv'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb0'
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq rfl evb1'
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [.param "V"]) =
      genericFnSym "ContainerPrim::addr_insert_go" valTy := by
    simp [instanceName, genericFnSym, Generic.Ty.subst]
  change EvalFnN world d' (instanceName [("V", valTy)] "ContainerPrim::addr_insert_go"
    (some [.param "V"])) _ _ _ _ at calGo
  rw [hInstGo] at calGo
  have hgo := eval_addr_insert_go_N_bound fc w valTy d' hwf ht hk calGo
  unfold radixSearchSteps; omega

/-! ### Section 8.2: All 24 `BytesPrim` / `Blake3` / `CodecPrim` / `ContainerPrim` `BigBoundSoundRelative` Theorems -/

/-- 1. `BigBoundSoundRelative` for `ixvm.bytes.digest_words_eq` (`BytesPrim::digest_words_eq`, O(1)). -/
theorem bytesPrim_digest_words_eq_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip aNm bNm : String}
    {slope slack : Nat} {rBool : Rep} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
          .ok (LBool.firBool (decide (nsA = nsB))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_digest_words_eq_bigBoundCallRel fc hbp hslots hlay LBool hab hbFresh hwf hParam hRet
    (fun _ cA cB nsA nsB hA hB hlA hlB hbA hbB =>
      let ⟨k, hk, hrun⟩ := hBody cA cB nsA nsB hA hB hlA hlB hbA hbB
      ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 2. `BigBoundSoundRelative` for `ixvm.bytes.byte_crumbs4` (`BytesPrim::byte_crumbs4`, O(1)). -/
theorem bytesPrim_byte_crumbs4_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat), n < 256 →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n)] =
          .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_byte_crumbs4_bigBoundCallRel fc hbp hslots hlay hIn hwf hParam hRet
    (fun _ n hn => let ⟨k, hk, hrun⟩ := hBody n hn; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 3. `BigBoundSoundRelative` for `ixvm.bytes.digest_to_stream` (`BytesPrim::digest_to_stream`, O(1)). -/
theorem bytesPrim_digest_to_stream_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (bytesPrim_digest_to_stream_bigBoundCallRel fc hchk hslots hlay sOut hwf hParam hRet
    (fun _ c' ws hk => let ⟨k, hkl, hrun⟩ := hBody c' ws hk; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 4. `BigBoundSoundRelative` for `ixvm.bytes.prepend_digest` (`BytesPrim::prepend_digest`, O(1)). -/
theorem bytesPrim_prepend_digest_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip dNm tNm : String}
    {slope slack : Nat} {rTail rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (bytesPrim_prepend_digest_bigBoundCallRel fc hchk hslots hlay sIn sOut hdt htFresh hwf hParam hRet
    (fun _ c' ws vT tailBs hk hfb =>
      let ⟨k, hkl, hrun⟩ := hBody c' ws vT tailBs hk hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 5. `BigBoundSoundRelative` for `blake3.hash_leaf33` (`BytesPrim::blake3_hash_leaf33`, O(1)). -/
theorem bytesPrim_blake3_hash_leaf33_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip dNm : String}
    {slope slack : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_blake3_hash_leaf33_bigBoundCallRel fc hbp hslots hIn hOut hwf hParam hRet
    (fun _ c' ws hk => let ⟨k, hkl, hrun⟩ := hBody c' ws hk; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 6. `BigBoundSoundRelative` for `blake3.hash_node65` (`BytesPrim::blake3_hash_node65`, O(1)). -/
theorem bytesPrim_blake3_hash_node65_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip lNm rNm : String}
    {slope slack : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel
            ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_blake3_hash_node65_bigBoundCallRel fc hbp hslots hL hR hOut hlr hrFresh hwf hParam hRet
    (fun _ cL' cR' wsL wsR hkL hkR =>
      let ⟨k, hkl, hrun⟩ := hBody cL' cR' wsL wsR hkL hkR; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 7. `BigBoundSoundRelative` for `blake3.hash_proj` (`BytesPrim::blake3_hash_proj`, O(1)). -/
theorem bytesPrim_blake3_hash_proj_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId}
    {chip tbNm iNm hcNm cNm bNm : String} {slope slack : Nat}
    {rTb rI rHc rC : Rep} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn s.world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
           .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
           firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (bytesPrim_blake3_hash_proj_bigBoundCallRel fc hchk hslots hIn hOut hRepTb hRepI hRepHc hRepC
    hNodup hFresh hwf hParam hRet
    (fun _ tb ib cb hasCidx c' ws hk =>
      let ⟨k, hkl, hrun⟩ := hBody tb ib cb hasCidx c' ws hk; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 7b. `BigBoundSoundRelative` for `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, O(1)). -/
theorem bytesPrim_pack_16bytes_mod_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16) (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
            (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
          .ok (firQuad4 cOut
            (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
            (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
            (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
            (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_pack_16bytes_mod_bigBoundCallRel fc hbp hslots hlay hPLen hPND hRLen hRIns hwf hParam hRet
    (fun _ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
      let ⟨k, hk, hrun⟩ := hBody b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 7c. `BigBoundSoundRelative` for `b2m16.compress64` (`BytesPrim::b2m16_compress64`, O(1)). -/
theorem bytesPrim_b2m16_compress64_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String} {slope slack : Nat}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
        (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
      cHL'.key = cHL.key → cHH'.key = cHH.key →
      cM0'.key = cM0.key → cM1'.key = cM1.key → cM2'.key = cM2.key → cM3'.key = cM3.key →
      tLoN < natLimit → tHiN < natLimit → isLastN < natLimit →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
          , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
          , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
          , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
          , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
          , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
          , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] =
          .ok (firAddr64 cOut cLo cHi
            (Cryptix.CertiBlake2b.compress
              (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
              (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  (bytesPrim_b2m16_compress64_bigBoundCallRel fc hbp hslots
    hHL hHH hM0 hM1 hM2 hM3 hOut hRepTL hRepTH hRepIL hNodup hFresh hwf hParam hRet
    (fun _ cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
      hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast =>
      let ⟨k, hk, hrun⟩ := hBody cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
        hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast
      ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 8. **Legacy `blake3.hash` Stream Template (`IxVMIO::address_to_stream`):**
Legacy `BigBoundSoundRelative` template matching the zero-copy `IxVMIO::address_to_stream`
fallback (`CompressionIntrinsics.lean:798-799`). Note: this template takes an explicit universal
`hNative` hypothesis (`∀ v0 bytes, ... → Blake3.Pure.NativeInput bytes`), which is unprovable
for unbounded `List UInt8` inputs (`C3d-4`). For the sound certified-linker template matching
`CompressionIntrinsics.lean:791-794` (`Blake3::address_to_fields` + `fields32ToDataByteListExpr`)
with zero false `hNative` hypothesis, use `blake3_hash_certified_bigBoundSoundRelative` or
`blake3_hash_certified_bigBoundSoundRelativeBelow` in Section 9. -/
theorem blake3_hash_stream_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rIn rOut : Rep}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hix : WitnessIO.IxVMIOWorld s.world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr (.call "IxVMIO::address_to_stream" (some [])
        [.call "Blake3::digest_bytes" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = rOut)
    (hNative : ∀ v0 bytes, sIn.firBytes v0 bytes → Blake3.Pure.NativeInput bytes)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      Blake3.Pure.NativeInput bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (sOut.firOut (Blake3.Pure.digest bytes).toList))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧
        Blake3.Pure.NativeInput bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        v = sOut.firOut (Blake3.Pure.digest bytes).toList)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hnat, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hnat hlen)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplain : isPlainExpr (sOut.wrapExpr (.call "IxVMIO::address_to_stream" (some [])
      [.call "Blake3::digest_bytes" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])) = true :=
    sOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1, evA2SExpr, hWrap⟩ := sOut.eval_wrapN d' [(argNm, _)] _ evBody
  obtain ⟨_, vDig, h2, _, evDigExpr, calA2S⟩ := evalExprN_call1_inv evA2SExpr
  obtain ⟨_, vHash, h3, _, evHashExpr, calDig⟩ := evalExprN_call1_inv evDigExpr
  obtain ⟨dHash, vStream, h4, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHashExpr
  obtain ⟨_, bytes, hfb, hStream⟩ :=
    sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have h1 := eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hnat := hNative _ bytes hfb
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hnat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes calDig.toEvalFn
  rw [hdig] at calA2S
  obtain ⟨_, hOutStream⟩ :=
    WitnessIO.ixvmIo_address_to_stream_sound hix (by simp) calA2S.toEvalFn
  obtain ⟨_, htvrOut⟩ := hWrap _ hOutStream
  rw [hRet]
  exact ⟨sOut.firOut (Blake3.Pure.digest bytes).toList,
    ⟨_, bytes, rfl, hfb, hnat, hLenBound, rfl⟩, htvrOut⟩

/-- 9. **Legacy `blake3.hash_words` Template (`BoundLink.blake3HashWordsBody`):**
Legacy `BigBoundSoundRelative` template matching a bare `.var argNm` input stream and taking an
explicit universal `NativeInput` hypothesis inside `hInput` (`C3d-4`). For the sound
certified-linker template matching `CompressionIntrinsics.lean:809-812` (`StreamInBridge` +
`WitnessIO.fields8ToDigestWordsExpr`) with zero false `NativeInput` hypothesis, use
`blake3_hash_words_certified_bigBoundSoundRelative` or
`blake3_hash_words_certified_bigBoundSoundRelativeBelow` in Section 9. -/
theorem blake3_hash_words_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hwf : WorldHasFn s.world chip [argNm]
      (BoundLink.blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) argNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Blake3Spec.Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes)
    (hBody : ∀ d' v0 bytes, firBytes v0 bytes → Blake3.Pure.NativeInput bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ firBytes v0 bytes ∧ Blake3.Pure.NativeInput bytes ∧
        bytes.length ≤ 64 * (d' + 1) ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hnat, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hnat hlen)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 t0 =>
  cases t0
  obtain ⟨bytes, hfb, hstr, hnat⟩ := hInput v0 w0 h htvr0
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf
    (BoundLink.isPlainExpr_blake3HashWordsBody dOut (ctorNameOf idx cOut.key) _ argNm) evN
  unfold BoundLink.blake3HashWordsBody at evBody
  obtain ⟨_, h1, evCall, evNode⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, _, _, _, evHashExpr, calPack⟩ := evalExprN_call1_inv evCall
  obtain ⟨dHash, _, _, hltHash, evVar, calHash⟩ := evalExprN_call1_inv evHashExpr
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := w0) (by simp) evVar
  have hLen : bytes.length ≤ 64 * (d' + 1) := by
    have h1 := eval_blake3_hash_N_bound lib hstr calHash
    omega
  obtain ⟨_, rfl, _⟩ :=
    BoundLink.blake3_hash_pack_digest_eval hb3 hstr hnat calHash.toEvalFn calPack.toEvalFn
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  have hNodeEval : ∀ {hA hB : Heap F} {rN : SourceValue F},
      EvalExpr s.world [] [("_b3_out", .tuple xs), (argNm, w0)]
        (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
          ((List.range 8).map fun i => .index (.var "_b3_out") i)) hA rN hB →
      hB = hA ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) xs := by
    intro hA hB rN evC
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    have hidx : ∀ (is : List Nat) {vs : List (SourceValue F)} {hX hY : Heap F},
        (∀ i ∈ is, i < xs.length) →
        EvalArgs s.world [] [("_b3_out", .tuple xs), (argNm, w0)]
          (is.map fun i => Aiur.Generic.Expr.index (.var "_b3_out") i) hX vs hY →
        hY = hX ∧ vs = is.map fun i => xs.getD i (.tuple []) := by
      intro is
      induction is with
      | nil => intro _ _ _ _ ha; cases ha; exact ⟨rfl, rfl⟩
      | cons i rest ih =>
        intro _ _ _ hlt ha
        cases ha with | cons hd tl =>
        obtain ⟨_, evV, hproj⟩ := evalExpr_index_inv hd
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evV
        have hi : i < xs.length := hlt i List.mem_cons_self
        simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure,
          Except.ok.injEq] at hproj
        subst hproj
        obtain ⟨rfl, rfl⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) tl
        simp [List.getD_eq_getElem?_getD, hi]
    obtain ⟨rfl, rfl⟩ := hidx (List.range 8) (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
    refine ⟨rfl, congrArg (Aiur.Value.construct (dataQName dOut) (ctorNameOf idx cOut.key)) ?_⟩
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hRet]
  cases hptr : dataIsPtr P cert (scanFeatures P) dOut with
  | false =>
    simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
    obtain ⟨rfl, rfl⟩ := hNodeEval evNode.toEvalExpr
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
      ⟨v0, bytes, rfl, hfb, hnat, hLen, rfl⟩,
      TVR_firDigestWords_unboxed hlay hptr _ (Aiur.Library.Blake3.hashModel bytes)⟩
  | true =>
    simp only [hptr, ↓reduceIte] at evNode
    obtain ⟨_, hm, evC, rfl, rfl⟩ := evalExpr_store_inv evNode.toEvalExpr
    obtain ⟨heqH, rfl⟩ := hNodeEval evC
    subst hm
    have hat : (h1 ++ [.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs])[h1.length]? =
        some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by simp
    have htvrOut := TVR_firDigestWords_boxed hlay hptr _ (Aiur.Library.Blake3.hashModel bytes) hat
    exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
      ⟨v0, bytes, rfl, hfb, hnat, hLen, rfl⟩, by simpa [Value.type] using htvrOut⟩

/-- 10. `BigBoundSoundRelative` for `ixvm.codec.read_tag0` (`IxCodec::read_tag0`, O(1)). -/
theorem codecPrim_read_tag0_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_tag0_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 11. `BigBoundSoundRelative` for `ixvm.codec.read_tag2` (`IxCodec::read_tag2`, O(1)). -/
theorem codecPrim_read_tag2_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_tag2_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 12. `BigBoundSoundRelative` for `ixvm.codec.read_tag4` (`IxCodec::read_tag4`, O(1)). -/
theorem codecPrim_read_tag4_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_tag4_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 13. `BigBoundSoundRelative` for `ixvm.codec.read_u64_le` (`IxCodec::read_u64_le`, O(1)). -/
theorem codecPrim_read_u64_le_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip nNm sNm : String}
    {slope slack : Nat} {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match decodeU64LE n bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_u64_le_bigBoundCallRel fc hchk hslots sIn sOut L hns hwf hParam hRet
    (fun _ n vS bs hnLt hfb => let ⟨k, hk, hrun⟩ := hBody n vS bs hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 14. `BigBoundSoundRelative` for `ixvm.codec.read_addr32` (`IxCodec::read_addr32`, O(1)). -/
theorem codecPrim_read_addr32_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip sNm : String}
    {slope slack : Nat} {rIn rOk rRest : Rep} {dOut idx dWords idxW bW : Nat}
    {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_read_addr32_bigBoundCallRel fc hchk hslots sIn sOut L hwf hParam hRet
    (fun _ v0 bs hfb => let ⟨k, hk, hrun⟩ := hBody v0 bs hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 15. **Depth-Indexed `ixvm.codec.read_bytes_slice` (`C3b-2`):**
`BigBoundSoundRelative` for `IxCodec::read_bytes_slice`, exposing the `EvalFnN`-derived
input-size bound `Nat.min n bs.length ≤ 8 * (d' + 1)` directly inside `hBody`. -/
theorem codecPrim_read_bytes_slice_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip nNm sNm : String}
    {slope slack : Nat} {bIn : Nat} {rIn rOk rSlice rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      Nat.min n bs.length ≤ 8 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := CodecPrimSpec.codecPrimWorld_of_check hchk
  have hc := CodecPrimContracts.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        Nat.min n bs.length ≤ 8 * (d' + 1) ∧
        v = match takeBytesSlice n bs with
            | some (slBs, restBs) =>
              .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
            | none =>
              .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hmin, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb hmin)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  have hplain : isPlainExpr
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"] : Aiur.Generic.Expr F) = true := by
    have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
    have hSl := sSlice.isPlain_wrap (.var "_c_sl") rfl
    have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hSl, hRest]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vOk, vSl, vRest, h1, evCall, evPost⟩ :
      ∃ vOk vSl vRest h1,
        Backward.EvalExprN s.world d' [] [(nNm, .field (n : F)), (sNm, _)]
          (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm])
          h (.tuple [vOk, vSl, vRest]) h1 ∧
        EvalExpr s.world [] [("_c_ok", vOk), ("_c_sl", vSl), ("_c_rest", vRest),
            (nNm, .field (n : F)), (sNm, _)]
          (.letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
           .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
           .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
           .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
             [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]) h1 r h' := by
    cases evBody with
    | letValue evC hm evR =>
      rename_i inp _ _
      cases inp with
      | tuple xs =>
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
          simp [World.matchPattern, matchPatternWith, matchListWith] at hm
        subst hm
        exact ⟨a, b, c, _, evC, evR.toEvalExpr⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm
  obtain ⟨dSub, vn, sPtr, _, hS1, hltSub, evN', evUnwrap, calSlice⟩ :=
    KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := .field (n : F)) (by simp) evN'
  obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
    (by simp [beq_false_of_ne hns]) htvrS evUnwrap.toEvalExpr
  have hMinBound : Nat.min n bs.length ≤ 8 * (d' + 1) := by
    have hB := eval_read_bytes_slice_N_bound fc w dSub hnLt hStr calSlice
    exact Nat.le_trans hB (by omega)
  obtain ⟨ext1, hDec⟩ := hc.read_bytes_slice n bs sPtr hS1 _ h1 hnLt hStr calSlice.toEvalFn
  have hBuild : ∀ (ok : Bool) (slBs restBs : List UInt8) (slPtr restPtr : SourceValue F),
      vOk = .field (if ok then (1 : F) else 0) → vSl = slPtr → vRest = restPtr →
      ByteStreamRel h1 slBs slPtr → ByteStreamRel h1 restBs restPtr →
      TVR P cert (scanFeatures P) h' (.data dOut)
        (.ctor cOut [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs]) r := by
    intro ok slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr
    subst hvOk; subst hvSl; subst hvRest
    obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
    obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨wSl, h2, evSl, evPost3⟩ := evalExpr_let_bind_inv evPost2
    obtain ⟨_, _, evVarSl, hWrapSl⟩ := sSlice.eval_wrap _ _ evSl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarSl
    obtain ⟨ext2, htvrSl⟩ := hWrapSl slBs hSlStr
    obtain ⟨wRest, h3, evRest, evC⟩ := evalExpr_let_bind_inv evPost3
    obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
    obtain ⟨ext3, htvrRest⟩ := hWrapRest restBs (ByteStreamRel.mono ext2 hRestStr)
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a2
    have hFields : TVRDataFields P cert (scanFeatures P) h3 dOut [L.sOk, L.sSlice, L.sRest]
        [L.okL.firBool ok, sSlice.firOut slBs, sRest.firOut restBs] [wOk, wSl, wRest] :=
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
        (by rw [L.hOkRep]; exact htvrOk.extend (ext2.trans ext3)) <|
      .consInline (by rw [L.hSliceRep]; exact L.hSliceFieldNoPtr)
        (by rw [L.hSliceRep]; exact htvrSl.extend ext3) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
        (by rw [L.hRestRep]; exact htvrRest) .nil
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
      (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
  rw [hRet]
  cases hD : takeBytesSlice n bs with
  | none =>
    rw [hD] at hDec
    obtain ⟨emptyPtr, hEmptyStr, hTup⟩ := hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild false [] bs emptyPtr sPtr hvOk hvSl hvRest hEmptyStr (ByteStreamRel.mono ext1 hStr)⟩
  | some p =>
    rcases p with ⟨slBs, restBs⟩
    rw [hD] at hDec
    obtain ⟨slPtr, restPtr, hSlStr, hRestStr, hTup⟩ := hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hvOk, hvSl, hvRest⟩ := hTup
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild true slBs restBs slPtr restPtr hvOk hvSl hvRest hSlStr hRestStr⟩

/-- 16. **Depth-Indexed `ixvm.codec.skip_bytes_n` (`C3b-2`):**
`BigBoundSoundRelative` for `IxCodec::skip_bytes_n`, exposing the `EvalFnN`-derived
input-size bound `Nat.min n bs.length ≤ 8 * (d' + 1)` directly inside `hBody`. -/
theorem codecPrim_skip_bytes_n_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip nNm sNm : String}
    {slope slack : Nat} {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      Nat.min n bs.length ≤ 8 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := CodecPrimSpec.codecPrimWorld_of_check hchk
  have hc := CodecPrimContracts.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
        n < natLimit ∧ vs = [.lit (.nat n), vS] ∧ sIn.firBytes vS bs ∧
        Nat.min n bs.length ≤ 8 * (d' + 1) ∧
        v = match skipBytesN n bs with
            | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
            | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hmin, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb hmin)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vS _ _ _ htvrS t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  have hplain : isPlainExpr
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"] : Aiur.Generic.Expr F) = true := by
    have hOk := L.okL.isPlain_wrapExpr (F := F) (e := .var "_c_ok") rfl
    have hRest := sRest.isPlain_wrap (.var "_c_rest") rfl
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hOk, hRest]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vOk, vRest, h1, evCall, evPostN⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv evBody
  have evPost := evPostN.toEvalExpr
  obtain ⟨dSub, vn, sPtr, _, hS1, hltSub, evN', evUnwrap, calSkip⟩ :=
    KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := .field (n : F)) (by simp) evN'
  obtain ⟨_, bs, hfb, hStr⟩ := sIn.eval_unwrap sNm _
    (by simp [beq_false_of_ne hns]) htvrS evUnwrap.toEvalExpr
  have hMinBound : Nat.min n bs.length ≤ 8 * (d' + 1) := by
    have hB := eval_skip_bytes_n_N_bound fc w dSub hnLt hStr calSkip
    exact Nat.le_trans hB (by omega)
  obtain ⟨rfl, hDec⟩ := hc.skip_bytes_n n bs sPtr hS1 _ h1 hnLt hStr calSkip.toEvalFn
  have hBuild : ∀ (ok : Bool) (restBs : List UInt8) (restPtr : SourceValue F),
      vOk = .field (if ok then (1 : F) else 0) → vRest = restPtr →
      ByteStreamRel h1 restBs restPtr →
      TVR P cert (scanFeatures P) h' (.data dOut)
        (.ctor cOut [L.okL.firBool ok, sRest.firOut restBs]) r := by
    intro ok restBs restPtr hvOk hvRest hRStr
    subst hvOk; subst hvRest
    obtain ⟨wOk, _, evOk, evPost2⟩ := evalExpr_let_bind_inv evPost
    obtain ⟨_, _, evVarOk, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarOk
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨wRest, h2, evRest, evC⟩ := evalExpr_let_bind_inv evPost2
    obtain ⟨_, _, evVarRest, hWrapRest⟩ := sRest.eval_wrap _ _ evRest
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVarRest
    obtain ⟨ext2, htvrRest⟩ := hWrapRest restBs hRStr
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl a1
    have hFields : TVRDataFields P cert (scanFeatures P) h2 dOut [L.sOk, L.sRest]
        [L.okL.firBool ok, sRest.firOut restBs] [wOk, wRest] :=
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut)
        (by rw [L.hOkRep]; exact htvrOk.extend ext2) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr)
        (by rw [L.hRestRep]; exact htvrRest) .nil
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq
      (by simp [L.arityEq]) (by simp [L.arityEq]) hFields
  rw [hRet]
  cases hD : skipBytesN n bs with
  | none =>
    rw [hD] at hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hDec
    obtain ⟨hvOk, hvRest⟩ := hDec
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild false bs sPtr hvOk hvRest hStr⟩
  | some restBs =>
    rw [hD] at hDec
    obtain ⟨restPtr, hRStr, hTup⟩ := hDec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨hvOk, hvRest⟩ := hTup
    exact ⟨_, ⟨n, vS, bs, hnLt, rfl, hfb, hMinBound, by simp [hD]⟩,
      hBuild true restBs restPtr hvOk hvRest hRStr⟩

/-- 17. `BigBoundSoundRelative` for `ixvm.codec.write_u32_le` (`IxCodec::write_u32_le`, O(1)). -/
theorem codecPrim_write_u32_le_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip wNm tNm : String}
    {slope slack : Nat} {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_write_u32_le_bigBoundCallRel fc hchk hslots sIn sOut hwt hwf hParam hRet
    (fun _ n vT tailBs hnLt hfb => let ⟨k, hk, hrun⟩ := hBody n vT tailBs hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 18. `BigBoundSoundRelative` for `ixvm.codec.write_tag0` (`IxCodec::write_tag0`, O(1)). -/
theorem codecPrim_write_tag0_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip vNm tNm : String}
    {slope slack : Nat} {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeTagN0 n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_write_tag0_bigBoundCallRel fc hchk hslots sIn sOut hvt hwf hParam hRet
    (fun _ n vT tailBs hnLt hfb => let ⟨k, hk, hrun⟩ := hBody n vT tailBs hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 19. `BigBoundSoundRelative` for `ixvm.codec.write_tag4` (`IxCodec::write_tag4`, O(1)). -/
theorem codecPrim_write_tag4_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip fNm vNm tNm : String}
    {slope slack : Nat} {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn s.world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      fl < 16 → n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat fl), .lit (.nat n), vTail] =
          .ok (sOut.firOut (encodeTagN4 fl n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (codecPrim_write_tag4_bigBoundCallRel fc hchk hslots sIn sOut hNodup hwf hParam hRet
    (fun _ fl n vT tailBs hflLt hnLt hfb =>
      let ⟨k, hk, hrun⟩ := hBody fl n vT tailBs hflLt hnLt hfb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 20. `BigBoundSoundRelative` for `ixvm.map.addr_empty<valTy>` (`ContainerPrim::addr_empty`, O(1)). -/
theorem containerPrim_addr_empty_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip : String}
    {slope slack : Nat} {rMap rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn s.world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [] = .ok (mB.firMapOut .empty))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack :=
  (containerPrim_addr_empty_bigBoundCallRel fc hchk hslots mB hwf hParam hRet
    (fun _ => let ⟨k, hk, hrun⟩ := hBody; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 21. **Depth-Indexed `ixvm.map.addr_insert<valTy>` (`C3b-2`):**
`BigBoundSoundRelative` for `ContainerPrim::addr_insert`, exposing the `EvalFnN`-derived
radix + bucket traversal step bound `radixSearchSteps t k ≤ d'` directly inside `hBody`. -/
theorem containerPrim_addr_insert_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm vNm : String}
    {slope slack : Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ d' vMap vKey vVal t t' k,
      mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      (∀ q, t'.find q = if q = k then some vVal else t.find q) →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey, vVal] = .ok (mB.firMapOut t'))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey vVal t t' k,
        vs = [vMap, vKey, vVal] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = mB.firMapOut t' ∧
        ∀ q, t'.find q = if q = k then some vVal else t.find q)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, vV, t, t', k, hvs, hfm, hfa, hst, hv, hFindEq⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vV t t' k hfm hfa hst hFindEq)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2 with | @cons _ _ vV _ wV _ htvrV t3 =>
  cases t3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  obtain ⟨⟨hmk, hmv⟩, hkv, _⟩ := hNodup
  have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
      [.var mNm, kB.keyExpr kNm, .var vNm])) = true :=
    kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨dSub, pm, pk, pv, _, h2, _, hltSub, evM, evK, evV, calIns⟩ := evalExprN_gcall3_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  have hLookV : (extEnv ++ [(mNm, wM), (kNm, wK), (vNm, wV)]).find? (·.1 == vNm) = some (vNm, wV) := by
    rw [find?_behind_extEnv hBound hvFresh]
    simp [beq_false_of_ne hmv, beq_false_of_ne hkv]
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookV evV
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert rVal
  have hInst : instanceName [] "ContainerPrim::addr_insert" (some [valTy]) =
      genericFnSym "ContainerPrim::addr_insert" valTy := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calIns
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_insert_N_bound fc w valTy hwfT (hRepT.mono hMono ext1) hAddr calIns
    omega
  obtain ⟨t', _, hRepT', hwfT', hFindEq⟩ := hc.addr_insert valTy
    (fun h v w => TVR P cert (scanFeatures P) h rVal v w) hMono pref t k vV wM pk wV h2 r h'
    hwfT (hRepT.mono hMono ext1) hAddr (htvrV.extend ext1) calIns.toEvalFn
  rw [hRet]
  exact ⟨mB.firMapOut t', ⟨vM, vK, vV, t, t', k, rfl, hfm, hfa, hSteps, rfl, hFindEq⟩,
    mB.ofRadix h' pref t' r hwfT' hRepT'⟩

/-- 22. **Depth-Indexed `ixvm.map.addr_find<valTy>` (`C3b-2`):**
`BigBoundSoundRelative` for `ContainerPrim::addr_find`, exposing `radixSearchSteps t k ≤ d'`
directly inside `hBody`. -/
theorem containerPrim_addr_find_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {slope slack : Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey] = .ok (oL.firOption (t.find k)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey t k, vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = oL.firOption (t.find k))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hst, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa hst)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2
  have hplain : isPlainExpr (kB.wrapKey kNm (oL.wrapExpr valTy
      (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))) = true :=
    kB.isPlain_wrap _ _ (oL.isPlain_wrapExpr valTy (by simp [isPlainExpr, isPlainList, kB.isPlain_key]))
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evOptN, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨vRaw, hRaw, evCall, hWrapOpt⟩ := oL.eval_wrapExprN_inv valTy evOptN
  obtain ⟨dSub, pm, pk, _, h2, hltSub, evM, evK, calFind⟩ := evalExprN_gcall2_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert rVal
  have hInst : instanceName [] "ContainerPrim::addr_find" (some [valTy]) =
      genericFnSym "ContainerPrim::addr_find" valTy := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calFind
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_find_N_bound fc w valTy hwfT (hRepT.mono hMono ext1) hAddr calFind
    omega
  obtain ⟨rfl, hOptRep⟩ := hc.addr_find valTy
    (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k wM pk h2 vRaw hRaw
    hwfT (hRepT.mono hMono ext1) hAddr calFind.toEvalFn
  obtain ⟨_, hOptTvr⟩ := hWrapOpt (t.find k) hOptRep
  rw [hRet]
  exact ⟨oL.firOption (t.find k), ⟨vM, vK, t, k, rfl, hfm, hfa, hSteps, rfl⟩, hOptTvr⟩

/-- 23. **Depth-Indexed 3-Arg `ixvm.map.addr_find_or_default<valTy>` (`C3b-2`):**
`BigBoundSoundRelative` for 3-arg `ContainerPrim::addr_find_or_default`, exposing
`radixSearchSteps t k ≤ d'` directly inside `hBody`. -/
theorem containerPrim_addr_find_or_default_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm dNm : String}
    {slope slack : Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal)
    (hBody : ∀ d' vMap vKey vDef t k, mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey, vDef] = .ok ((t.find k).getD vDef))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey vDef t k, vs = [vMap, vKey, vDef] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = (t.find k).getD vDef)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, vD, t, k, hvs, hfm, hfa, hst, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vD t k hfm hfa hst)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2 with | @cons _ _ vD _ wD _ htvrD t3 =>
  cases t3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  obtain ⟨⟨hmk, hmd⟩, hkd, _⟩ := hNodup
  have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
      (some [valTy]) [.var mNm, kB.keyExpr kNm, .var dNm])) = true :=
    kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨dSub, pm, pk, pd, _, h2, _, hltSub, evM, evK, evD, calFind⟩ := evalExprN_gcall3_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  have hLookD : (extEnv ++ [(mNm, wM), (kNm, wK), (dNm, wD)]).find? (·.1 == dNm) = some (dNm, wD) := by
    rw [find?_behind_extEnv hBound hdFresh]
    simp [beq_false_of_ne hmd, beq_false_of_ne hkd]
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookD evD
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert rVal
  have hInst : instanceName [] "ContainerPrim::addr_find_or_default" (some [valTy]) =
      genericFnSym "ContainerPrim::addr_find_or_default" valTy := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calFind
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_find_or_default_N_bound fc w valTy hwfT (hRepT.mono hMono ext1) hAddr calFind
    omega
  obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default valTy
    (fun h v w => TVR P cert (scanFeatures P) h rVal v w) pref t k vD wM pk wD h2 r h'
    hwfT (hRepT.mono hMono ext1) hAddr (htvrD.extend ext1) calFind.toEvalFn
  rw [hRet]
  exact ⟨(t.find k).getD vD, ⟨vM, vK, vD, t, k, rfl, hfm, hfa, hSteps, rfl⟩, htvrOut⟩

/-- 24. **Depth-Indexed 2-Arg Zero-Default `ixvm.map.addr_find_or_default<Field>` (`C3b-2`):**
`BigBoundSoundRelative` for `addrNatLookup`, exposing `radixSearchSteps t k ≤ d'` inside `hBody`. -/
theorem containerPrim_addr_find_or_zero_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {slope slack : Nat} {rMap rKey : Rep} {bVal : Nat}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      radixSearchSteps t k ≤ d' →
      ∃ kFuel, kFuel ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P kFuel g [vMap, vKey] = .ok ((t.find k).getD (.lit (.nat 0))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan s.world g chip slope slack := by
  have w := ContainerPrimSpec.containerPrimWorld_of_check fc hchk
  have hc := ContainerPrimContracts.ofWorld fc w
  refine BigBoundSoundRelative.ofChipSpecN (firSpec := fun d' vs v =>
      ∃ vMap vKey t k, vs = [vMap, vKey] ∧ mB.firMap vMap t ∧ kB.firAddr vKey k ∧
        radixSearchSteps t k ≤ d' ∧ v = (t.find k).getD (.lit (.nat 0)))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hst, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa hst)
    hRed
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vM _ wM _ htvrM t1 =>
  cases t1 with | @cons _ _ vK _ wK _ htvrK t2 =>
  cases t2
  have hplain : isPlainExpr (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default"
      (some [.field]) [.var mNm, kB.keyExpr kNm, .literal (0 : F)])) = true :=
    kB.isPlain_wrap _ _ (by simp [isPlainExpr, isPlainList, kB.isPlain_key])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨extEnv, hBound, evCall, hKeyEval⟩ := kB.eval_wrapN d' kNm _ _
    (by simp [beq_false_of_ne hmk]) htvrK evBody
  obtain ⟨dSub, pm, pk, pd, _, h2, h3, hltSub, evM, evK, ev0, calFind⟩ := evalExprN_gcall3_inv evCall
  have hLookM : (extEnv ++ [(mNm, wM), (kNm, wK)]).find? (·.1 == mNm) = some (mNm, wM) := by
    rw [find?_behind_extEnv hBound hmFresh]; simp
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLookM evM
  obtain ⟨ext1, k, hfa, hAddr⟩ := hKeyEval pk h2 evK.toEvalExpr
  obtain ⟨rfl, h3Eq⟩ := Backward.evalExprN_literal_inv ev0
  rw [h3Eq] at calFind
  obtain ⟨pref, t, hfm, hwfT, hRepT⟩ := mB.toRadix h vM wM htvrM
  have hMono := TVR_heapMono₂ (F := F) P cert (.nat bVal)
  have hZeroTVR : TVR P cert (scanFeatures P) h2 (.nat bVal) (.lit (.nat 0)) (.field (0 : F)) := by
    have hlt : 0 < min bVal natLimit := by unfold natLimit; omega
    simpa using TVR.nat (F := F) (P := P) (cert := cert) (feat := scanFeatures P) (h := h2) hlt
  have hInst : instanceName [] "ContainerPrim::addr_find_or_default" (some [.field]) =
      genericFnSym "ContainerPrim::addr_find_or_default" .field := by
    simp [instanceName, genericFnSym]
  rw [hInst] at calFind
  have hSteps : radixSearchSteps t k ≤ d' := by
    have h1 := eval_addr_find_or_default_N_bound fc w .field hwfT (hRepT.mono hMono ext1) hAddr calFind
    omega
  obtain ⟨rfl, htvrOut⟩ := hc.addr_find_or_default .field
    (fun h v w => TVR P cert (scanFeatures P) h (.nat bVal) v w) pref t k (.lit (.nat 0))
    wM pk (.field (0 : F)) h2 r h' hwfT (hRepT.mono hMono ext1) hAddr hZeroTVR calFind.toEvalFn
  rw [hRet]
  exact ⟨(t.find k).getD (.lit (.nat 0)), ⟨vM, vK, t, k, rfl, hfm, hfa, hSteps, rfl⟩, htvrOut⟩

/-! ### Section 8.3: All 17 `ixvm.prim.*` `BigBoundSoundRelative` Theorems (`C3b-1`, `C3b-2`, `H7`) -/

/-- 25. `BigBoundSoundRelative` for `ixvm.prim.int_neg` (`KernelPrim::int_neg`, O(1) in `Fir`). -/
theorem kernelPrim_int_neg_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (iB.firOut (Ix.Kernel.primIntNeg a)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_neg" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_neg" slope slack :=
  (kernelPrim_int_neg_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a ha => let ⟨k, hk, hrun⟩ := hBody vA a ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 26. `BigBoundSoundRelative` for `ixvm.prim.int_nat_abs` (`KernelPrim::int_nat_abs`, O(1) in `Fir`). -/
theorem kernelPrim_int_nat_abs_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_nat_abs" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_nat_abs" slope slack :=
  (kernelPrim_int_nat_abs_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a ha => let ⟨k, hk, hrun⟩ := hBody vA a ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 27. `BigBoundSoundRelative` for `ixvm.prim.int_add` (`KernelPrim::int_add`, O(1) in `Fir`). -/
theorem kernelPrim_int_add_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntAdd a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_add" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_add" slope slack :=
  (kernelPrim_int_add_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 28. `BigBoundSoundRelative` for `ixvm.prim.int_sub` (`KernelPrim::int_sub`, O(1) in `Fir`). -/
theorem kernelPrim_int_sub_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntSub a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_sub" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_sub" slope slack :=
  (kernelPrim_int_sub_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 29. `BigBoundSoundRelative` for `ixvm.prim.int_mul` (`KernelPrim::int_mul`, O(1) in `Fir`). -/
theorem kernelPrim_int_mul_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntMul a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_mul" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_mul" slope slack :=
  (kernelPrim_int_mul_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 30. `BigBoundSoundRelative` for `ixvm.prim.int_ediv` (`KernelPrim::int_ediv`, O(1) in `Fir`). -/
theorem kernelPrim_int_ediv_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEdiv a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_ediv" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_ediv" slope slack :=
  (kernelPrim_int_ediv_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 31. `BigBoundSoundRelative` for `ixvm.prim.int_emod` (`KernelPrim::int_emod`, O(1) in `Fir`). -/
theorem kernelPrim_int_emod_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEmod a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_emod" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_emod" slope slack :=
  (kernelPrim_int_emod_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA vB a b ha hb => let ⟨k, hk, hrun⟩ := hBody vA vB a b ha hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 32. `BigBoundSoundRelative` for `ixvm.prim.int_bdiv` (`KernelPrim::int_bdiv`, O(1) in `Fir`). -/
theorem kernelPrim_int_bdiv_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBdiv a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bdiv" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_bdiv" slope slack :=
  (kernelPrim_int_bdiv_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a m ha => let ⟨k, hk, hrun⟩ := hBody vA a m ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 33. `BigBoundSoundRelative` for `ixvm.prim.int_bmod` (`KernelPrim::int_bmod`, O(1) in `Fir`). -/
theorem kernelPrim_int_bmod_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBmod a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bmod" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_bmod" slope slack :=
  (kernelPrim_int_bmod_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a m ha => let ⟨k, hk, hrun⟩ := hBody vA a m ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 34. `BigBoundSoundRelative` for `ixvm.prim.int_pow` (`KernelPrim::int_pow`, O(1) in `Fir`). -/
theorem kernelPrim_int_pow_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a e, iB.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat e)] = .ok (iB.firOut (Ix.Kernel.primIntPow a e)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_pow" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::int_pow" slope slack :=
  (kernelPrim_int_pow_bigBoundCallRel fc hchk iB hParam hRet
    (fun _ vA a e ha => let ⟨k, hk, hrun⟩ := hBody vA a e ha; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 35. `BigBoundSoundRelative` for `ixvm.prim.bitvec_to_nat` (`KernelPrim::bitvec_to_nat`, O(1) in `Fir`). -/
theorem kernelPrim_bitvec_to_nat_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ w n,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_to_nat" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bitvec_to_nat" slope slack :=
  (kernelPrim_bitvec_to_nat_bigBoundCallRel fc hchk hParam hRet
    (fun _ w n => let ⟨k, hk, hrun⟩ := hBody w n; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 36. `BigBoundSoundRelative` for `ixvm.prim.bitvec_ult` (`KernelPrim::bitvec_ult`, O(1) in `Fir`). -/
theorem kernelPrim_bitvec_ult_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w l r_,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_ult" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bitvec_ult" slope slack :=
  (kernelPrim_bitvec_ult_bigBoundCallRel fc hchk bOut hParam hRet
    (fun _ w l r_ => let ⟨k, hk, hrun⟩ := hBody w l r_; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

/-- 37. **Depth-Indexed `ixvm.prim.str_eq` (`C3b-2`):**
`BigBoundSoundRelative` for `KernelPrim::bytestream_eq`, exposing the `EvalFnN`-derived
matching prefix bound `bytesCommonPrefixLen sa sb ≤ d'` directly inside `hBody`. -/
theorem kernelPrim_str_eq_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rStream rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      bytesCommonPrefixLen sa sb ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_eq" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bytestream_eq" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
        bytesCommonPrefixLen sa sb ≤ d' ∧ v = bOut.firBool (Ix.Kernel.primBytesEq sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hpref, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hpref)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨rfl, rfl, hpref⟩ := kc.primBytesEq_N d' sa sb _ _ h r h' hsA hsB evN
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBytesEq sa sb),
    ⟨_, _, sa, sb, rfl, ha, hb, hpref, rfl⟩, bOut.ofBool h' _⟩

/-- 38. **Depth-Indexed `ixvm.prim.str_append` (`C3b-2`):**
`BigBoundSoundRelative` for `KernelPrim::bytestream_concat`, exposing `sa.length ≤ d'`
directly inside `hBody`. -/
theorem kernelPrim_str_append_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (sB.firOut (Ix.Kernel.primBytesAppend sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_concat" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bytestream_concat" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
        sa.length ≤ d' ∧ v = sB.firOut (Ix.Kernel.primBytesAppend sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hlen)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨_, hsOut, hlen⟩ := kc.primBytesAppend_N d' sa sb _ _ h r h' hsA hsB evN
  rw [hRet]
  exact ⟨sB.firOut (Ix.Kernel.primBytesAppend sa sb),
    ⟨_, _, sa, sb, rfl, ha, hb, hlen, rfl⟩, sB.ofStream h' _ r hsOut⟩

/-- 39. **Legacy `ixvm.prim.str_byte_size` Template (canonical `.base (.nat bOut)`):**
Legacy `BigBoundSoundRelative` template for unadapted `KernelPrim::bytestream_len` taking an
explicit universal `hLenBound` hypothesis (`∀ h sa pa, ByteStreamRel h sa pa → sa.length < min bOut natLimit`),
which is unprovable for unbounded `List UInt8` (`C3d-5`). For sound depth-capped templates with
zero false `hLenBound` hypothesis (supporting both `.bigNat` via `KernelPrim::klimbs_of_field`
and `.base (.nat bOut)` under `d' < maxDepth`), use
`kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow` or
`kernelPrim_str_byte_size_field_adapted_bigBoundSoundRelativeBelow` in Section 9. -/
theorem kernelPrim_str_byte_size_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hLenBound : ∀ (h : Heap F) (sa : List UInt8) (pa : SourceValue F),
      ByteStreamRel h sa pa → Ix.Kernel.primBytesLen sa < min bOut natLimit)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sB.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_len" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::bytestream_len" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA sa, vs = [vA] ∧ sB.firBytes vA sa ∧ sa.length ≤ d' ∧
        v = .lit (.nat (Ix.Kernel.primBytesLen sa)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, sa, hvs, ha, hlen, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA sa ha hlen)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, rfl, hlen⟩ := kc.primBytesLen_N d' sa _ h r h' hsA evN
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, ha, hlen, rfl⟩,
    .nat (hLenBound h' sa _ hsA)⟩

/-- 40. **Depth-Indexed `ixvm.prim.str_last_char` (`C3b-2`):**
`BigBoundSoundRelative` for `KernelPrim::utf8_last_codepoint`, exposing
`∃ cs, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d'`
directly inside `hBody`. -/
theorem kernelPrim_str_last_char_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hbOut : 1114112 ≤ bOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sB.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_last_codepoint" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::utf8_last_codepoint" slope slack := by
  have kc := KernelPrimIxCKContractsN.ofCheck fc hchk
  refine BigBoundSoundRelative.ofChipAndBodyLe (firSpec := fun d' vs v =>
      ∃ vA bs, vs = [vA] ∧ sB.firBytes vA bs ∧
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') ∧
        v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vA bs ha hutf)
    hRed
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨bs, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩ := kc.primUtf8LastChar_N d' bs _ h r h' hsA evN
  have hltMax : Ix.Kernel.primUtf8LastChar bs < 1114112 := by
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')
  have hlt : Ix.Kernel.primUtf8LastChar bs < min bOut natLimit := by
    have hnl : 1114112 < natLimit := by decide
    omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ⟨_, bs, rfl, ha, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩, .nat hlt⟩

/-- 41. `BigBoundSoundRelative` for `ixvm.prim.str_utf8_encode`
(`KernelPrim::utf8_encode_prepend`, O(1) in `Fir`). -/
theorem kernelPrim_str_utf8_encode_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {slope slack : Nat}
    {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cB : CharBigInBridge (F := F) P cert plan rCh)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vCh vTl (ch : Char) bs, cB.firChar vCh ch → sB.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [vCh, vTl] = .ok (sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_encode_prepend" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "KernelPrim::utf8_encode_prepend" slope slack :=
  (kernelPrim_str_utf8_encode_bigBoundCallRel fc hchk cB sB hParam hRet
    (fun _ vCh vTl ch bs hc hb => let ⟨k, hk, hrun⟩ := hBody vCh vTl ch bs hc hb; ⟨k, by omega, hrun⟩) hRed).toBigBoundSoundRelative

end HeadlineBigBoundSoundRelative

/-! ### Section 8.4: Mechanical Axiom Fences for `BigBoundSoundRelative` (Section 8) -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.BigBoundCallRel.toBigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BigBoundCallRel.toBigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_skip_bytes_n_N_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_skip_bytes_n_N_bound

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_blake3_hash_N_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_blake3_hash_N_bound

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_addr_insert_N_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_addr_insert_N_bound

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_stream_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_stream_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_words_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_bytes_slice_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_bytes_slice_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_skip_bytes_n_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_skip_bytes_n_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_insert_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_insert_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_find_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_find_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_eq_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_eq_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_last_char_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_last_char_bigBoundSoundRelative

/-! ## Section 9: S7-3 Soundness Repairs (`C3d-1`, `C3d-4`, `C3d-5`, `C3d-6`, `C3d-9`)

This section closes every template and bridge soundness gap identified in
`plans/ixvm-compiled/audit-1203/C3-bindings-clocks-fuel.md`:

1. **Depth-Capped Relative Link Rule (`BigBoundSoundRelativeBelow` & `BigBoundHookBelow`):**
   - For bindings whose underlying chip relies on a finite-depth/finite-field bound (specifically
     `blake3.hash` / `blake3.hash_words` needing `bytes.length < 2^64` for `hash_model_spec`, and
     `ixvm.prim.str_byte_size` whose `KernelPrim::bytestream_len` accumulates length in `F` without
     wrap check), `BigBoundSoundRelativeBelow ... maxDepth` restricts `d' < maxDepth`.
   - Under any `maxDepth ≤ 2^56 = natLimit` (satisfied by every finite proof trace, since
     `rows.length ≤ 2^39`), `eval_blake3_hash_N_bound` (`bytes.length ≤ 64 * (d' + 1)`) proves
     `Blake3.Pure.NativeInput bytes` automatically (`C3d-4`), and `eval_bytestream_len_N_bound`
     (`sa.length ≤ d'`) proves `sa.length < natLimit` automatically (`C3d-5`) — eliminating ALL
     false universal `hNative` / `hInput` / `hLenBound` hypotheses!
2. **Constructive Bridge & Adapter Constructors (`C3d-1`):**
   - `BigSlotBridge.ofBaseClean` (mutual `BTVR ↔ TVR` equivalence on big-clean non-`Obj` data IDs),
   - `BoolBigOutAdapter` (`.ofBoolOutLayout`, `.ofNat`, `.ofEnum`),
   - `LimbsBigInAdapter` (`.ofBigNat`, `.ofFieldNat`) & `LimbsBigOutAdapter` (`.ofBigNat`, `.ofFieldNat`),
   - `SignedNatDataLayout` & `SignedNatBigAdapter` (`.ofDataDecl` matching `KernelPrimLink.lean:905-938`,
     using `KernelPrimIxCKContractsRaw` with zero unproved input-normalization preconditions; plus `.ofCanonical`),
   - `ByteStreamBigAdapter` (`.ofWitnessIODataByteList`, `.ofCodecDataByteList`, `.ofCanonical`),
   - `CharBigInBridge.ofBmpNat` & `CharBigInAdapter` (`.ofBridge`, `.ofBigNatValid`).
3. **Certified-Linker BLAKE3 Stream Templates (`C3d-4`):**
   - `blake3_hash_certified_bigBoundSoundRelative` & `blake3_hash_certified_bigBoundSoundRelativeBelow`
     matching `CompressionIntrinsics.lean:791-794` (`Blake3::address_to_fields (Blake3::digest_bytes (Blake3::hash bsStream))`
     + `WitnessIO.fields32ToDataByteListExpr`),
   - `blake3_hash_words_certified_bigBoundSoundRelative` & `blake3_hash_words_certified_bigBoundSoundRelativeBelow`
     matching `CompressionIntrinsics.lean:809-812` (`Blake3::pack_digest (Blake3::hash bsStream)`
     + `WitnessIO.fields8ToDigestWordsExpr` for ANY `StreamInBridge`),
   - Zero false `hNative` / `hInput` hypotheses.
4. **Adapted `KernelPrim` `BigBoundSoundRelative` / `Below` Templates (`C3d-5` + `C3d-6`):**
   - Covers ALL 17 `ixvm.prim.*` bindings matching `KernelPrimLink.lean:1058-1133` with
     `chip := qualified (funName g)` directly (reflexive `hRed`). -/

section S7SoundnessRepairs

open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BTVR BTVRDataFields BTVRs bigDataFieldRep bigDataFieldNeedsPtr
   paramBigReps retBigRep BigBoundHook RelClockBound)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.TypedBackward (dummyEnc)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.Backward (EvalExprN)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC RepSignedNat RepSignedNatRaw bytesCommonPrefixLen
   KernelPrimContracts KernelPrimIxCKContractsRaw checkKernelPrimWorld)

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Section 9.1: Depth-Capped `BigBoundSoundRelativeBelow` & `BigBoundHookBelow` -/

/-- Depth-capped call-relative link rule: identical to `BigBoundSoundRelative`, restricted to
call depths `d' < maxDepth`. For `maxDepth ≤ 2^56 = natLimit` (satisfied by every finite trace
with `rows.length ≤ 2^39`), this discharges `Blake3.Pure.NativeInput` (`C3d-4`) and
`bytestream_len < natLimit` (`C3d-5`) from `EvalFnN` depth without any false universal hypothesis. -/
def BigBoundSoundRelativeBelow (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (g : FunId) (chip : String) (slope slack maxDepth : Nat) : Prop :=
  ∃ (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (d' : Nat), d' < maxDepth →
        ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
          (r : SourceValue F) (h' : Heap F),
          BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
          ValsOk cert dummyEnc (cert.fn g).params vs →
          EvalFnN world d' chip ws h r h' →
          ∃ v, firSpec d' vs v ∧
            BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r) ∧
    (∀ (d' : Nat) (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec d' vs v → ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (d' : Nat), d' < maxDepth →
      ∀ (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
        EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h')

/-- Every unconditional `BigBoundSoundRelative` proof implies `BigBoundSoundRelativeBelow`
for every `maxDepth : Nat`. -/
theorem BigBoundSoundRelative.toBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (maxDepth : Nat) (hb : BigBoundSoundRelative P cert plan world g chip slope slack) :
    BigBoundSoundRelativeBelow P cert plan world g chip slope slack maxDepth := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec, fun fd hfun d' _ => hchip fd hfun d', hbody, fun d' _ => hred d'⟩

/-- Antitonicity of `BigBoundSoundRelativeBelow` in `maxDepth`. -/
theorem BigBoundSoundRelativeBelow.mono_depth {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) (hb : BigBoundSoundRelativeBelow P cert plan world g chip slope slack m₂) :
    BigBoundSoundRelativeBelow P cert plan world g chip slope slack m₁ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec, fun fd hfun d' hd => hchip fd hfun d' (lt_of_lt_of_le hd hle), hbody,
    fun d' hd => hred d' (lt_of_lt_of_le hd hle)⟩

/-- Monotonicity of `BigBoundSoundRelativeBelow` in `(slope, slack)`. -/
theorem BigBoundSoundRelativeBelow.mono {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {s₁ s₂ b₁ b₂ maxDepth : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂)
    (h : BigBoundSoundRelativeBelow P cert plan world g chip s₁ b₁ maxDepth) :
    BigBoundSoundRelativeBelow P cert plan world g chip s₂ b₂ maxDepth := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := h
  refine ⟨firSpec, hchip, fun d' vs v hsp => ?_, hred⟩
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hsp
  have hm : (s₁ + 1) * (d' + 1) ≤ (s₂ + 1) * (d' + 1) :=
    Nat.mul_le_mul_right (d' + 1) (Nat.add_le_add_right hs 1)
  exact ⟨k, by omega, hrun⟩

/-- Depth-capped `BigBoundHook`: identical to `BigNatWholeProof.BigBoundHook` for all calls
at derivation depth `d' < maxDepth`. -/
def BigBoundHookBelow (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId) (oB : Option (Nat × Nat)) (maxDepth : Nat) : Prop :=
  ∀ f ∈ boundFids, ∀ (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (d' : Nat), d' < maxDepth →
      ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F))
        (h : Heap F) (r : SourceValue F) (h' : Heap F),
        BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws →
        ValsOk cert dummyEnc (cert.fn f).params vs →
        EvalFnN world d' (qualified (funName f)) ws h r h' →
        ∃ k v, RelClockBound oB (d' + 1) k ∧ IxCC.Fir.evalCall P k f vs = .ok v ∧
          BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r

/-- Assemble `BigBoundHookBelow` directly from a per-binding list of `BigBoundSoundRelativeBelow`. -/
theorem bigBoundHookBelow_of_list {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {slope slack maxDepth : Nat}
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelativeBelow P cert plan world g chip slope slack maxDepth) :
    BigBoundHookBelow P cert plan world (bindings.map Prod.fst) (some (slope, slack)) maxDepth := by
  intro f hf fd hfun _ d' hdLt vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨_, hchip, hbody, hred⟩ := hAll g chip hmem
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk (hred d' hdLt ws h r h' evN)
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-! ### Section 9.2: Constructive `BigSlotBridge` (`C3d-1`) -/

/-- A base `Rep` containing no `.obj` and whose `.data d` references all lie in `dids`.
On `CleanBaseRep`, `BTVR (.base r)` and `TVR r` coincide in both directions. -/
def CleanBaseRep (dids : List Nat) : Rep → Prop
  | .irr | .nat _ | .w8 | .w16 | .w32 | .w64 | .enum _ => True
  | .data d => d ∈ dids
  | .obj => False

/-- Closure invariant guaranteeing that every `d ∈ dids` is un-upgraded under `plan`, agrees on
pointer-boxing between `bigFast P cert` and `scanFeatures P`, and contains no `.obj` fields. -/
def DataIdsSlotClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (dids : List Nat) : Prop :=
  ∀ d ∈ dids, ∀ D, cert.data? d = some D →
    (bigFast P cert).isPtrData d = dataIsPtr P cert (scanFeatures P) d ∧
    ∀ ci k fl, D.ctors[ci]? = some (k, fl) →
      ∀ fi sh, fl[fi]? = some sh →
        CleanBaseRep dids (repOf P cert (scanFeatures P) sh) ∧
        bigDataFieldRep plan (bigFast P cert) d ci fi sh =
          .base (repOf P cert (scanFeatures P) sh) ∧
        (bigFast P cert).dataFieldNeedsPtr d (repOf P cert (scanFeatures P) sh) =
          dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh)

omit [DecidableEq F] in
mutual

/-- Forward `TVR → BTVR (.base r)` on a `DataIdsSlotClean` set `dids`. -/
theorem btvr_of_tvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids) :
    ∀ {r : Rep} {v : IxCC.Fir.Val} {w : SourceValue F},
      CleanBaseRep dids r →
      TVR P cert (scanFeatures P) h r v w →
      BTVR P cert plan (bigFast P cert) h (.base r) v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | .data d, _, _, hdMem, .dataVal hnp hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hnp' : (bigFast P cert).isPtrData d = false := (hclean d hdMem _ hD).1.trans hnp
    exact .dataVal hnp' hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | .data d, _, _, hdMem, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hp' : (bigFast P cert).isPtrData d = true := (hclean d hdMem _ hD).1.trans hp
    exact .dataPtrVal hp' hat hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | .obj, _, _, hc, .obj _ => False.elim hc

theorem btvrDataFields_of_tvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List IxCC.Fir.Val} → {ws : List (SourceValue F)} →
      TVRDataFields P cert (scanFeatures P) h d fl vs ws →
      BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl vs ws
  | [], _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    exact .consInline (by rw [hrep]; exact hptrEq.trans hnp)
      (by rw [hrep]; exact btvr_of_tvr_slotClean hclean hcr hd)
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    exact .consPtr (by rw [hrep]; exact hptrEq.trans hp) hat
      (by rw [hrep]; exact btvr_of_tvr_slotClean hclean hcr hd)
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci hdrop' tl)

end

omit [DecidableEq F] in
mutual

/-- Backward `BTVR (.base r) → TVR r` on a `DataIdsSlotClean` set `dids`. -/
theorem tvr_of_btvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids) :
    ∀ {r : Rep} {v : IxCC.Fir.Val} {w : SourceValue F},
      CleanBaseRep dids r →
      BTVR P cert plan (bigFast P cert) h (.base r) v w →
      TVR P cert (scanFeatures P) h r v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | .data d, _, _, hdMem, .dataVal hnp hD hct hi hk ha hfl hfs => by
    have hnp' : dataIsPtr P cert (scanFeatures P) d = false := (hclean d hdMem _ hD).1.symm.trans hnp
    exact .dataVal hnp' hD (List.mem_of_getElem? hct) hi hk ha hfl
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hct (by simp) hfs)
  | .data d, _, _, hdMem, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    have hp' : dataIsPtr P cert (scanFeatures P) d = true := (hclean d hdMem _ hD).1.symm.trans hp
    exact .dataPtrVal hp' hat hD (List.mem_of_getElem? hct) hi hk ha hfl
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hct (by simp) hfs)
  | .obj, _, _, hc, .obj _ => False.elim hc

theorem tvrDataFields_of_btvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List IxCC.Fir.Val} → {ws : List (SourceValue F)} →
      BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl vs ws →
      TVRDataFields P cert (scanFeatures P) h d fl vs ws
  | [], _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    rw [hrep] at hnp hd
    have hnp' : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) = false :=
      hptrEq.symm.trans hnp
    exact .consInline hnp' (tvr_of_btvr_slotClean hclean hcr hd)
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    rw [hrep] at hp hd
    have hp' : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) = true :=
      hptrEq.symm.trans hp
    exact .consPtr hp' hat (tvr_of_btvr_slotClean hclean hcr hd)
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hci hdrop' tl)

end

omit [DecidableEq F] in
private theorem tvrs_of_btvrs_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F} (hclean : DataIdsSlotClean P cert plan dids) :
    ∀ {rs : List Rep} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, CleanBaseRep dids r) →
      BTVRs P cert plan (bigFast P cert) h (rs.map BigRep.base) vs ws →
      TVRs P cert (scanFeatures P) h rs vs ws
  | [], _, _, _, .nil => .nil
  | _ :: _, _, _, hcr, .cons hd tl =>
    .cons (tvr_of_btvr_slotClean hclean (hcr _ List.mem_cons_self) hd)
      (tvrs_of_btvrs_slotClean hclean (fun r hr => hcr r (List.mem_cons_of_mem _ hr)) tl)

omit [DecidableEq F] in
/-- **Constructive `BigSlotBridge` (`C3d-1`)**: discharges `BigSlotBridge P cert plan g` for any
function `g` whose parameter and return representations remain un-upgraded `.base r` slots over
a `DataIdsSlotClean` set `dids` (covering every `BytesPrim` and `Blake3` binding). -/
theorem BigSlotBridge.ofBaseClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {g : FunId} {dids : List Nat}
    (hclean : DataIdsSlotClean P cert plan dids)
    (hParams : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = (funParamReps P cert g fd).map BigRep.base ∧
      ∀ r ∈ funParamReps P cert g fd, CleanBaseRep dids r)
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (funRetRep P cert g) ∧
      CleanBaseRep dids (funRetRep P cert g)) :
    BigSlotBridge (F := F) P cert plan g where
  params_to_tvr := fun fd hfun _ _ _ hbtvrs => by
    obtain ⟨heq, hcr⟩ := hParams fd hfun
    rw [heq] at hbtvrs
    exact tvrs_of_btvrs_slotClean hclean hcr hbtvrs
  ret_to_btvr := fun _ _ _ htvr => by
    rw [hRet.1]
    exact btvr_of_tvr_slotClean hclean hRet.2 htvr

/-! ### Section 9.3: Constructive `KernelPrim` & `WitnessIO` BigNat Adapters (`C3d-1` + `C3d-6`) -/

/-- Depth-preserving inversion of `BoolOutLayout.wrapExpr` producing `BTVR (.base r)`. -/
theorem BoolOutLayout.eval_wrapExprN_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {r : Rep} {world : World F} {d : Nat} {locals : Environment F Nat}
    (L : BoolOutLayout P cert r) {e : Aiur.Generic.Expr F}
    {h h' : Heap F} {res : SourceValue F}
    (ev : EvalExprN world d [] locals (L.wrapExpr e) h res h') :
    ∃ v1 h1, EvalExprN world d [] locals e h v1 h1 ∧
      ∀ b : Bool, v1 = .field (if b then (1 : F) else 0) →
        h' = h1 ∧ BTVR P cert plan (bigFast P cert) h' (.base r) (L.firBool b) res := by
  cases L with
  | field hb =>
    refine ⟨res, h', ev, fun b hEq => ⟨rfl, ?_⟩⟩
    subst hEq
    cases b with
    | false =>
      simpa [BoolOutLayout.firBool] using
        BTVR.nat (F := F) (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert)
          (h := h') (n := 0) (by unfold natLimit; omega)
    | true =>
      simpa [BoolOutLayout.firBool] using
        BTVR.nat (F := F) (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert)
          (h := h') (n := 1) (by unfold natLimit; omega)
  | ofEnum cFalse cTrue idxFalse idxTrue eFalse eTrue henum hFM hTM atF atT kF kT aF aT =>
    obtain ⟨vScr, h1, evScr, hbr⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv ev
    refine ⟨vScr, h1, evScr, fun b hEq => ?_⟩
    subst hEq
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      rcases hbr with ⟨_, evArm⟩ | ⟨hne, _⟩
      · obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm.toEvalExpr
        cases hargs
        exact ⟨rfl, BTVR.enumVal henum hFM atF kF aF⟩
      · exact absurd rfl hne
    | true =>
      simp only [↓reduceIte] at hbr
      rcases hbr with ⟨h10, _⟩ | ⟨_, evArm⟩
      · exact absurd (Value.field.inj h10) one_ne_zero
      · obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm.toEvalExpr
        cases hargs
        exact ⟨rfl, BTVR.enumVal henum hTM atT kT aT⟩

/-- Adapted Boolean output bridge under `BTVR`, supporting BOTH `.base (.nat b)` (identity)
and `.base (.enum ind)` (`match raw { 0 => False, _ => True }`, matching `KernelPrimLink.lean:880`). -/
structure BoolBigOutAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rOut : BigRep) where
  firBool : Bool → IxCC.Fir.Val
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ v1 h1, EvalExprN world d [] locals e h v1 h1 ∧
      ∀ b : Bool, v1 = .field (if b then (1 : F) else 0) →
        h' = h1 ∧ BTVR P cert plan (bigFast P cert) h' rOut (firBool b) r

/-- Constructive `BoolBigOutAdapter` for any `BoolOutLayout` (both `.base (.nat b)` and `.base (.enum ind)`). -/
def BoolBigOutAdapter.ofBoolOutLayout {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {r : Rep} (L : BoolOutLayout P cert r) :
    BoolBigOutAdapter (F := F) P cert plan world (.base r) where
  firBool := L.firBool
  wrapExpr := L.wrapExpr
  isPlain_wrap := fun _ he => L.isPlain_wrapExpr he
  eval_wrapN := fun _ _ _ _ _ _ ev => L.eval_wrapExprN_btvr ev

/-- Constructive `BoolBigOutAdapter` for `.base (.nat bOut)` (`2 ≤ bOut`). -/
def BoolBigOutAdapter.ofNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bOut : Nat} (hb : 2 ≤ bOut) :
    BoolBigOutAdapter (F := F) P cert plan world (.base (.nat bOut)) :=
  BoolBigOutAdapter.ofBoolOutLayout (.field hb)

/-- Adapted `Limbs` input bridge under `BTVR`, supporting BOTH canonical `.bigNat` (identity)
and `.base (.nat b)` via `KernelPrim::klimbs_of_field` (matching `KernelPrimLink.lean:861`). -/
structure LimbsBigInAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rLimb : BigRep) where
  unwrapExpr : String → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w p : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rLimb v w →
    EvalExpr world [] locals (unwrapExpr nm) h p h' →
    Heap.Extends h h' ∧ ∃ n : Nat, v = .lit (.nat n) ∧ RepLimbs h' n p

/-- Constructive `LimbsBigInAdapter` for canonical `.bigNat` (identity `.var nm`). -/
def LimbsBigInAdapter.ofBigNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} : LimbsBigInAdapter (F := F) P cert plan world .bigNat where
  unwrapExpr := Aiur.Generic.Expr.var
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk ev
    cases hbtvr with | bigNat hp =>
    exact ⟨Heap.Extends.refl _, _, rfl, hp⟩

/-- Constructive `LimbsBigInAdapter` for `.base (.nat b)` via `KernelPrim::klimbs_of_field`. -/
def LimbsBigInAdapter.ofFieldNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {b : Nat} (fc : FieldCompatible F) (c : KernelPrimContracts world) :
    LimbsBigInAdapter (F := F) P cert plan world (.base (.nat b)) where
  unwrapExpr := fun nm => .call "KernelPrim::klimbs_of_field" (some []) [.var nm]
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    cases hbtvr with | @nat _ n hsmall =>
    obtain ⟨va, _, evA, calKof⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evA
    have hlt : n < natLimit := lt_of_lt_of_le hsmall (Nat.min_le_right _ _)
    obtain ⟨ext, hrc⟩ := c.klimbs_of_field_nat fc hlt calKof
    exact ⟨ext, n, rfl, hrc.toRepLimbs⟩

/-- Adapted `Limbs` output bridge under `BTVR`, supporting BOTH canonical `.bigNat` (identity)
and `.base (.nat bOut)` (`natLimit ≤ bOut`) via `KernelPrim::klimbs_to_field`
(matching `KernelPrimLink.lean:873`). -/
structure LimbsBigOutAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rOut : BigRep) where
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ p h1, EvalExprN world d [] locals e h p h1 ∧
      ∀ n : Nat, RepLimbsC h1 n p →
        Heap.Extends h1 h' ∧ BTVR P cert plan (bigFast P cert) h' rOut (.lit (.nat n)) r

/-- Constructive `LimbsBigOutAdapter` for canonical `.bigNat` (identity). -/
def LimbsBigOutAdapter.ofBigNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} : LimbsBigOutAdapter (F := F) P cert plan world .bigNat where
  wrapExpr := id
  isPlain_wrap := fun _ he => he
  eval_wrapN := fun _ _ _ _ _ _ ev =>
    ⟨_, _, ev, fun _ hrc => ⟨Heap.Extends.refl _, .bigNat hrc.toRepLimbs⟩⟩

/-- Constructive `LimbsBigOutAdapter` for `.base (.nat bOut)` (`natLimit ≤ bOut`) via
`KernelPrim::klimbs_to_field` (enforcing `n < natLimit` inside the chip!). -/
def LimbsBigOutAdapter.ofFieldNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bOut : Nat} (c : KernelPrimContracts world) (hb : natLimit ≤ bOut) :
    LimbsBigOutAdapter (F := F) P cert plan world (.base (.nat bOut)) where
  wrapExpr := fun e => .call "KernelPrim::klimbs_to_field" (some []) [e]
  isPlain_wrap := fun _ he => by simp [isPlainExpr, isPlainList, he]
  eval_wrapN := fun _ _ _ _ _ _ ev => by
    obtain ⟨_, p, h1, _, evE, calKtf⟩ := evalExprN_call1_inv ev
    refine ⟨p, h1, evE, fun n hrc => ?_⟩
    obtain ⟨ext, hlt, rfl⟩ := c.klimbs_to_field n p h1 _ _ hrc.toRepLimbs calKtf.toEvalFn
    exact ⟨ext, .nat (by omega)⟩

/-- Lowered 2-field `DataDecl` layout for `Ix.Kernel.SignedNat` (`mk (neg : Enum_Bool, mag : Limbs)`),
unboxed, matching `KernelPrimLink.lean:905-938` (`findProd2Desc` + `findBoolEnumDesc`). -/
structure SignedNatDataLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dInt : Nat) (cMk : CtorInfo) (idxMk : Nat) (eMk : IxCC.Lam.CtorInfo)
    (indBool : IxCC.Src.CId) (cFalse cTrue : CtorInfo) (idxFalse idxTrue : Nat)
    (eFalse eTrue : IxCC.Lam.CtorInfo) where
  D : DataDecl CtorKey
  ksBool : List CtorKey
  shNeg : Shape
  shMag : Shape
  hdata : cert.data? dInt = some D
  hnoPtr : (bigFast P cert).isPtrData dInt = false
  hCtor0 : D.ctors[0]? = some (cMk.key, [shNeg, shMag])
  hOneCtor : ∀ ci k fl, D.ctors[ci]? = some (k, fl) → ci = 0 ∧ k = cMk.key ∧ fl = [shNeg, shMag]
  atMk : P.ctors[idxMk]? = some eMk
  keyMk : eMk.key = cMk.key
  arityMk : eMk.arity = 2
  hNegRep : bigDataFieldRep plan (bigFast P cert) dInt 0 0 shNeg = .base (.enum indBool)
  hNegNoPtr : bigDataFieldNeedsPtr (bigFast P cert) dInt (.base (.enum indBool)) = false
  hMagRep : bigDataFieldRep plan (bigFast P cert) dInt 0 1 shMag = .bigNat
  henum : cert.enum? indBool = some ksBool
  hFalseMem : cFalse.key ∈ ksBool
  hTrueMem : cTrue.key ∈ ksBool
  hBoolCtors : ∀ k ∈ ksBool, k = cFalse.key ∨ k = cTrue.key
  hBoolCtorNameNe : ctorNameOf idxFalse cFalse.key ≠ ctorNameOf idxTrue cTrue.key
  atFalse : P.ctors[idxFalse]? = some eFalse
  atTrue : P.ctors[idxTrue]? = some eTrue
  keyFalse : eFalse.key = cFalse.key
  keyTrue : eTrue.key = cTrue.key
  arityFalse : eFalse.arity = 0
  arityTrue : eTrue.arity = 0
  hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
    P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
    e₁.key = e₂.key → idx₁ = idx₂

/-- Relational correspondence between a `Fir.Val` `SignedNat` (up to `CtorKey`) and `Ix.Kernel.SignedNat`. -/
def FirSignedNatVal (kMk kFalse kTrue : CtorKey) (v : IxCC.Fir.Val) (a : Ix.Kernel.SignedNat) : Prop :=
  ∃ cMk' cB', cMk'.key = kMk ∧ cB'.key = (if a.neg then kTrue else kFalse) ∧
    v = .ctor cMk' [.ctor cB' [], .lit (.nat a.mag)]

/-- Canonical `Fir.Val` for a `SignedNat`. -/
def firSignedNat (cMk cFalse cTrue : CtorInfo) (a : Ix.Kernel.SignedNat) : IxCC.Fir.Val :=
  .ctor cMk [if a.neg then .ctor cTrue [] else .ctor cFalse [], .lit (.nat a.mag)]

/-- Adapted `SignedNat` bridge under `BTVR` matching `KernelPrimLink.lean:905-938`
(`unwrapIntParam` + `wrapIntResult`) and accepting `RepSignedNatRaw` inputs (zero unproved
input-normalization preconditions). -/
structure SignedNatBigAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rInt : BigRep) where
  firSignedNat : IxCC.Fir.Val → Ix.Kernel.SignedNat → Prop
  firOut : Ix.Kernel.SignedNat → IxCC.Fir.Val
  boundNames : String → List String
  unwrapWrap : String → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  argExpr : String → Aiur.Generic.Expr F
  wrapResultExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_unwrapWrap : ∀ nm body, isPlainExpr body = true → isPlainExpr (unwrapWrap nm body) = true
  isPlain_argExpr : ∀ nm, isPlainExpr (argExpr nm) = true
  isPlain_wrapResult : ∀ e, isPlainExpr e = true → isPlainExpr (wrapResultExpr e) = true
  not_mem_boundNames : ∀ nm, nm ∉ boundNames nm
  eval_unwrapN : ∀ (d : Nat) (nm : String) (locals : Environment F Nat)
      (body : Aiur.Generic.Expr F) {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rInt v w →
    EvalExprN world d [] locals (unwrapWrap nm body) h r h' →
    ∃ (prefixEnv : Environment F Nat) (a : Ix.Kernel.SignedNat),
      firSignedNat v a ∧
      (∀ p ∈ prefixEnv, p.1 ∈ boundNames nm) ∧
      EvalExprN world d [] (prefixEnv ++ locals) body h r h' ∧
      ∀ (env : Environment F Nat) {vArg : SourceValue F} {hA hB : Heap F},
        (∀ x ∈ boundNames nm, env.find? (·.1 == x) = (prefixEnv ++ locals).find? (·.1 == x)) →
        env.find? (·.1 == nm) = some (nm, w) →
        EvalExprN world d [] env (argExpr nm) hA vArg hB →
        Heap.Extends h hA →
        hB = hA ∧ RepSignedNatRaw hA a vArg
  eval_wrapResultN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapResultExpr e) h r h' →
    ∃ vRaw h1, EvalExprN world d [] locals e h vRaw h1 ∧
      ∀ a : Ix.Kernel.SignedNat, RepSignedNat h1 a vRaw →
        h' = h1 ∧ BTVR P cert plan (bigFast P cert) h' rInt (firOut a) r

/-- Lift a canonical `SignedNatBigBridge` directly into `SignedNatBigAdapter` (identity wrap/unwrap). -/
def SignedNatBigAdapter.ofCanonical {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rInt : BigRep}
    (iB : SignedNatBigBridge (F := F) P cert plan rInt) :
    SignedNatBigAdapter (F := F) P cert plan world rInt where
  firSignedNat := iB.firSignedNat
  firOut := iB.firOut
  boundNames := fun _ => []
  unwrapWrap := fun _ body => body
  argExpr := Aiur.Generic.Expr.var
  wrapResultExpr := id
  isPlain_unwrapWrap := fun _ _ hb => hb
  isPlain_argExpr := fun _ => rfl
  isPlain_wrapResult := fun _ he => he
  not_mem_boundNames := fun _ h => False.elim (List.not_mem_nil h)
  eval_unwrapN := fun _ _ _ _ {_ _ _ _ _} _ hbtvr ev => by
    obtain ⟨a, ha, hrA⟩ := iB.toSignedNat _ _ _ hbtvr
    refine ⟨[], a, ha, fun _ hp => False.elim (List.not_mem_nil hp), ev,
      fun env {_ _ _} _ hlkEnv evArg extHA => ?_⟩
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hlkEnv evArg
    exact ⟨rfl, KernelPrimSpec.repIntRaw_mono extHA (KernelPrimSpec.RepInt.toRaw hrA)⟩
  eval_wrapResultN := fun _ _ _ {_ _ _} ev =>
    ⟨_, _, ev, fun a hr => ⟨rfl, iB.ofSignedNat _ a _ hr⟩⟩

/-- **Constructive `SignedNatBigAdapter` (`C3d-1` + `C3d-6`)** for a lowered 2-field
`SignedNatDataLayout` (`D<dInt>::mk(Enum_Bool, Limbs)`), matching `KernelPrimLink.lean:905-938`. -/
def SignedNatBigAdapter.ofDataDecl {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {dInt idxMk idxFalse idxTrue : Nat} {indBool : IxCC.Src.CId}
    {cMk cFalse cTrue : CtorInfo} {eMk eFalse eTrue : IxCC.Lam.CtorInfo}
    (L : SignedNatDataLayout P cert plan dInt cMk idxMk eMk indBool cFalse cTrue idxFalse idxTrue eFalse eTrue) :
    SignedNatBigAdapter (F := F) P cert plan world (.base (.data dInt)) where
  firSignedNat := FirSignedNatVal cMk.key cFalse.key cTrue.key
  firOut := fun a => CodecBytesBoundSound.firSignedNat cMk cFalse cTrue (Ix.Kernel.SignedNat.norm a.neg a.mag)
  boundNames := fun nm => ["_kp_is_" ++ nm, "_kp_im_" ++ nm]
  unwrapWrap := fun nm body =>
    .letValue (.construct (.named (dataQName dInt) []) (ctorNameOf idxMk cMk.key)
        [.bind ("_kp_is_" ++ nm), .bind ("_kp_im_" ++ nm)])
      (.var nm) body
  argExpr := fun nm =>
    .tuple
      [ .matchValue (.var ("_kp_is_" ++ nm))
          [ (.construct (.named (enumQName indBool) []) (ctorNameOf idxFalse cFalse.key) [], .literal (0 : F))
          , (.construct (.named (enumQName indBool) []) (ctorNameOf idxTrue cTrue.key) [], .literal (1 : F)) ]
      , .var ("_kp_im_" ++ nm) ]
  wrapResultExpr := fun raw =>
    .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) raw
      (.construct (dataQName dInt) (some []) (ctorNameOf idxMk cMk.key)
        [ .matchValue (.var "_kp_rs")
            [ (.literal (0 : F), .construct (enumQName indBool) (some []) (ctorNameOf idxFalse cFalse.key) [])
            , (.wildcard, .construct (enumQName indBool) (some []) (ctorNameOf idxTrue cTrue.key) []) ]
        , .var "_kp_rm" ])
  isPlain_unwrapWrap := fun _ _ hb => by simp [isPlainExpr, hb]
  isPlain_argExpr := fun _ => by simp [isPlainExpr, isPlainList, isPlainArms]
  isPlain_wrapResult := fun _ he => by simp [isPlainExpr, isPlainList, isPlainArms, he]
  not_mem_boundNames := fun nm h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2
    · have hL := congrArg (fun s => s.toList.length) h1; simp [String.toList_append] at hL; omega
    · have hL := congrArg (fun s => s.toList.length) h2; simp [String.toList_append] at hL; omega
  eval_unwrapN := fun d nm locals body {v w r h h'} hlk hbtvr ev => by
    cases hbtvr with
    | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
    | @dataVal _ ci D' cMk' fl' idxMk' eMk' fs ws _ hD' hct' atMk' keyMk' _ _ hfs =>
      rw [L.hdata] at hD'; injection hD' with hDEq; subst hDEq
      obtain ⟨rfl, hkMkEq, hflEq⟩ := L.hOneCtor ci cMk'.key fl' hct'
      subst hflEq
      have hidxEq : idxMk' = idxMk :=
        L.hCtorIdxInj idxMk' idxMk eMk' eMk atMk' L.atMk (keyMk'.trans (hkMkEq.trans L.keyMk.symm))
      subst hidxEq
      rcases ws with _ | ⟨wNeg, _ | ⟨pMag, _ | _⟩⟩
      · cases hfs
      · cases hfs with | consInline _ _ ht => cases ht | consPtr _ _ _ ht => cases ht
      · cases hfs with
        | consPtr hp _ _ _ => rw [L.hNegRep, L.hNegNoPtr] at hp; cases hp
        | consInline _ hNegBtvr htl1 =>
          cases htl1 with
          | consPtr hp _ _ _ => rw [L.hMagRep] at hp; cases hp
          | consInline _ hMagBtvr htl2 =>
            cases htl2
            rw [L.hNegRep] at hNegBtvr
            rw [L.hMagRep] at hMagBtvr
            cases hMagBtvr with | @bigNat mag _ hpMag =>
            cases hNegBtvr with
            | @enumVal _ ks' cB' idxB' eB' henum' hmemB' atB' keyB' _ =>
              rw [L.henum] at henum'; injection henum' with hksEq; subst hksEq
              cases ev with
              | letValue evVar hmatch evBody =>
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hlk evVar
                have hCtorD : constructorName [] (.named (dataQName dInt) []) = dataQName dInt := by
                  simp [constructorName, Generic.Ty.toCore, Instance.symbol]
                simp [World.matchPattern, matchPatternWith, hCtorD, hkMkEq, matchListWith] at hmatch
                subst hmatch
                let neg : Bool := decide (cB'.key = cTrue.key)
                have hBoolCase : (neg = false ∧ cB'.key = cFalse.key ∧ idxB' = idxFalse) ∨
                    (neg = true ∧ cB'.key = cTrue.key ∧ idxB' = idxTrue) := by
                  rcases L.hBoolCtors cB'.key hmemB' with hF | hT
                  · have hidxF := L.hCtorIdxInj idxB' idxFalse eB' eFalse atB' L.atFalse
                      (keyB'.trans (hF.trans L.keyFalse.symm))
                    by_cases hFT : cFalse.key = cTrue.key
                    · exfalso
                      have hidxFT := L.hCtorIdxInj idxFalse idxTrue eFalse eTrue L.atFalse L.atTrue
                        (L.keyFalse.trans (hFT.trans L.keyTrue.symm))
                      exact L.hBoolCtorNameNe (by rw [hidxFT, hFT])
                    · left; exact ⟨by simp [neg, hF, hFT], hF, hidxF⟩
                  · have hidxT := L.hCtorIdxInj idxB' idxTrue eB' eTrue atB' L.atTrue
                      (keyB'.trans (hT.trans L.keyTrue.symm))
                    right; exact ⟨by simp [neg, hT], hT, hidxT⟩
                have hKeyB : cB'.key = if neg then cTrue.key else cFalse.key := by
                  rcases hBoolCase with ⟨hN, hK, _⟩ | ⟨hN, hK, _⟩ <;> simp [hN, hK]
                let pfx : Environment F Nat :=
                  [("_kp_is_" ++ nm, .construct (enumQName indBool) (ctorNameOf idxB' cB'.key) []),
                   ("_kp_im_" ++ nm, pMag)]
                have hNeIsIm : ("_kp_is_" ++ nm) ≠ ("_kp_im_" ++ nm) := by
                  intro hEq; have hL := congrArg String.toList hEq; simp [String.toList_append] at hL
                refine ⟨pfx, ⟨neg, mag⟩, ⟨cMk', cB', hkMkEq, hKeyB, rfl⟩,
                  fun p hp => by simp [pfx] at hp; rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
                  evBody, fun env {vArg hA hB} hEnvLk _ evArg extHA => ?_⟩
                have hLkIs : env.find? (·.1 == "_kp_is_" ++ nm) =
                    some ("_kp_is_" ++ nm, .construct (enumQName indBool) (ctorNameOf idxB' cB'.key) []) := by
                  rw [hEnvLk ("_kp_is_" ++ nm) (by simp)]; simp [pfx]
                have hLkIm : env.find? (·.1 == "_kp_im_" ++ nm) = some ("_kp_im_" ++ nm, pMag) := by
                  rw [hEnvLk ("_kp_im_" ++ nm) (by simp)]; simp [pfx, beq_false_of_ne hNeIsIm]
                cases evArg with
                | tuple hargs =>
                  cases hargs with | cons evS hrest =>
                  cases hrest with | cons evM hnil =>
                  cases hnil
                  obtain ⟨vScrut, hm1, _, _, evScrut, hsel, evArm⟩ := evalExprN_match_inv evS
                  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLkIs evScrut
                  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLkIm evM
                  have hCtorE : constructorName [] (.named (enumQName indBool) []) = enumQName indBool := by
                    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
                  rcases hBoolCase with ⟨hNeg, hKey, hIdx⟩ | ⟨hNeg, hKey, hIdx⟩
                  · rw [hIdx, hKey] at hsel
                    rcases selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hmiss0, _⟩
                    · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hm0
                      subst hm0
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evArm
                      refine ⟨rfl, ?_⟩
                      have hraw := KernelPrimSpec.repSignedNatRaw_of_parts (F := F)
                        (a := ⟨neg, mag⟩) (KernelPrimSpec.repLimbs_mono extHA hpMag)
                      simpa [hNeg] using hraw
                    · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hmiss0
                  · rw [hIdx, hKey] at hsel
                    rcases selectArm_cons_inv hsel with ⟨hm0, _⟩ | ⟨_, hsel1⟩
                    · exfalso
                      have hneB : (ctorNameOf idxTrue cTrue.key != ctorNameOf idxFalse cFalse.key) = true :=
                        bne_iff_ne.mpr L.hBoolCtorNameNe.symm
                      simp [World.matchPattern, matchPatternWith, hCtorE, hneB] at hm0
                    · rcases selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hmiss1, _⟩
                      · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hm1
                        subst hm1
                        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evArm
                        refine ⟨rfl, ?_⟩
                        have hraw := KernelPrimSpec.repSignedNatRaw_of_parts (F := F)
                          (a := ⟨neg, mag⟩) (KernelPrimSpec.repLimbs_mono extHA hpMag)
                        simpa [hNeg] using hraw
                      · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hmiss1
      · cases hfs with
        | consInline _ _ ht => cases ht with | consInline _ _ ht2 => cases ht2 | consPtr _ _ _ ht2 => cases ht2
        | consPtr _ _ _ ht => cases ht with | consInline _ _ ht2 => cases ht2 | consPtr _ _ _ ht2 => cases ht2
  eval_wrapResultN := fun d locals e {h h' r} ev => by
    obtain ⟨vRs, vRm, h1, evE, evC⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv ev
    refine ⟨.tuple [vRs, vRm], h1, evE, fun a hr => ?_⟩
    obtain ⟨a', pMag, hnorm', htoInt, hTup, hMagC⟩ := KernelPrimSpec.repSignedNat_to_norm hr
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨rfl, rfl⟩ := hTup
    have ha'Eq : a' = Ix.Kernel.SignedNat.norm a.neg a.mag :=
      KernelPrimSpec.signedNat_eq_of_toInt_eq hnorm'
        (fun h0 => by unfold Ix.Kernel.SignedNat.norm at h0 ⊢; split at h0 <;> simp_all)
        (htoInt.trans (Ix.Kernel.SignedNat.toInt_norm a.neg a.mag).symm)
    subst ha'Eq
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC.toEvalExpr
    rcases vsC with _ | ⟨wS, _ | ⟨wM, _ | _⟩⟩
    · cases hargs
    · cases hargs with | cons _ hr => cases hr
    · cases hargs with | cons evS hrest =>
      cases hrest with | cons evM hnil =>
      cases hnil
      have hNeRsRm : ("_kp_rs" == "_kp_rm") = false := by decide
      have hLkRm : (("_kp_rs", .field (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then (1 : F) else 0)) ::
          ("_kp_rm", vRm) :: locals).find? (·.1 == "_kp_rm") = some ("_kp_rm", vRm) := by
        simp [hNeRsRm]
      have hLkRs : (("_kp_rs", .field (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then (1 : F) else 0)) ::
          ("_kp_rm", vRm) :: locals).find? (·.1 == "_kp_rs") =
          some ("_kp_rs", .field (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then (1 : F) else 0)) := by
        simp
      obtain ⟨hwM, hhM⟩ := evalExpr_var_eq hLkRm evM
      subst hwM
      rw [hhM] at evS
      obtain ⟨vScr, hm1, evScr, hbr⟩ := evalExpr_match_lit_wild_inv evS
      obtain ⟨hvScr, hhScr⟩ := evalExpr_var_eq hLkRs evScr
      subst hvScr
      rw [← hhScr] at hbr
      have hSOut : h' = h1 ∧
          BTVR P cert plan (bigFast P cert) h1 (bigDataFieldRep plan (bigFast P cert) dInt 0 0 L.shNeg)
            (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then .ctor cTrue [] else .ctor cFalse [])
            wS := by
        rw [L.hNegRep]
        cases hNeg : (Ix.Kernel.SignedNat.norm a.neg a.mag).neg
        · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
          rcases hbr with ⟨_, evArm⟩ | ⟨hne, _⟩
          · obtain ⟨_, ha0, rfl⟩ := evalExpr_construct_some_nil_inv evArm
            cases ha0
            exact ⟨rfl, BTVR.enumVal L.henum L.hFalseMem L.atFalse L.keyFalse L.arityFalse⟩
          · exact absurd rfl hne
        · simp only [hNeg, ↓reduceIte] at hbr ⊢
          rcases hbr with ⟨h10, _⟩ | ⟨_, evArm⟩
          · exact absurd (Value.field.inj h10) one_ne_zero
          · obtain ⟨_, ha0, rfl⟩ := evalExpr_construct_some_nil_inv evArm
            cases ha0
            exact ⟨rfl, BTVR.enumVal L.henum L.hTrueMem L.atTrue L.keyTrue L.arityTrue⟩
      obtain ⟨rfl, hNegOut⟩ := hSOut
      refine ⟨rfl, .dataVal L.hnoPtr L.hdata L.hCtor0 L.atMk L.keyMk
        (by simp [L.arityMk]) (by simp [L.arityMk]) ?_⟩
      exact .consInline (by rw [L.hNegRep]; exact L.hNegNoPtr) hNegOut <|
        .consInline (by rw [L.hMagRep]; rfl) (by rw [L.hMagRep]; exact .bigNat hMagC.toRepLimbs) .nil
    · cases hargs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2

omit [DecidableEq F] in
/-- Convert `TVR` on a `.w8`-headed `DataByteListLayout` directly to `WitnessIO.DataByteListRel`
and `FirByteListVal` (used to wire `WitnessIO.dataByteListToStream_sound` directly without
needing `CodecPrimLink`). -/
theorem TVR_to_DataByteListRel_of_w8 {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    {h : Heap F} (fv : IxCC.Fir.Val) {w : SourceValue F}
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv w) :
    ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧
      DataByteListRel (dataQName dByte) (ctorNameOf idxNil cNil.key)
        (ctorNameOf idxCons cCons.key) h bs w := by
  match fv with
  | .erased | .lit _ => cases htvr
  | .ctor c fs =>
    cases htvr with
    | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
    | @dataVal _ D' _ fl' idx' e' _ ws _ hD' hct' atIdx' keyEq' _ _ hfs =>
      rw [L.hdata] at hD'; injection hD' with hDEq; subst hDEq
      rcases L.hTwoCtors c.key fl' hct' with ⟨hkNil, hflNil⟩ | ⟨hkCons, hflCons⟩
      · subst hflNil
        cases hfs
        have hidx : idx' = idxNil :=
          hCtorIdxInj idx' idxNil e' eNil atIdx' L.atNil (keyEq'.trans (hkNil.trans L.keyNil.symm))
        subst hidx; rw [hkNil]
        exact ⟨[], .nil hkNil, .nil⟩
      · subst hflCons
        have hfsLen : ∃ vHd vTl, fs = [vHd, vTl] := by
          cases hfs with
          | consPtr hp _ _ _ => rw [hw8] at hp; cases hp
          | consInline _ _ htl1 =>
            cases htl1 with
            | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
            | consPtr _ _ _ htl2 => cases htl2; exact ⟨_, _, rfl⟩
        obtain ⟨vHd, vTl, hfsEq⟩ := hfsLen
        rw [hfsEq] at hfs
        cases hfs with
        | consPtr hp _ _ _ => rw [hw8] at hp; cases hp
        | consInline _ hHd htl1 =>
          cases htl1 with
          | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
          | consPtr _ hat hTl htl2 =>
            cases htl2
            rw [hw8] at hHd
            rw [L.hTailRep] at hTl
            cases hHd with | @w8 n hn =>
            obtain ⟨bsTl, hFirTl, hRelTl⟩ := TVR_to_DataByteListRel_of_w8 L hw8 hCtorIdxInj vTl hTl
            have hidx : idx' = idxCons :=
              hCtorIdxInj idx' idxCons e' eCons atIdx' L.atCons (keyEq'.trans (hkCons.trans L.keyCons.symm))
            let b : UInt8 := UInt8.ofNat n
            have hbNat : b.toNat = n := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
            refine ⟨b :: bsTl, by rw [hfsEq, ← hbNat]; exact .cons hkCons hFirTl, ?_⟩
            rw [hidx, hkCons, ← hbNat]
            cases hRelTl with
            | nil => simpa using DataByteListRel.cons (b := b) hat .nil
            | cons h1 h2 => simpa using DataByteListRel.cons (b := b) hat (.cons h1 h2)
termination_by sizeOf fv
decreasing_by
  rw [hfsEq, IxCC.Fir.Val.ctor.sizeOf_spec, List.cons.sizeOf_spec, List.cons.sizeOf_spec]
  omega

/-- Associated `WitnessIO.DataByteListDesc` for a `DataByteListLayout`. -/
def DataByteListLayout.toWitnessDesc {P : Program} {cert : ShapeCert} {dByte idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (_ : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons) :
    WitnessIO.DataByteListDesc :=
  { enumName := dataName dByte
    nilCtor := ctorNameOf idxNil cNil.key
    consCtor := ctorNameOf idxCons cCons.key }

/-- Constructive `StreamInBridge` using `WitnessIO.dataByteListToStream` (`Prog::_ixvm_<D>_to_stream`,
matching `CompressionIntrinsics.lean:787` and `KernelPrimLink.lean:825`). -/
def StreamInBridge.ofWitnessIOW8 {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColFn : hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc))) :
    StreamInBridge P cert world (.data dByte) where
  firBytes := fun v bs => FirByteListVal cNil.key cCons.key bs v
  unwrapExpr := fun nm => .call (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) (some []) [.var nm]
  isPlain_unwrap := fun _ => by simp [isPlainExpr, isPlainList]
  eval_unwrap := fun _ _ _ _ _ _ _ hlk htvr ev => by
    obtain ⟨va, _, evA, evCal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evA
    obtain ⟨bs, hFir, hDataRel⟩ := TVR_to_DataByteListRel_of_w8 L hw8 hCtorIdxInj _ htvr
    have hno : hasDoubleColon L.toWitnessDesc.enumName.toList = false := hasDoubleColon_dataName dByte
    have hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b :=
      fun a b ha hb hEq => fc.natCast_inj56 (lt_trans ha (by decide)) (lt_trans hb (by decide)) hEq
    obtain ⟨ext, hStr⟩ := WitnessIO.dataByteListToStream_sound hix hInj hno hNoColFn hfn
      (by simpa [DataByteListLayout.toWitnessDesc, dataQName] using hDataRel) evCal
    exact ⟨ext, bs, hFir, hStr⟩

/-- Constructive `StreamOutBridge` using `WitnessIO.streamToDataByteList` (`Prog::_ixvm_stream_to_<D>`,
matching `KernelPrimLink.lean:895`). -/
def StreamOutBridge.ofWitnessIO {P : Program} {cert : ShapeCert} {world : World F}
    (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hNoColFn : hasDoubleColon (WitnessIO.streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (WitnessIO.streamToDataByteListBody L.toWitnessDesc))) :
    StreamOutBridge P cert world (.data dByte) where
  firOut := firByteList cNil cCons
  wrapExpr := fun e => .call (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) (some []) [e]
  isPlain_wrap := fun _ he => by simp [isPlainExpr, isPlainList, he]
  eval_wrapN := fun _ _ _ _ _ _ ev => by
    obtain ⟨_, sPtr, h1, _, evE, evCal⟩ := evalExprN_call1_inv ev
    refine ⟨sPtr, h1, evE, fun bs hbs => ?_⟩
    have hno : hasDoubleColon L.toWitnessDesc.enumName.toList = false := hasDoubleColon_dataName dByte
    obtain ⟨ext, hdata⟩ := WitnessIO.streamToDataByteList_sound hix hno hNoColFn hfn hbs evCal.toEvalFn
    exact ⟨ext, DataByteListRel_to_TVR L (by simpa [DataByteListLayout.toWitnessDesc, dataQName] using hdata)⟩

/-- Adapted `Bytes::Stream` bridge under `BTVR`, matching `KernelPrimLink.lean:825, 895`
(supports `WitnessIO` `DataByteList`, `CodecPrimLink` `DataByteList`, and canonical `Bytes::Stream`). -/
structure ByteStreamBigAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rStream : BigRep) where
  firBytes : IxCC.Fir.Val → List UInt8 → Prop
  firOut : List UInt8 → IxCC.Fir.Val
  unwrapExpr : String → Aiur.Generic.Expr F
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w sPtr : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rStream v w →
    EvalExpr world [] locals (unwrapExpr nm) h sPtr h' →
    Heap.Extends h h' ∧ ∃ bs : List UInt8, firBytes v bs ∧ ByteStreamRel h' bs sPtr
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ sPtr h1, EvalExprN world d [] locals e h sPtr h1 ∧
      ∀ bs : List UInt8, ByteStreamRel h1 bs sPtr →
        Heap.Extends h1 h' ∧ BTVR P cert plan (bigFast P cert) h' rStream (firOut bs) r

/-- Lift any `StreamInBridge` + `StreamOutBridge` on a `CleanBaseRep` into `ByteStreamBigAdapter`. -/
def ByteStreamBigAdapter.ofStreamBridges {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {r : Rep} {dids : List Nat}
    (hclean : DataIdsSlotClean P cert plan dids) (hcr : CleanBaseRep dids r)
    (sIn : StreamInBridge P cert world r) (sOut : StreamOutBridge P cert world r) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base r) where
  firBytes := sIn.firBytes
  firOut := sOut.firOut
  unwrapExpr := sIn.unwrapExpr
  wrapExpr := sOut.wrapExpr
  isPlain_unwrap := sIn.isPlain_unwrap
  isPlain_wrap := sOut.isPlain_wrap
  eval_unwrap := fun nm locals _ _ _ _ _ hlk hbtvr ev =>
    sIn.eval_unwrap nm locals hlk (tvr_of_btvr_slotClean hclean hcr hbtvr) ev
  eval_wrapN := fun d locals e _ _ _ ev => by
    obtain ⟨sPtr, h1, evE, hcont⟩ := sOut.eval_wrapN d locals e ev
    refine ⟨sPtr, h1, evE, fun bs hbs => ?_⟩
    obtain ⟨ext, htvr⟩ := hcont bs hbs
    exact ⟨ext, btvr_of_tvr_slotClean hclean hcr htvr⟩

/-- **Constructive `ByteStreamBigAdapter` (`C3d-1` + `C3d-6`)** via `WitnessIO` (`_ixvm_<D>_to_stream`
and `_ixvm_stream_to_<D>`), matching `KernelPrimLink.lean:825, 895`. -/
def ByteStreamBigAdapter.ofWitnessIODataByteList {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hNoColFrom : hasDoubleColon (WitnessIO.streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc)))
    (hfnFrom : WorldHasFn world (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (WitnessIO.streamToDataByteListBody L.toWitnessDesc))) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base (.data dByte)) :=
  ByteStreamBigAdapter.ofStreamBridges hclean hdMem
    (StreamInBridge.ofWitnessIOW8 fc hix L hw8 hCtorIdxInj hNoColTo hfnTo)
    (StreamOutBridge.ofWitnessIO hix L hNoColFrom hfnFrom)

/-- **Constructive `ByteStreamBigAdapter`** via `CodecPrimLink` (`_codec_<D>_to_stream` /
`_codec_stream_to_<D>`). -/
def ByteStreamBigAdapter.ofCodecDataByteList {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hfnTo : WorldHasFn world (qualified (codecDataByteListToStreamName L.toDesc)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field)))
    (hfnFrom : WorldHasFn world (qualified (codecStreamToDataByteListName L.toDesc)) ["s"]
      (qualifyExprF F (codecStreamToDataByteListBody L.toDesc .field))) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base (.data dByte)) :=
  ByteStreamBigAdapter.ofStreamBridges hclean hdMem
    (StreamInBridge.ofDataByteList fc base L hfnTo)
    (StreamOutBridge.ofDataByteList base L hfnFrom)

/-- Lift a canonical `ByteStreamBigBridge` directly into `ByteStreamBigAdapter` (identity wrap/unwrap). -/
def ByteStreamBigAdapter.ofCanonical {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rStream : BigRep}
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream) :
    ByteStreamBigAdapter (F := F) P cert plan world rStream where
  firBytes := sB.firBytes
  firOut := sB.firOut
  unwrapExpr := Aiur.Generic.Expr.var
  wrapExpr := id
  isPlain_unwrap := fun _ => rfl
  isPlain_wrap := fun _ he => he
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk ev
    exact ⟨Heap.Extends.refl _, sB.toStream _ _ _ hbtvr⟩
  eval_wrapN := fun _ _ _ _ _ _ ev =>
    ⟨_, _, ev, fun bs hbs => ⟨Heap.Extends.refl _, sB.ofStream _ bs _ hbs⟩⟩

/-- **Constructive `CharBigInBridge` (`C3d-1`)** for `.base (.nat bCh)` with `bCh ≤ 55296`
(BMP non-surrogate scalar range where every `n < min bCh natLimit` is a valid Unicode `Char`). -/
def CharBigInBridge.ofBmpNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {bCh : Nat}
    (hb : bCh ≤ 55296) : CharBigInBridge (F := F) P cert plan (.base (.nat bCh)) where
  firChar := fun v ch => v = .lit (.nat ch.toNat)
  toChar := fun _ v w hbtvr => by
    cases hbtvr with | @nat _ n hsmall =>
    have hlt55 : n < 55296 := lt_of_lt_of_le hsmall (le_trans (Nat.min_le_left _ _) hb)
    have hltU32 : n < UInt32.size := lt_trans hlt55 (by decide)
    let ch : Char := ⟨UInt32.ofNat n, Or.inl (by simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hltU32]; omega)⟩
    have hchNat : ch.toNat = n := by
      simp [ch, Char.toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hltU32]
    exact ⟨ch, by rw [hchNat], by rw [hchNat]⟩

/-- Adapted `Char` codepoint input bridge under `BTVR` matching `KernelPrimLink.lean:1115-1126`
(supports `.base (.nat b)` directly and `.bigNat` via `KernelPrim::klimbs_to_field`). -/
structure CharBigInAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rCh : BigRep) where
  firChar : IxCC.Fir.Val → Char → Prop
  unwrapExpr : String → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w vCp : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rCh v w →
    EvalExpr world [] locals (unwrapExpr nm) h vCp h' →
    Heap.Extends h h' ∧ ∃ ch : Char, firChar v ch ∧ vCp = .field (ch.toNat : F)

/-- Lift any `CharBigInBridge` (including `CharBigInBridge.ofBmpNat`) into `CharBigInAdapter`. -/
def CharBigInAdapter.ofBridge {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rCh : BigRep}
    (cB : CharBigInBridge (F := F) P cert plan rCh) :
    CharBigInAdapter (F := F) P cert plan world rCh where
  firChar := cB.firChar
  unwrapExpr := Aiur.Generic.Expr.var
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk ev
    exact ⟨Heap.Extends.refl _, cB.toChar _ _ _ hbtvr⟩

/-! ### Section 9.4: Certified-Linker BLAKE3 Stream Templates (`C3d-4`, Zero False `hNative`/`hInput`) -/

omit [DecidableEq F] in
private theorem dataByteListRel_mono {enumName nilCtor consCtor : String}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {bs : List UInt8} {w : SourceValue F},
      DataByteListRel enumName nilCtor consCtor h₁ bs w →
      DataByteListRel enumName nilCtor consCtor h₂ bs w
  | _, _, .nil => .nil
  | _, _, .cons hat htl => .cons (ext.getElem?_eq hat) (dataByteListRel_mono ext htl)

omit [DecidableEq F] in
private theorem dataByteListRel_type {enumName nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {w : SourceValue F}
    (hr : DataByteListRel enumName nilCtor consCtor h bs w) :
    w.type = .enum enumName := by
  cases hr <;> simp

private def fields32ToDataByteListAuxLocal (d : WitnessIO.DataByteListDesc) (fsVar : String) :
    Nat → Lower.Expr
  | 0 => .construct d.enumName (some []) d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    .construct d.enumName (some []) d.consCtor
      [.index (Lower.vE fsVar) idx, .store (fields32ToDataByteListAuxLocal d fsVar k)]

private theorem evalExpr_fields32ToDataByteListAuxLocal_sound {world : World F}
    {d : WitnessIO.DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field))) :
    ∀ (k : Nat), k ≤ 32 → ∀ {h h' : Heap F} {r : SourceValue F},
      EvalExpr world [] locals (qualifyExprF F (fields32ToDataByteListAuxLocal d fsVar k)) h r h' →
      Heap.Extends h h' ∧
      DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h'
        (addr.toList.drop (32 - k)) r
  | 0, _, h, h', r, ev => by
    simp only [fields32ToDataByteListAuxLocal, qualifyExprF, Lower.qualifyExpr,
      Aiur.Generic.Expr.map, List.map, Lower.qualifyName, hNoCol, Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv ev
    cases hargs
    have hdrop : addr.toList.drop 32 = [] := by simp [List.drop_eq_nil_iff]
    exact ⟨Heap.Extends.refl _, by rw [hdrop]; exact .nil⟩
  | k + 1, hk, h, h', r, ev => by
    simp only [fields32ToDataByteListAuxLocal, qualifyExprF, Lower.qualifyExpr, Lower.vE,
      Aiur.Generic.Expr.map, List.map, Lower.qualifyName, hNoCol, Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv ev
    cases hargs with | cons evIdx hrest =>
    cases hrest with | cons evSt hnil =>
    cases hnil
    obtain ⟨_, evV, hproj⟩ := evalExpr_index_inv evIdx
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
    have hidxLt : 31 - k < 32 := by omega
    simp only [projectValue, Aiur.Library.Blake3.addressToFields] at hproj
    rw [List.getElem?_eq_getElem (by simp; omega)] at hproj
    simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map,
      pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨vTail, h1, evSub, rfl, rfl⟩ := evalExpr_store_inv evSt
    obtain ⟨extSub, hRelSub⟩ := evalExpr_fields32ToDataByteListAuxLocal_sound hNoCol hlk k (by omega) evSub
    have hTy : vTail.type = .enum (Lower.qualified d.enumName) := dataByteListRel_type hRelSub
    have hDropEq : addr.toList.drop (32 - (k + 1)) = (addr[31 - k]'hidxLt) :: addr.toList.drop (32 - k) := by
      have h1 : 32 - (k + 1) = 31 - k := by omega
      have h2 : 32 - k = (31 - k) + 1 := by omega
      rw [h1, h2, List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hat : (h1 ++ [vTail])[h1.length]? = some vTail := by simp
    refine ⟨extSub.trans (Heap.Extends.snoc h1 vTail), ?_⟩
    rw [hDropEq, hTy]
    exact .cons hat (dataByteListRel_mono (Heap.Extends.snoc h1 vTail) hRelSub)

/-- Certified soundness of `WitnessIO.fields32ToDataByteListExpr` (exact output of
`CompressionIntrinsics.lean:791-794`): builds a 32-byte `DataByteListRel` from `[Field; 32]`. -/
theorem evalExpr_fields32ToDataByteListExpr_sound {world : World F}
    {d : WitnessIO.DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr d fsVar)) h r h') :
    Heap.Extends h h' ∧
    DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h' addr.toList r := by
  have heq : WitnessIO.fields32ToDataByteListExpr d fsVar = fields32ToDataByteListAuxLocal d fsVar 32 := rfl
  rw [heq] at ev
  simpa using evalExpr_fields32ToDataByteListAuxLocal_sound hNoCol hlk 32 (Nat.le_refl _) ev

omit [Field F] [DecidableEq F] in
private theorem find?_cons_self {x : String} {v : SourceValue F} {rest : Environment F Nat} :
    ((x, v) :: rest).find? (·.1 == x) = some (x, v) := by
  simp

private theorem blake3_hash_certified_core {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    {outExpr : Aiur.Generic.Expr F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        outExpr))
    (hplainOut : isPlainExpr outExpr = true)
    (hOutSound : ∀ (locals : Environment F Nat) (addr : Blake3.Pure.Digest)
        (h1 : Heap F) (r : SourceValue F) (h' : Heap F),
      locals.find? (·.1 == "_b3_fs") =
        some ("_b3_fs", .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)) →
      EvalExpr s.world [] locals outExpr h1 r h' →
      Heap.Extends h1 h' ∧
        DataByteListRel (dataQName dOut) (ctorNameOf idxNil cNil.key) (ctorNameOf idxCons cCons.key) h'
          addr.toList r)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] =
          .ok (firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList)) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        v = firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList)
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hv⟩ => by rw [hvs, hv]; exact hBody d' v0 bytes hfb hlen)
    BoundLink.evalFnN_redirect_refl
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplain : isPlainExpr (.letValue (.bind "_b3_fs")
      (.call "Blake3::address_to_fields" (some [])
        [.call "Blake3::digest_bytes" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
      outExpr) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vFs, h1, evFs, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vDig, _, _, evDig, calA2F⟩ := evalExprN_call1_inv evFs
  obtain ⟨_, vHash, _, _, evHash, calDig⟩ := evalExprN_call1_inv evDig
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  obtain ⟨_, rfl⟩ := hb3.hash hStream calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes calDig.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.address_to_fields_digestV calA2F.toEvalFn
  obtain ⟨_, hDataRel⟩ := hOutSound _ _ _ _ _ find?_cons_self evOut.toEvalExpr
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList) r := by
    rw [hRet]
    exact DataByteListRel_to_TVR LOut hDataRel
  exact ⟨firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList,
    ⟨_, bytes, rfl, hfb, hLenBound, rfl⟩, hslots.ret_to_btvr h' _ r htvrOut⟩

/-- **S7-3 `blake3.hash` Certified-Linker Template (`C3d-4`, Unconditional `hashModel`, ZERO `hNative`):**
matches `CompressionIntrinsics.lean:791-794` (`let _b3_fs = Blake3::address_to_fields (Blake3::digest_bytes (Blake3::hash bsStream)) in fields32ToDataByteListExpr ... "_b3_fs"`)
with `chip := qualified (funName g)` directly (reflexive `hRed`) and zero false `hNative` hypothesis. -/
theorem blake3_hash_certified_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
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
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] =
          .ok (firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList)) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack :=
  blake3_hash_certified_core fc hchk hslots sIn LOut hwf
    ((isPlainExpr_qualifyExprF _).trans (WitnessIO.isPlainExpr_fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))
    (fun _ _ _ _ _ hlk ev =>
      evalExpr_fields32ToDataByteListExpr_sound (hasDoubleColon_dataName dOut) hlk ev)
    hParam hRet hBody

private theorem blake3_hash_certified_below_core {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    {outExpr : Aiur.Generic.Expr F}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        outExpr))
    (hplainOut : isPlainExpr outExpr = true)
    (hOutSound : ∀ (locals : Environment F Nat) (addr : Blake3.Pure.Digest)
        (h1 : Heap F) (r : SourceValue F) (h' : Heap F),
      locals.find? (·.1 == "_b3_fs") =
        some ("_b3_fs", .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)) →
      EvalExpr s.world [] locals outExpr h1 r h' →
      Heap.Extends h1 h' ∧
        DataByteListRel (dataQName dOut) (ctorNameOf idxNil cNil.key) (ctorNameOf idxCons cCons.key) h'
          addr.toList r)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine ⟨fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧
        bytes.length ≤ 64 * (d' + 1) ∧ d' < maxDepth ∧
        v = firByteList cNil cCons (Blake3.Pure.digest bytes).toList,
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hdLt, hv⟩ => by rw [hvs, hv]; exact hBody d' v0 bytes hfb hlen hdLt,
    fun _ _ _ _ _ _ ev => ev⟩
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplain : isPlainExpr (.letValue (.bind "_b3_fs")
      (.call "Blake3::address_to_fields" (some [])
        [.call "Blake3::digest_bytes" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
      outExpr) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vFs, h1, evFs, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vDig, _, _, evDig, calA2F⟩ := evalExprN_call1_inv evFs
  obtain ⟨_, vHash, _, _, evHash, calDig⟩ := evalExprN_call1_inv evDig
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hNat : Blake3.Pure.NativeInput bytes := by
    show bytes.length < 2 ^ 64
    omega
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hNat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes calDig.toEvalFn
  rw [hdig] at calA2F
  obtain ⟨rfl, rfl⟩ := hb3.address_to_fields_digestV calA2F.toEvalFn
  obtain ⟨_, hDataRel⟩ := hOutSound _ _ _ _ _ find?_cons_self evOut.toEvalExpr
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firByteList cNil cCons (Blake3.Pure.digest bytes).toList) r := by
    rw [hRet]
    exact DataByteListRel_to_TVR LOut hDataRel
  exact ⟨firByteList cNil cCons (Blake3.Pure.digest bytes).toList,
    ⟨_, bytes, rfl, hfb, hLenBound, hdLt, rfl⟩, hslots.ret_to_btvr h' _ r htvrOut⟩

/-- **S7-3 `blake3.hash` Depth-Capped Certified Template (`C3d-4`, Exact `Blake3.Pure.digest`, ZERO `hNative`):**
for any `maxDepth ≤ 2^57` (e.g. `maxDepth = natLimit = 2^56`), derives `Blake3.Pure.NativeInput bytes`
automatically from `bytes.length ≤ 64 * (d' + 1)` and rewrites `cvBytes (hashModel bytes) = Blake3.Pure.digest bytes`. -/
theorem blake3_hash_certified_bigBoundSoundRelativeBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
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
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth :=
  blake3_hash_certified_below_core hMax fc hchk hslots sIn LOut hwf
    ((isPlainExpr_qualifyExprF _).trans (WitnessIO.isPlainExpr_fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))
    (fun _ _ _ _ _ hlk ev =>
      evalExpr_fields32ToDataByteListExpr_sound (hasDoubleColon_dataName dOut) hlk ev)
    hParam hRet hBody

/-- **S7-3 `blake3.hash_words` Certified-Linker Template (`C3d-4`, Unconditional `hashModel`, ZERO `hInput` `NativeInput`):**
matches `CompressionIntrinsics.lean:809-812` (`let _b3_ws = Blake3::pack_digest (Blake3::hash (sIn.unwrapExpr argNm)) in fields8ToDigestWordsExpr ... "_b3_ws"`
for ANY `sIn : StreamInBridge` — supporting `DataByteList` adapters as well as zero-copy `Bytes::Stream`!),
with `chip := qualified (funName g)` directly (reflexive `hRed`). -/
theorem blake3_hash_words_certified_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  let dDesc : WitnessIO.DigestWordsDesc := { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key }
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bytes hfb hlen)
    BoundLink.evalFnN_redirect_refl
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplainOut : isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws")) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dDesc "_b3_ws"
  have hplain : isPlainExpr (.letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws"))) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vWs, h1, evCall, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vHash, _, _, evHash, calPack⟩ := evalExprN_call1_inv evCall
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  obtain ⟨_, rfl⟩ := hb3.hash hStream calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest calPack.toEvalFn
  have hno : hasDoubleColon (dataName dOut).toList = false := hasDoubleColon_dataName dOut
  have evOutE := evOut.toEvalExpr
  simp only [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, Lower.qualifyExpr, Lower.vE,
    Aiur.Generic.Expr.map, List.map_map, Function.comp_def,
    Lower.qualifyName, hno, Bool.false_eq_true, ↓reduceIte] at evOutE
  obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evOutE
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := "_b3_ws") (xs := xs) (by simp)
    (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
  have hListEq : ((List.range 8).map fun i => xs.getD i (.tuple [])) = xs := by
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hListEq]
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by
    rw [hRet]
    exact TVR_firDigestWords_unboxed hlay hUnboxed h' (Aiur.Library.Blake3.hashModel bytes)
  exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    ⟨_, bytes, rfl, hfb, hLenBound, rfl⟩, hslots.ret_to_btvr h' _ _ htvrOut⟩

/-- **S7-3 `blake3.hash_words` Depth-Capped Certified Template (`C3d-4`, ZERO `hInput` `NativeInput`):**
for any `maxDepth ≤ 2^57`, automatically derives `Blake3.Pure.NativeInput bytes` and exposes
`Blake3.Pure.cvBytes (hashModel bytes) = Blake3.Pure.digest bytes` inside `hBody`. -/
theorem blake3_hash_words_certified_bigBoundSoundRelativeBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  let dDesc : WitnessIO.DigestWordsDesc := { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key }
  refine ⟨fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        Blake3.Pure.NativeInput bytes ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hnat, hdig, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hlen hnat hdig,
    fun _ _ _ _ _ _ ev => ev⟩
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplainOut : isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws")) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dDesc "_b3_ws"
  have hplain : isPlainExpr (.letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws"))) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vWs, h1, evCall, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vHash, _, _, evHash, calPack⟩ := evalExprN_call1_inv evCall
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hNat : Blake3.Pure.NativeInput bytes := by show bytes.length < 2 ^ 64; omega
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hNat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest calPack.toEvalFn
  have hno : hasDoubleColon (dataName dOut).toList = false := hasDoubleColon_dataName dOut
  have evOutE := evOut.toEvalExpr
  simp only [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, Lower.qualifyExpr, Lower.vE,
    Aiur.Generic.Expr.map, List.map_map, Function.comp_def,
    Lower.qualifyName, hno, Bool.false_eq_true, ↓reduceIte] at evOutE
  obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evOutE
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := "_b3_ws") (xs := xs) (by simp)
    (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
  have hListEq : ((List.range 8).map fun i => xs.getD i (.tuple [])) = xs := by
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hListEq]
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by
    rw [hRet]
    exact TVR_firDigestWords_unboxed hlay hUnboxed h' (Aiur.Library.Blake3.hashModel bytes)
  exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    ⟨_, bytes, rfl, hfb, hLenBound, hNat, hdig, rfl⟩, hslots.ret_to_btvr h' _ _ htvrOut⟩

/-! ### Section 9.5: Adapted `KernelPrim` `BigBoundSoundRelative` / `Below` Templates (All 17 `ixvm.prim.*`, `C3d-5` + `C3d-6`) -/

omit [Field F] [DecidableEq F] in
private theorem find?_append_of_not_mem {env1 env2 : Environment F Nat} {x : String}
    (hNone : ∀ p ∈ env1, p.1 ≠ x) :
    (env1 ++ env2).find? (·.1 == x) = env2.find? (·.1 == x) := by
  rw [List.find?_append]
  have h1 : env1.find? (·.1 == x) = none := by
    rw [List.find?_eq_none]
    intro p hp
    rw [beq_false_of_ne (hNone p hp)]
    decide
  rw [h1, Option.none_or]

/-- 1. Adapted `ixvm.prim.int_neg` (`KernelPrim::int_neg`, `C3d-6`). -/
theorem kernelPrim_int_neg_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (iA.firOut (Ix.Kernel.primIntNeg a))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA a, vs = [vA] ∧ iA.firSignedNat vA a ∧ v = iA.firOut (Ix.Kernel.primIntNeg a))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA a ha; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | _⟩
  · cases hbtvrs
  · cases hbtvrs with | cons h1 t1 =>
    cases t1
    have hplain : isPlainExpr (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _ (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0)] _ (by simp) h1 evBody
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' (pfxA ++ [(aNm, w0)]) _ evWrap
    obtain ⟨_, vArgA, _, _, evArgA, calOp⟩ := evalExprN_call1_inv evCall
    have hLkA : (pfxA ++ [(aNm, w0)]).find? (·.1 == aNm) = some (aNm, w0) := by
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    obtain ⟨rfl, hrA⟩ := hEvalA (pfxA ++ [(aNm, w0)]) (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨_, hrOut⟩ := kc.primIntNeg_raw a vArgA _ vRaw h1' hrA calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    exact ⟨iA.firOut (Ix.Kernel.primIntNeg a), ⟨_, a, rfl, hfa, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1

/-- 2. Adapted `ixvm.prim.int_nat_abs` (`KernelPrim::int_nat_abs`, `C3d-6`). -/
theorem kernelPrim_int_nat_abs_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack : Nat} {rInt rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan world rOut)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ vA a, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA a, vs = [vA] ∧ iA.firSignedNat vA a ∧ v = .lit (.nat (Ix.Kernel.primIntNatAbs a)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA a ha; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | _⟩
  · cases hbtvrs
  · cases hbtvrs with | cons h1 t1 =>
    cases t1
    have hplain : isPlainExpr (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (lOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0)] _ (by simp) h1 evBody
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := lOut.eval_wrapN d' (pfxA ++ [(aNm, w0)]) _ evWrap
    obtain ⟨_, vArgA, _, _, evArgA, calOp⟩ := evalExprN_call1_inv evCall
    have hLkA : (pfxA ++ [(aNm, w0)]).find? (·.1 == aNm) = some (aNm, w0) := by
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    obtain ⟨rfl, hrA⟩ := hEvalA (pfxA ++ [(aNm, w0)]) (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨_, hrc⟩ := kc.primIntNatAbs_raw a vArgA _ vRaw h1' hrA calOp.toEvalFn
    obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hrc
    rw [hRet]
    exact ⟨.lit (.nat (Ix.Kernel.primIntNatAbs a)), ⟨_, a, rfl, hfa, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1

/-- Generic binary `SignedNat × SignedNat → SignedNat` adapted certifier (`int_add`, `int_sub`,
`int_mul`, `int_ediv`, `int_emod`, `C3d-6`). -/
theorem kernelPrim_int_binop_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chipOp aNm bNm : String} {slope slack : Nat} {rInt : BigRep}
    {opFn : Ix.Kernel.SignedNat → Ix.Kernel.SignedNat → Ix.Kernel.SignedNat}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm)
    (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hOpContract : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
      EvalFn world chipOp [va, vb] h r h' →
      Heap.Extends h h' ∧ RepSignedNat h' (opFn a b) r)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (opFn a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA vB a b, vs = [vA, vB] ∧ iA.firSignedNat vA a ∧ iA.firSignedNat vB b ∧
        v = iA.firOut (opFn a b))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA vB a b ha hb; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · cases hbtvrs
  · cases hbtvrs with | cons _ t1 => cases t1
  · cases hbtvrs with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    have hplain : isPlainExpr (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, iA.argExpr bNm])))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _
        (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr])))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evB, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0), (bNm, w1)] _ (by simp) h1 evBody
    have hLkB1 : (pfxA ++ [(aNm, w0), (bNm, w1)]).find? (·.1 == bNm) = some (bNm, w1) := by
      rw [find?_append_of_not_mem (x := bNm) (fun p hp hEq => hFreshB (hEq ▸ hPfxA p hp))]
      simp [beq_false_of_ne hab]
    obtain ⟨pfxB, b, hfb, hPfxB, evWrap, hEvalB⟩ := iA.eval_unwrapN d' bNm (pfxA ++ [(aNm, w0), (bNm, w1)]) _ hLkB1 h2 evB
    let envAB := pfxB ++ (pfxA ++ [(aNm, w0), (bNm, w1)])
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' envAB _ evWrap
    obtain ⟨_, vArgA, vArgB, _, _, _, evArgA, evArgB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    have hLkA : envAB.find? (·.1 == aNm) = some (aNm, w0) := by
      dsimp only [envAB]
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => hFreshA (hEq ▸ hPfxB p hp)),
          find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    have hLkB2 : envAB.find? (·.1 == bNm) = some (bNm, w1) := by
      dsimp only [envAB]
      rw [find?_append_of_not_mem (x := bNm) (fun p hp hEq => iA.not_mem_boundNames bNm (hEq ▸ hPfxB p hp))]
      exact hLkB1
    have hAEnv : ∀ x ∈ iA.boundNames aNm, envAB.find? (·.1 == x) = (pfxA ++ [(aNm, w0), (bNm, w1)]).find? (·.1 == x) :=
      fun x hx => find?_append_of_not_mem (x := x) (fun p hp hEq => hDisjAB x hx (hEq ▸ hPfxB p hp))
    obtain ⟨rfl, hrA⟩ := hEvalA envAB hAEnv hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨rfl, hrB⟩ := hEvalB envAB (fun _ _ => rfl) hLkB2 evArgB (Heap.Extends.refl _)
    obtain ⟨_, hrOut⟩ := hOpContract a b vArgA vArgB _ vRaw h1' hrA hrB calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    exact ⟨iA.firOut (opFn a b), ⟨_, _, a, b, rfl, hfa, hfb, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1 with | cons _ t2 => cases t2

/-- 3. Adapted `ixvm.prim.int_add` (`C3d-6`). -/
theorem kernelPrim_int_add_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntAdd a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntAdd_raw hwf hParam hRet hBody

/-- 4. Adapted `ixvm.prim.int_sub` (`C3d-6`). -/
theorem kernelPrim_int_sub_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntSub a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntSub_raw hwf hParam hRet hBody

/-- 5. Adapted `ixvm.prim.int_mul` (`C3d-6`). -/
theorem kernelPrim_int_mul_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntMul a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntMul_raw hwf hParam hRet hBody

/-- 6. Adapted `ixvm.prim.int_ediv` (`C3d-6`). -/
theorem kernelPrim_int_ediv_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntEdiv a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntEdiv_raw hwf hParam hRet hBody

/-- 7. Adapted `ixvm.prim.int_emod` (`C3d-6`). -/
theorem kernelPrim_int_emod_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntEmod a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntEmod_raw hwf hParam hRet hBody

/-- Generic `SignedNat × Limbs → SignedNat` adapted certifier (`int_bdiv`, `int_bmod`, `int_pow`, `C3d-6`). -/
theorem kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chipOp aNm mNm : String} {slope slack : Nat} {rInt rLimb : BigRep}
    {opFn : Ix.Kernel.SignedNat → Nat → Ix.Kernel.SignedNat}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hOpContract : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
      EvalFn world chipOp [va, pm] h r h' →
      Heap.Extends h h' ∧ RepSignedNat h' (opFn a m) r)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (opFn a m))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA a m, vs = [vA, .lit (.nat m)] ∧ iA.firSignedNat vA a ∧ v = iA.firOut (opFn a m))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, a, m, hvs, ha, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA a m ha; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · cases hbtvrs
  · cases hbtvrs with | cons _ t1 => cases t1
  · cases hbtvrs with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    have hplain : isPlainExpr (iA.unwrapWrap aNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _
        (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr, lIn.isPlain_unwrap]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0), (mNm, w1)] _ (by simp) h1 evBody
    let envA := pfxA ++ [(aNm, w0), (mNm, w1)]
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' envA _ evWrap
    obtain ⟨_, vArgA, vArgM, hA, hM, _, evArgA, evArgM, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    have hLkA : envA.find? (·.1 == aNm) = some (aNm, w0) := by
      dsimp only [envA]
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    have hLkM : envA.find? (·.1 == mNm) = some (mNm, w1) := by
      dsimp only [envA]
      rw [find?_append_of_not_mem (x := mNm) (fun p hp hEq => hFreshM (hEq ▸ hPfxA p hp))]
      simp [beq_false_of_ne ham]
    obtain ⟨rfl, hrA⟩ := hEvalA envA (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨extM, m, rfl, hmRep⟩ := lIn.eval_unwrap mNm envA hLkM h2 evArgM.toEvalExpr
    obtain ⟨_, hrOut⟩ := hOpContract a m vArgA vArgM hM vRaw h1'
      (KernelPrimSpec.repIntRaw_mono extM hrA) hmRep calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    exact ⟨iA.firOut (opFn a m), ⟨_, a, m, rfl, hfa, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1 with | cons _ t2 => cases t2

/-- 8. Adapted `ixvm.prim.int_bdiv` (`C3d-6`). -/
theorem kernelPrim_int_bdiv_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm mNm : String}
    {slope slack : Nat} {rInt rLimb : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (Ix.Kernel.primIntBdiv a m))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative iA lIn ham hFreshM
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntBdiv_raw hwf hParam hRet hBody

/-- 9. Adapted `ixvm.prim.int_bmod` (`C3d-6`). -/
theorem kernelPrim_int_bmod_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm mNm : String}
    {slope slack : Nat} {rInt rLimb : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (Ix.Kernel.primIntBmod a m))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative iA lIn ham hFreshM
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntBmod_raw hwf hParam hRet hBody

/-- 10. Adapted `ixvm.prim.int_pow` (`C3d-6`). -/
theorem kernelPrim_int_pow_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm eNm : String}
    {slope slack : Nat} {rInt rLimb : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a e, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat e)] = .ok (iA.firOut (Ix.Kernel.primIntPow a e))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative iA lIn hae hFreshE
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntPow_raw hwf hParam hRet hBody

/-- 11. Adapted `ixvm.prim.bitvec_to_nat` (`C3d-6`). -/
theorem kernelPrim_bitvec_to_nat_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {wNm nNm : String}
    {slope slack : Nat} {rW rN rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (lW : LimbsBigInAdapter (F := F) P cert plan world rW)
    (lN : LimbsBigInAdapter (F := F) P cert plan world rN)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan world rOut)
    (hwn : wNm ≠ nNm)
    (hwf : WorldHasFn world (qualified (funName g)) [wNm, nNm]
      (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rW, rN])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w n,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ w n, vs = [.lit (.nat w), .lit (.nat n)] ∧ v = .lit (.nat (Ix.Kernel.primBitVecToNat w n)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨w, n, hvs, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody w n; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])) = true :=
    lOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, lW.isPlain_unwrap, lN.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := lOut.eval_wrapN d' [(wNm, _), (nNm, _)] _ evBody
  obtain ⟨_, pw, pn, hW, hN, _, evW, evNArg, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extW, w, rfl, hwRep⟩ := lW.eval_unwrap wNm [(wNm, _), (nNm, _)] (by simp) h1 evW.toEvalExpr
  obtain ⟨extN, n, rfl, hnRep⟩ := lN.eval_unwrap nNm [(wNm, _), (nNm, _)] (by simp [beq_false_of_ne hwn])
    (h2.extend extW) evNArg.toEvalExpr
  obtain ⟨_, hrc⟩ := kc.primBitVecToNat w n pw pn hN vRaw h1'
    (KernelPrimSpec.repLimbs_mono extN hwRep) hnRep calOp.toEvalFn
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hrc
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBitVecToNat w n)), ⟨w, n, rfl, rfl⟩, hbtvrOut⟩

/-- 12. Adapted `ixvm.prim.bitvec_ult` (`C3d-6`). -/
theorem kernelPrim_bitvec_ult_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {wNm lNm rNm : String}
    {slope slack : Nat} {rW rL rR rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (lW : LimbsBigInAdapter (F := F) P cert plan world rW)
    (lL : LimbsBigInAdapter (F := F) P cert plan world rL)
    (lR : LimbsBigInAdapter (F := F) P cert plan world rR)
    (bOut : BoolBigOutAdapter (F := F) P cert plan world rOut)
    (hwl : wNm ≠ lNm) (hwr : wNm ≠ rNm) (hlr : lNm ≠ rNm)
    (hwf : WorldHasFn world (qualified (funName g)) [wNm, lNm, rNm]
      (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
        [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rW, rL, rR])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w l r_,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ w l r_, vs = [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] ∧
        v = bOut.firBool (Ix.Kernel.primBitVecUlt w l r_))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨w, l, r_, hvs, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody w l r_; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3
  have hplain : isPlainExpr (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
      [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])) = true :=
    bOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, lW.isPlain_unwrap, lL.isPlain_unwrap, lR.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := bOut.eval_wrapN d' [(wNm, _), (lNm, _), (rNm, _)] _ evBody
  obtain ⟨_, pw, pl, pr, hW, hL, hR, _, evW, evL, evR, calOp⟩ := KernelPrimSpec.evalExprN_call3_inv evCall
  obtain ⟨extW, w, rfl, hwRep⟩ := lW.eval_unwrap wNm [(wNm, _), (lNm, _), (rNm, _)] (by simp) h1 evW.toEvalExpr
  obtain ⟨extL, l, rfl, hlRep⟩ := lL.eval_unwrap lNm [(wNm, _), (lNm, _), (rNm, _)]
    (by simp [beq_false_of_ne hwl]) (h2.extend extW) evL.toEvalExpr
  obtain ⟨extR, r_, rfl, hrRep⟩ := lR.eval_unwrap rNm [(wNm, _), (lNm, _), (rNm, _)]
    (by simp [beq_false_of_ne hwr, beq_false_of_ne hlr]) (h3.extend (extW.trans extL)) evR.toEvalExpr
  obtain ⟨_, rfl⟩ := kc.primBitVecUlt w l r_ pw pl pr hR vRaw h1'
    (KernelPrimSpec.repLimbs_mono (extL.trans extR) hwRep)
    (KernelPrimSpec.repLimbs_mono extR hlRep) hrRep calOp.toEvalFn
  obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ rfl
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBitVecUlt w l r_), ⟨w, l, r_, rfl, rfl⟩, hbtvrOut⟩

/-- 13. Adapted `ixvm.prim.str_eq` (`KernelPrim::bytestream_eq`, `C3d-6`), exposing
`bytesCommonPrefixLen sa sb ≤ d'` directly inside `hBody`. -/
theorem kernelPrim_str_eq_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rStream rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (bOut : BoolBigOutAdapter (F := F) P cert plan world rOut)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      bytesCommonPrefixLen sa sb ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sA.firBytes vA sa ∧ sA.firBytes vB sb ∧
        bytesCommonPrefixLen sa sb ≤ d' ∧ v = bOut.firBool (Ix.Kernel.primBytesEq sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hp, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hp)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])) = true :=
    bOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := bOut.eval_wrapN d' [(aNm, _), (bNm, _)] _ evBody
  obtain ⟨dOp, pa, pb, hA, hB, hltOp, evA, evB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extA, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _), (bNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨extB, sb, hfb, hsB⟩ := sA.eval_unwrap bNm [(aNm, _), (bNm, _)] (by simp [beq_false_of_ne hab])
    (h2.extend extA) evB.toEvalExpr
  obtain ⟨rfl, rfl, hpref⟩ := kc.primBytesEq_N dOp sa sb pa pb hB vRaw h1'
    (WitnessIO.ByteStreamRel.mono extB hsA) hsB calOp
  obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ rfl
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBytesEq sa sb),
    ⟨_, _, sa, sb, rfl, hfa, hfb, by omega, rfl⟩, hbtvrOut⟩

/-- 14. Adapted `ixvm.prim.str_append` (`KernelPrim::bytestream_concat`, `C3d-6`), exposing
`sa.length ≤ d'` directly inside `hBody`. -/
theorem kernelPrim_str_append_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (sA.firOut (Ix.Kernel.primBytesAppend sa sb))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sA.firBytes vA sa ∧ sA.firBytes vB sb ∧
        sa.length ≤ d' ∧ v = sA.firOut (Ix.Kernel.primBytesAppend sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hl, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hl)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])) = true :=
    sA.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1', evCall, hWrapOut⟩ := sA.eval_wrapN d' [(aNm, _), (bNm, _)] _ evBody
  obtain ⟨dOp, pa, pb, hA, hB, hltOp, evA, evB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extA, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _), (bNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨extB, sb, hfb, hsB⟩ := sA.eval_unwrap bNm [(aNm, _), (bNm, _)] (by simp [beq_false_of_ne hab])
    (h2.extend extA) evB.toEvalExpr
  obtain ⟨_, hsOut, hlen⟩ := kc.primBytesAppend_N dOp sa sb pa pb hB sPtr h1'
    (WitnessIO.ByteStreamRel.mono extB hsA) hsB calOp
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hsOut
  rw [hRet]
  exact ⟨sA.firOut (Ix.Kernel.primBytesAppend sa sb),
    ⟨_, _, sa, sb, rfl, hfa, hfb, by omega, rfl⟩, hbtvrOut⟩

/-- 15a. **S7-3 Sound `ixvm.prim.str_byte_size` (`.bigNat` via `klimbs_of_field`, `C3d-5` + `C3d-6`, ZERO `hLenBound`):**
matches `KernelPrimLink.lean:1103-1104` (`KernelPrim::klimbs_of_field (KernelPrim::bytestream_len (sA.unwrapExpr aNm))`).
For any `maxDepth ≤ natLimit` (`= 2^56`, satisfied by every finite proof trace with `rows.length ≤ 2^39`),
`sa.length ≤ dOp < d' < maxDepth ≤ natLimit` is derived directly from `EvalFnN` depth — ZERO false `hLenBound`! -/
theorem kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
    {g : FunId} {aNm : String} {slope slack maxDepth : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ natLimit)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    BigBoundSoundRelativeBelow P cert plan world g (qualified (funName g)) slope slack maxDepth := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine ⟨fun d' vs v =>
      ∃ vA sa, vs = [vA] ∧ sA.firBytes vA sa ∧ sa.length ≤ d' ∧
        v = .lit (.nat (Ix.Kernel.primBytesLen sa)),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨vA, sa, hvs, ha, hl, hv⟩ => by subst hvs; subst hv; exact hBody d' vA sa ha hl,
    fun _ _ _ _ _ _ ev => ev⟩
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::klimbs_of_field" (some [])
      [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨_, vLen, h1', _, evLen, calKof⟩ := evalExprN_call1_inv evBody
  obtain ⟨dOp, pa, hA, hltOp, evA, calLen⟩ := evalExprN_call1_inv evLen
  obtain ⟨_, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  have hdOpLt : dOp < natLimit := by omega
  obtain ⟨_, hrc, hlen⟩ := kc.primBytesLen_klimbs_N dOp sa pa hA vLen h1' r h' hdOpLt hsA calLen calKof.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, hfa, by omega, rfl⟩,
    .bigNat hrc.toRepLimbs⟩

/-- 15b. **S7-3 Sound `ixvm.prim.str_byte_size` (`.base (.nat bOut)`, `C3d-5` + `C3d-6`, ZERO `hLenBound`):**
matches `KernelPrimLink.lean:1098` (`KernelPrim::bytestream_len (sA.unwrapExpr aNm)`).
For any `maxDepth ≤ min bOut natLimit`, `sa.length ≤ dOp < d' < maxDepth ≤ min bOut natLimit`
is derived directly from `EvalFnN` depth — ZERO false `hLenBound`! -/
theorem kernelPrim_str_byte_size_field_adapted_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
    {g : FunId} {aNm : String} {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ min bOut natLimit)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    BigBoundSoundRelativeBelow P cert plan world g (qualified (funName g)) slope slack maxDepth := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine ⟨fun d' vs v =>
      ∃ vA sa, vs = [vA] ∧ sA.firBytes vA sa ∧ sa.length ≤ d' ∧
        v = .lit (.nat (Ix.Kernel.primBytesLen sa)),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨vA, sa, hvs, ha, hl, hv⟩ => by subst hvs; subst hv; exact hBody d' vA sa ha hl,
    fun _ _ _ _ _ _ ev => ev⟩
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨dOp, pa, hA, hltOp, evA, calLen⟩ := evalExprN_call1_inv evBody
  obtain ⟨_, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨rfl, rfl, hlen⟩ := kc.primBytesLen_N dOp sa pa hA r h' hsA calLen
  have hlt : Ix.Kernel.primBytesLen sa < min bOut natLimit := by
    rw [Ix.Kernel.primBytesLen_list]; omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, hfa, by omega, rfl⟩, .nat hlt⟩

/-- 16a. Adapted `ixvm.prim.str_last_char` (`.base (.nat bOut)` with `1114112 ≤ bOut`, `C3d-6`),
exposing `∃ cs, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d'`. -/
theorem kernelPrim_str_last_char_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack bOut : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hbOut : 1114112 ≤ bOut)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA bs, vs = [vA] ∧ sA.firBytes vA bs ∧
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') ∧
        v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by subst hvs; subst hv; exact hBody d' vA bs ha hutf)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨dOp, pa, hA, hltOp, evA, calOp⟩ := evalExprN_call1_inv evBody
  obtain ⟨_, bs, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩ := kc.primUtf8LastChar_N dOp bs pa hA r h' hsA calOp
  have hltMax : Ix.Kernel.primUtf8LastChar bs < 1114112 := by
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')
  have hlt : Ix.Kernel.primUtf8LastChar bs < min bOut natLimit := by
    have hnl : 1114112 < natLimit := by decide
    omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ⟨_, bs, rfl, hfa, ⟨cs, hcs, by omega, by omega⟩, rfl⟩, .nat hlt⟩

/-- 16b. Adapted `ixvm.prim.str_last_char` (`.bigNat` via `klimbs_of_field`, `C3d-6`,
matching `KernelPrimLink.lean:1103-1104`). Note: because `primUtf8LastChar bs < 1114112 < natLimit`
always holds unconditionally, this template requires NO `maxDepth` cap! -/
theorem kernelPrim_str_last_char_bigNat_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  have kbase := KernelPrimContracts.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA bs, vs = [vA] ∧ sA.firBytes vA bs ∧
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') ∧
        v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by subst hvs; subst hv; exact hBody d' vA bs ha hutf)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::klimbs_of_field" (some [])
      [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨_, vCp, h1', _, evCp, calKof⟩ := evalExprN_call1_inv evBody
  obtain ⟨dOp, pa, hA, hltOp, evA, calOp⟩ := evalExprN_call1_inv evCp
  obtain ⟨_, bs, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩ := kc.primUtf8LastChar_N dOp bs pa hA vCp h1' hsA calOp
  have hltMax : Ix.Kernel.primUtf8LastChar bs < natLimit := by
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact lt_trans (KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')) (by decide)
  obtain ⟨_, hrc⟩ := kbase.klimbs_of_field_nat fc hltMax calKof.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ⟨_, bs, rfl, hfa, ⟨cs, hcs, by omega, by omega⟩, rfl⟩, .bigNat hrc.toRepLimbs⟩

/-- 17. Adapted `ixvm.prim.str_utf8_encode` (`KernelPrim::utf8_encode_prepend`, `C3d-6`, O(1)). -/
theorem kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {cpNm tlNm : String}
    {slope slack : Nat} {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (cA : CharBigInAdapter (F := F) P cert plan world rCh)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vCh vTl (ch : Char) bs, cA.firChar vCh ch → sA.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [vCh, vTl] = .ok (sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ (vCh vTl : IxCC.Fir.Val) (ch : Char) (bs : List UInt8), vs = [vCh, vTl] ∧ cA.firChar vCh ch ∧ sA.firBytes vTl bs ∧
        v = sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vCh, vTl, ch, bs, hvs, hc, hb, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vCh vTl ch bs hc hb; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])) = true :=
    sA.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, cA.isPlain_unwrap, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1', evCall, hWrapOut⟩ := sA.eval_wrapN d' [(cpNm, _), (tlNm, _)] _ evBody
  obtain ⟨_, vCp, ptl, hCp, hTl, _, evCp, evTl, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extCp, ch, hfc, rfl⟩ := cA.eval_unwrap cpNm [(cpNm, _), (tlNm, _)] (by simp) h1 evCp.toEvalExpr
  obtain ⟨_, bs, hfb, hsTl⟩ := sA.eval_unwrap tlNm [(cpNm, _), (tlNm, _)] (by simp [beq_false_of_ne hct])
    (h2.extend extCp) evTl.toEvalExpr
  obtain ⟨_, hsOut⟩ := kc.primUtf8EncodePrepend ch bs ptl hTl sPtr h1' hsTl calOp.toEvalFn
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hsOut
  rw [hRet]
  exact ⟨sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs), ⟨_, _, ch, bs, rfl, hfc, hfb, rfl⟩, hbtvrOut⟩

end S7SoundnessRepairs

/-! ### Section 9.6: Mechanical Axiom Fences for S7-3 Soundness Repairs -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_certified_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_certified_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_words_certified_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_certified_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_int_add_adapted_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_int_add_adapted_bigBoundSoundRelative

end IxCC.AiurBackend.CodecBytesBoundSound

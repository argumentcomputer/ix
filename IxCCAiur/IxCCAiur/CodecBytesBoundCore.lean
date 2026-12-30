import IxCCAiur.BoundSoundDefs
import IxCCAiur.BigNatWholeCore
import IxCCAiur.BigNatChainBridgeDefs
import IxCCAiur.BytesPrimSpec
import IxCCAiur.CodecPrimSpec
import IxCCAiur.CodecPrimLinkCore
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


end IxCC.AiurBackend.CodecBytesBoundSound

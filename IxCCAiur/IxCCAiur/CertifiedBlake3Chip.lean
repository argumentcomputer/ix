import IxCCAiur.CertifiedBlake3FirCompress
import IxCCAiur.CompressionIntrinsicsStarkWireProof
import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.Compression.CompressWrapCoreSpec

/-! # Chip side of the `blake3.compress` binding

The compression link replaces the body of a function bound to `blake3.compress` by
`blake3CompressStructBody`, which unpacks a `Digest32` and a `Block16` (structures of `UInt32`
fields), calls `Blake3::compress`, and packs a `Digest32`. This module states the meaning of that
body on the values the compiled program passes:

* `U32StructLayout`: a single-constructor data type of `n` fields of representation `.w32`,
  unboxed, whose constructor key has a unique row in the program's constructor table;
* `tvr_u32Struct_inv` / `tvr_u32Struct_mk`: under such a layout the Fir ↔ Aiur relation `TVR`
  at `.data d` relates exactly `.ctor c (ws.map wv)` and the nominal construct of `ws`;
* `blake3Compress_chipSpec`: the bound function satisfies `BoundLink.ChipSpec` against the
  `UInt32` semantics `StarkWire.blake3Compress`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.CertifiedBlake3Chip

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (qualified qualifyName qualifyExprF ctorNameOf isPlainExpr
  isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn evalFn_plain_inv)
open IxCC.AiurBackend.TypedRep (Rep repOf dataIsPtr dataFieldNeedsPtr dataQName scanFeatures)
open IxCC.AiurBackend.TypedGadgets (isU32Val)
open IxCC.AiurBackend.TypedBackward (TVR TVRs TVRDataFields)
open IxCC.AiurBackend.BoundLink (ChipSpec funParamReps funRetRep)
open IxCC.AiurBackend.CompressionIntrinsics (U32StructSpec blake3CompressStructBody)
open IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof
  (Digest32StructVal Block16StructVal u64OfLoHi evalExpr_blake3CompressStructBody_sound)
open IxCC.AiurBackend.FirSym (digestVal blockVal dList bList)
open StarkWire (Digest32 Block16)

variable {F : Type} [Field F]

/-- A single-constructor data type `d` of `n` unboxed `UInt32` fields, whose constructor key `k`
has the unique row `idx` in `P.ctors`. -/
structure U32StructLayout (P : Program) (cert : ShapeCert) (d : Nat) (k : CtorKey) (idx n : Nat)
    : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? d = some D ∧
    ∃ fl : List Shape, D.ctors = [(k, fl)] ∧ fl.length = n ∧
      ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w32
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idx]? = some e ∧ e.key = k ∧ e.arity = n
  uniq : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = k → i = idx
  noPtr : dataIsPtr P cert (scanFeatures P) d = false

theorem tvr_w32_inv {P : Program} {cert : ShapeCert} {h : Heap F} {v : IxCC.Fir.Val}
    {w : SourceValue F} (ht : TVR P cert (scanFeatures P) h .w32 v w) :
    ∃ x : UInt32, v = FirSym.wv x ∧ w = Blake3Spec.wv x := by
  cases ht with
  | @w32 n _ hw =>
    have hlt := TypedGadgets.isU32Val_lt hw
    refine ⟨UInt32.ofNat n, ?_, Blake3Spec.wv_of_isU32Val hw⟩
    simp only [FirSym.wv, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by simpa [U32.base] using hlt)]

theorem tvr_w32_mk {P : Program} {cert : ShapeCert} {h : Heap F} (x : UInt32) :
    TVR P cert (scanFeatures P) h .w32 (FirSym.wv x) (Blake3Spec.wv x) :=
  .w32 (Blake3Spec.isU32Val_wv x)

private theorem fields_w32_inv {P : Program} {cert : ShapeCert} {h : Heap F} {d : Nat} :
    ∀ {fl : List Shape} {fs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w32) →
      TVRDataFields P cert (scanFeatures P) h d fl fs ws →
      ∃ xs : List UInt32, xs.length = fl.length ∧ fs = xs.map FirSym.wv ∧
        ws = xs.map Blake3Spec.wv
  | [], _, _, _, .nil => ⟨[], rfl, rfl, rfl⟩
  | sh :: fl, _, _, hreps, .consInline _ hd tl => by
    have hsh := hreps sh List.mem_cons_self
    rw [hsh] at hd
    obtain ⟨x, rfl, rfl⟩ := tvr_w32_inv hd
    obtain ⟨xs, hl, rfl, rfl⟩ := fields_w32_inv (fun s hs => hreps s (List.mem_cons_of_mem _ hs)) tl
    exact ⟨x :: xs, by simp [hl], rfl, rfl⟩
  | sh :: _, _, _, hreps, .consPtr hptr _ _ _ => by
    rw [hreps sh List.mem_cons_self] at hptr
    simp [dataFieldNeedsPtr] at hptr

private theorem fields_w32_mk {P : Program} {cert : ShapeCert} {h : Heap F} {d : Nat} :
    ∀ {fl : List Shape} {xs : List UInt32}, fl.length = xs.length →
      (∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .w32) →
      TVRDataFields P cert (scanFeatures P) h d fl (xs.map FirSym.wv) (xs.map Blake3Spec.wv)
  | [], [], _, _ => .nil
  | sh :: fl, x :: xs, hl, hreps => by
    have hsh := hreps sh List.mem_cons_self
    refine .consInline (by rw [hsh]; simp [dataFieldNeedsPtr]) (by rw [hsh]; exact tvr_w32_mk x)
      (fields_w32_mk (Nat.succ.inj hl) (fun s hs => hreps s (List.mem_cons_of_mem _ hs)))
  | [], _ :: _, hl, _ => by cases hl
  | _ :: _, [], hl, _ => by cases hl

/-- Inversion of `TVR` at a `UInt32` structure layout. -/
theorem tvr_u32Struct_inv {P : Program} {cert : ShapeCert} {h : Heap F} {d idx n : Nat}
    {k : CtorKey} (L : U32StructLayout P cert d k idx n) {v : IxCC.Fir.Val} {w : SourceValue F}
    (ht : TVR P cert (scanFeatures P) h (.data d) v w) :
    ∃ (c : CtorInfo) (xs : List UInt32), c.key = k ∧ xs.length = n ∧
      v = .ctor c (xs.map FirSym.wv) ∧
      w = .construct (dataQName d) (ctorNameOf idx k) (xs.map Blake3Spec.wv) := by
  obtain ⟨D, hD, fl, hctors, hfl, hreps⟩ := L.data
  cases ht with
  | @dataVal _ D' c fl' idx' e fs ws hnoPtr hdata hctor atIdx keyEq arityEq flLen fields =>
    rw [hD] at hdata
    cases hdata
    rw [hctors] at hctor
    simp only [List.mem_singleton, Prod.mk.injEq] at hctor
    obtain ⟨hk, rfl⟩ := hctor
    have hidx := L.uniq idx' e atIdx (keyEq.trans hk)
    subst hidx
    obtain ⟨xs, hxl, rfl, rfl⟩ := fields_w32_inv hreps fields
    exact ⟨c, xs, hk, by rw [hxl, hfl], rfl, by rw [hk]⟩
  | dataPtrVal hptr =>
    rw [L.noPtr] at hptr
    cases hptr

/-- Construction of `TVR` at a `UInt32` structure layout. -/
theorem tvr_u32Struct_mk {P : Program} {cert : ShapeCert} (h : Heap F) {d idx n : Nat}
    {k : CtorKey} (L : U32StructLayout P cert d k idx n) {c : CtorInfo} (hk : c.key = k)
    {xs : List UInt32} (hxl : xs.length = n) :
    TVR P cert (scanFeatures P) h (.data d) (.ctor c (xs.map FirSym.wv))
      (.construct (dataQName d) (ctorNameOf idx k) (xs.map Blake3Spec.wv)) := by
  obtain ⟨D, hD, fl, hctors, hfl, hreps⟩ := L.data
  obtain ⟨e, he, hek, hea⟩ := L.row
  rw [← hk]
  exact .dataVal L.noPtr hD (by rw [hctors, hk]; exact List.mem_singleton_self _) he (hek.trans hk.symm)
    (by simp [hxl, hea]) (by rw [hfl, hea]) (fields_w32_mk (by rw [hfl, hxl]) hreps)

/-! ## `UInt32` bridges -/

theorem u64OfLoHi_lo (lo hi : UInt32) : (u64OfLoHi lo hi).toUInt32 = lo := by
  apply UInt32.toNat_inj.mp
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  simp only [u64OfLoHi, UInt64.toNat_toUInt32, UInt64.toNat_ofNat']
  omega

theorem u64OfLoHi_hi (lo hi : UInt32) : ((u64OfLoHi lo hi) >>> 32).toUInt32 = hi := by
  apply UInt32.toNat_inj.mp
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  have h1 : (lo.toNat + hi.toNat * 2 ^ 32) % 2 ^ 64 = lo.toNat + hi.toNat * 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  simp only [u64OfLoHi, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', h1,
    h32, Nat.shiftRight_eq_div_pow]
  omega

/-- `StarkWire.blake3Compress` is `Blake3.Pure.compress` at the 64-bit counter `(lo, hi)`. -/
theorem blake3Compress_pure (cv : Digest32) (m : Block16) (lo hi len fl : UInt32) :
    CompressWrapSpec.digest32ToCV (StarkWire.blake3Compress cv m lo hi len fl) =
      Blake3.Pure.compress (CompressWrapSpec.digest32ToCV cv)
        (CompressWrapSpec.block16ToPure m) (u64OfLoHi lo hi) len fl := by
  have := CompressWrapSpec.blake3Compress_eq_pure cv m (u64OfLoHi lo hi) len fl
  rwa [u64OfLoHi_lo, u64OfLoHi_hi] at this

/-! ## The chip specification -/

/-- Names and layouts of a function bound to `blake3.compress` by `blake3CompressStructBody`. -/
structure Blake3CompressChipShape (P : Program) (cert : ShapeCert) (g : FunId)
    (sCv sM sOut : U32StructSpec) (kD kB : CtorKey) where
  dCv : Nat
  dM : Nat
  dOut : Nat
  iD : Nat
  iB : Nat
  lCv : U32StructLayout P cert dCv kD iD 8
  lM : U32StructLayout P cert dM kB iB 16
  lOut : U32StructLayout P cert dOut kD iD 8
  nCv : qualifyName sCv.enumName = dataQName dCv ∧ sCv.mkCtor = ctorNameOf iD kD
  nM : qualifyName sM.enumName = dataQName dM ∧ sM.mkCtor = ctorNameOf iB kB
  nOut : qualifyName sOut.enumName = dataQName dOut ∧ sOut.mkCtor = ctorNameOf iD kD
  params : ∀ fd, P.fun? g = some fd →
    funParamReps P cert g fd = [.data dCv, .data dM, .w32, .w32, .w32, .w32]
  ret : funRetRep P cert g = .data dOut

/-- The relational FIR meaning of a bound `blake3.compress` with output constructor `cOut`. -/
def blake3CompressSpec (kD kB : CtorKey) (cOut : CtorInfo) (vs : List IxCC.Fir.Val)
    (v : IxCC.Fir.Val) : Prop :=
  ∃ (c1 c2 : CtorInfo) (cv : Digest32) (m : Block16) (lo hi len fl : UInt32),
    c1.key = kD ∧ c2.key = kB ∧
    vs = [digestVal c1 cv, blockVal c2 m, FirSym.wv lo, FirSym.wv hi, FirSym.wv len, FirSym.wv fl] ∧
    v = digestVal cOut (StarkWire.blake3Compress cv m lo hi len fl)

private theorem digest_of_list {xs : List UInt32} (hl : xs.length = 8) :
    ∃ d : Digest32, xs = dList d := by
  match xs, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, rfl⟩

private theorem block_of_list {xs : List UInt32} (hl : xs.length = 16) :
    ∃ m : Block16, xs = bList m := by
  match xs, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    exact ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, rfl⟩

private theorem digest32StructVal_iff (s : U32StructSpec) (d : Digest32) :
    Digest32StructVal F s (CompressWrapSpec.digest32ToCV d)
      (.construct (qualifyName s.enumName) s.mkCtor ((dList d).map Blake3Spec.wv)) := rfl

private theorem block16StructVal_iff (s : U32StructSpec) (m : Block16) :
    Block16StructVal F s (CompressWrapSpec.block16ToPure m)
      (.construct (qualifyName s.enumName) s.mkCtor ((bList m).map Blake3Spec.wv)) := rfl

/-- **Chip side**: a function bound by `blake3CompressStructBody` computes
`StarkWire.blake3Compress` on `TVR`-related arguments, returning a `TVR`-related digest. -/
theorem blake3Compress_chipSpec [DecidableEq F] {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {sCv sM sOut : U32StructSpec} {kD kB : CtorKey}
    {cOut : CtorInfo} (hk : cOut.key = kD)
    (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    (S : Blake3CompressChipShape P cert g sCv sM sOut kD kB)
    {cvN mN loN hiN lenN flN : String} (hnd : [cvN, mN, loN, hiN, lenN, flN].Nodup)
    (hwf : WorldHasFn world chip [cvN, mN, loN, hiN, lenN, flN]
      (qualifyExprF F (blake3CompressStructBody sCv sM sOut cvN mN loN hiN lenN flN))) :
    ChipSpec P cert world g chip (blake3CompressSpec kD kB cOut) where
  chip_spec := by
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [S.params fd hfun] at htvrs
    cases htvrs with | cons t0 r1 =>
    cases r1 with | cons t1 r2 =>
    cases r2 with | cons t2 r3 =>
    cases r3 with | cons t3 r4 =>
    cases r4 with | cons t4 r5 =>
    cases r5 with | cons t5 r6 =>
    cases r6
    obtain ⟨c1, xs1, hk1, hl1, rfl, rfl⟩ := tvr_u32Struct_inv S.lCv t0
    obtain ⟨c2, xs2, hk2, hl2, rfl, rfl⟩ := tvr_u32Struct_inv S.lM t1
    obtain ⟨lo, rfl, rfl⟩ := tvr_w32_inv t2
    obtain ⟨hi, rfl, rfl⟩ := tvr_w32_inv t3
    obtain ⟨len, rfl, rfl⟩ := tvr_w32_inv t4
    obtain ⟨fl, rfl, rfl⟩ := tvr_w32_inv t5
    obtain ⟨cv, rfl⟩ := digest_of_list hl1
    obtain ⟨m, rfl⟩ := block_of_list hl2
    have hplain : isPlainExpr (qualifyExprF F
        (blake3CompressStructBody sCv sM sOut cvN mN loN hiN lenN flN)) = true := by
      rw [isPlainExpr_qualifyExprF]
      rfl
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    have hCv : Digest32StructVal F sCv (CompressWrapSpec.digest32ToCV cv)
        (.construct (dataQName S.dCv) (ctorNameOf S.iD kD) ((dList cv).map Blake3Spec.wv)) := by
      rw [← S.nCv.1, ← S.nCv.2]; exact digest32StructVal_iff sCv cv
    have hM : Block16StructVal F sM (CompressWrapSpec.block16ToPure m)
        (.construct (dataQName S.dM) (ctorNameOf S.iB kB) ((bList m).map Blake3Spec.wv)) := by
      rw [← S.nM.1, ← S.nM.2]; exact block16StructVal_iff sM m
    obtain ⟨hOut, rfl⟩ := evalExpr_blake3CompressStructBody_sound hc lib hnd hCv hM evBody
    rw [← blake3Compress_pure] at hOut
    refine ⟨digestVal cOut (StarkWire.blake3Compress cv m lo hi len fl),
      ⟨c1, c2, cv, m, lo, hi, len, fl, hk1, hk2, rfl, rfl⟩, ?_⟩
    rw [S.ret]
    have hr : r = .construct (dataQName S.dOut) (ctorNameOf S.iD kD)
        ((dList (StarkWire.blake3Compress cv m lo hi len fl)).map Blake3Spec.wv) := by
      rw [hOut, S.nOut.1, S.nOut.2]; rfl
    rw [hr]
    exact tvr_u32Struct_mk _ S.lOut hk rfl

end IxCC.AiurBackend.CertifiedBlake3Chip

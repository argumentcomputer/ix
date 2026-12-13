import IxCCAiur.CertifiedBlake3FieldBinding
import IxCCAiur.CertifiedBlake3MmcsWorld
import IxCCAiur.Compression.CompressWrapSpec

/-! # Chip side of the `blake3.mmcs_compress` binding under field lowering

A function bound to `blake3.mmcs_compress` (`StarkWire.v6MerkleCompress`) gets the Aiur body
`blake3MmcsCompressBody`, which destructures two `DigestBytes` structures (four `U64Bytes` of
eight bytes each), validates the 64 bytes, runs one keyed BLAKE3 compression, and rebuilds a
`DigestBytes`. Under `--field-lower` every byte of a `U64Bytes` is an unboxed raw-`Field`
natural (`.nat b`). This module states the meaning of that body on the values the compiled
program passes:

* `DigestBytesLayout` / `checkDigestBytesLayout`: `DigestBytes` is a single-constructor data type
  of four inline `U64Bytes` fields, and `U64Bytes` a single-constructor data type of eight
  unboxed naturals with bound at least `256`;
* `tvr_digestBytes_inv` / `tvr_digestBytes_mk`: under that layout `TVR` at `.data dD` relates a
  nested FIR constructor value `dbValC c c0 c1 c2 c3 a` to the nominal construct `dbW .. a`;
* `blake3Mmcs_chipSpec`: the bound function satisfies `BoundLink.ChipSpec` against
  `blake3MmcsSpec`, whose inputs have all bytes `< 256` and whose output is
  `StarkWire.v6MerkleCompress a b`. Inputs with a byte `≥ 256` make the chip fail
  (`blake3Mmcs_chip_fails_of_invalid`), and the specification is functional
  (`blake3MmcsSpec_functional`, `blake3MmcsSpec_iff`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.CertifiedBlake3MmcsChip

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (qualified qualifyName qualifyExprF ctorNameOf isPlainExpr
  isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn evalFn_plain_inv FieldCompatible)
open IxCC.AiurBackend.TypedRep (Rep repOf dataIsPtr dataFieldNeedsPtr dataQName scanFeatures)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.TypedBackward (TVR TVRs TVRDataFields dummyEnc)
open IxCC.AiurBackend.BoundLink (ChipSpec funParamReps funRetRep)
open IxCC.AiurBackend.CompressionIntrinsics (DigestBytesStructSpec blake3MmcsCompressBody)
open IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof (DigestBytesStructVal)
open IxCC.AiurBackend.CertifiedBlake3FieldChip (NatStructLayout natRepAtLeast natRepAtLeast_iff
  natLitV tvr_natStruct_inv)
open IxCC.AiurBackend.CertifiedBlake3FieldBinding (checkNatStructLayout natStructLayout_of_check)
open IxCC.AiurBackend.CertifiedBlake3Binding (allIdx allIdx_spec)
open StarkWire (U64Bytes DigestBytes v6MerkleCompress)
open CompressWrapSpec (ValidU64Bytes ValidDigestBytes digestBytesToUInt8List)

section PlainBody
open IxCC.AiurBackend.CompressionIntrinsics
open private isPlainExpr_blake3MmcsCompressBody from IxCCAiur.CompressionIntrinsics

theorem isPlainExpr_mmcsBody (sA sB sOut : DigestBytesStructSpec) (a b : String) :
    isPlainExpr (blake3MmcsCompressBody sA sB sOut a b) = true :=
  isPlainExpr_blake3MmcsCompressBody sA sB sOut a b

end PlainBody

/-! ## Byte lists of `U64Bytes` and `DigestBytes` -/

/-- The eight bytes of a `U64Bytes`, in field order. -/
def u64Nats (x : U64Bytes) : List Nat := [x.b0, x.b1, x.b2, x.b3, x.b4, x.b5, x.b6, x.b7]

/-- The 32 bytes of a `DigestBytes`, in field order. -/
def dbBytes (d : DigestBytes) : List Nat :=
  u64Nats d.d0 ++ u64Nats d.d1 ++ u64Nats d.d2 ++ u64Nats d.d3

/-- The `U64Bytes` of the eight list entries from offset `o` (missing entries read as `0`). -/
def u64OfList (l : List Nat) (o : Nat) : U64Bytes :=
  ⟨l.getD o 0, l.getD (o + 1) 0, l.getD (o + 2) 0, l.getD (o + 3) 0,
   l.getD (o + 4) 0, l.getD (o + 5) 0, l.getD (o + 6) 0, l.getD (o + 7) 0⟩

/-- The `DigestBytes` of the first 32 list entries. -/
def dbOfList (l : List Nat) : DigestBytes :=
  ⟨u64OfList l 0, u64OfList l 8, u64OfList l 16, u64OfList l 24⟩

/-- The `DigestBytes` of a pure BLAKE3 digest. -/
def dbOfPure (d : Blake3.Pure.Digest) : DigestBytes := dbOfList (d.toList.map UInt8.toNat)

theorem u64OfList_u64Nats (x : U64Bytes) : u64OfList (u64Nats x) 0 = x := rfl

theorem u64Nats_u64OfList {l : List Nat} (hl : l.length = 8) : u64Nats (u64OfList l 0) = l := by
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem dbOfList_dbBytes (d : DigestBytes) : dbOfList (dbBytes d) = d := rfl

theorem dbBytes_length (d : DigestBytes) : (dbBytes d).length = 32 := rfl

theorem dbBytes_dbOfList {l : List Nat} (hl : l.length = 32) : dbBytes (dbOfList l) = l := by
  match l, hl with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem u64Nats_inj {x y : U64Bytes} (h : u64Nats x = u64Nats y) : x = y := by
  rw [← u64OfList_u64Nats x, h, u64OfList_u64Nats]

theorem dbBytes_inj {a b : DigestBytes} (h : dbBytes a = dbBytes b) : a = b := by
  rw [← dbOfList_dbBytes a, h, dbOfList_dbBytes]

theorem dbBytes_dbOfPure (d : Blake3.Pure.Digest) :
    dbBytes (dbOfPure d) = d.toList.map UInt8.toNat :=
  dbBytes_dbOfList (by simp)

theorem validU64Bytes_iff (x : U64Bytes) : ValidU64Bytes x ↔ ∀ n ∈ u64Nats x, n < 256 := by
  simp [ValidU64Bytes, u64Nats]

theorem validDigestBytes_iff (d : DigestBytes) :
    ValidDigestBytes d ↔ ∀ n ∈ dbBytes d, n < 256 := by
  simp only [ValidDigestBytes, validU64Bytes_iff, dbBytes, List.mem_append, or_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ n (hn | hn | hn | hn)
    exacts [h0 n hn, h1 n hn, h2 n hn, h3 n hn]
  · intro h
    exact ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr (.inl hn)),
      fun n hn => h n (.inr (.inr (.inl hn))), fun n hn => h n (.inr (.inr (.inr hn)))⟩

theorem valid_dbOfPure (d : Blake3.Pure.Digest) : ValidDigestBytes (dbOfPure d) := by
  rw [validDigestBytes_iff, dbBytes_dbOfPure]
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact x.toNat_lt

theorem digestBytesToUInt8List_eq (d : DigestBytes) :
    digestBytesToUInt8List d = (dbBytes d).map UInt8.ofNat := rfl

theorem digestBytesToUInt8List_dbOfPure (d : Blake3.Pure.Digest) :
    digestBytesToUInt8List (dbOfPure d) = d.toList := by
  rw [digestBytesToUInt8List_eq, dbBytes_dbOfPure, List.map_map]
  conv_rhs => rw [← List.map_id d.toList]
  apply List.map_congr_left
  intro x _
  simp

/-- `digestBytesToUInt8List` is injective on byte-valid digests. -/
theorem eq_of_digestBytesToUInt8List {a b : DigestBytes} (ha : ValidDigestBytes a)
    (hb : ValidDigestBytes b) (h : digestBytesToUInt8List a = digestBytesToUInt8List b) :
    a = b := by
  rw [digestBytesToUInt8List_eq, digestBytesToUInt8List_eq] at h
  have h2 := congrArg (List.map UInt8.toNat) h
  simp only [List.map_map] at h2
  have key : ∀ (l : List Nat), (∀ n ∈ l, n < 256) → l.map (UInt8.toNat ∘ UInt8.ofNat) = l := by
    intro l hl
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro n hn
    simp only [Function.comp_apply, UInt8.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (hl n hn)
  rw [key _ ((validDigestBytes_iff a).mp ha), key _ ((validDigestBytes_iff b).mp hb)] at h2
  exact dbBytes_inj h2

/-! ## FIR and Aiur values of `DigestBytes` -/

/-- The FIR value of a `U64Bytes` with constructor `c`. -/
def u64Val (c : CtorInfo) (x : U64Bytes) : IxCC.Fir.Val := .ctor c ((u64Nats x).map natLitV)

/-- The FIR value of a `DigestBytes` with outer constructor `c` and word constructors
`c0 c1 c2 c3`. -/
def dbValC (c c0 c1 c2 c3 : CtorInfo) (d : DigestBytes) : IxCC.Fir.Val :=
  .ctor c [u64Val c0 d.d0, u64Val c1 d.d1, u64Val c2 d.d2, u64Val c3 d.d3]

/-- The FIR value of a `DigestBytes` with outer constructor `c` and word constructor `cU`. -/
def dbVal (c cU : CtorInfo) (d : DigestBytes) : IxCC.Fir.Val := dbValC c cU cU cU cU d

variable {F : Type} [Field F]

/-- The nominal Aiur value of a `U64Bytes` with unboxed `Field` bytes. -/
def u64W (enU ctU : String) (x : U64Bytes) : SourceValue F :=
  .construct enU ctU ((u64Nats x).map fun (n : Nat) => .field (n : F))

/-- The nominal Aiur value of a `DigestBytes` of four inline `U64Bytes`. -/
def dbW (enD ctD enU ctU : String) (d : DigestBytes) : SourceValue F :=
  .construct enD ctD [u64W enU ctU d.d0, u64W enU ctU d.d1, u64W enU ctU d.d2, u64W enU ctU d.d3]

theorem natLitV_injective : Function.Injective natLitV := by
  intro x y h
  injection h with h
  injection h

theorem u64Val_inj {c c' : CtorInfo} {x y : U64Bytes} (h : u64Val c x = u64Val c' y) : x = y := by
  simp only [u64Val, IxCC.Fir.Val.ctor.injEq] at h
  exact u64Nats_inj ((List.map_injective_iff.mpr natLitV_injective) h.2)

theorem dbValC_inj {c c0 c1 c2 c3 c' c0' c1' c2' c3' : CtorInfo} {a b : DigestBytes}
    (h : dbValC c c0 c1 c2 c3 a = dbValC c' c0' c1' c2' c3' b) : a = b := by
  simp only [dbValC, IxCC.Fir.Val.ctor.injEq, List.cons.injEq, and_true] at h
  obtain ⟨_, h0, h1, h2, h3⟩ := h
  have e0 := u64Val_inj h0
  have e1 := u64Val_inj h1
  have e2 := u64Val_inj h2
  have e3 := u64Val_inj h3
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only at e0 e1 e2 e3
  subst e0 e1 e2 e3
  rfl

theorem dbW_fields {enD ctD enU ctU : String} {a b : DigestBytes}
    (h : dbW (F := F) enD ctD enU ctU a = dbW enD ctD enU ctU b) :
    (dbBytes a).map (fun (n : Nat) => (Value.field (n : F) : SourceValue F)) =
      (dbBytes b).map (fun (n : Nat) => (Value.field (n : F) : SourceValue F)) := by
  simp only [dbW, u64W, Value.construct.injEq, List.cons.injEq, true_and, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [dbBytes, List.map_append, h0, h1, h2, h3]

/-- Naturals below `2^56` with equal `Field` images are equal. -/
theorem nats_eq_of_fields (fc : FieldCompatible F) {l l' : List Nat} (hl : l.length = l'.length)
    (h1 : ∀ x ∈ l, x < Lower.natLimit) (h2 : ∀ x ∈ l', x < Lower.natLimit)
    (h : l.map (fun (n : Nat) => (Value.field (n : F) : SourceValue F)) =
      l'.map (fun (n : Nat) => (Value.field (n : F) : SourceValue F))) : l = l' := by
  apply List.ext_getElem hl
  intro i hi hi'
  have e := congrArg (fun L => L[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
    Option.map_some, Option.some.injEq, Value.field.injEq] at e
  have b1 := h1 _ (List.getElem_mem hi)
  have b2 := h2 _ (List.getElem_mem hi')
  simp only [Lower.natLimit] at b1 b2
  exact fc (show l[i] ∈ Set.Iio (2 ^ 57) from Set.mem_Iio.mpr (by omega))
    (show l'[i] ∈ Set.Iio (2 ^ 57) from Set.mem_Iio.mpr (by omega)) e

/-! ## The `DigestBytes` layout -/

/-- `DigestBytes` is the single-constructor data type `dD` whose constructor key `kD` has the
unique row `iD` in `P.ctors`, with four inline fields of representation `.data dU`; `U64Bytes` is
the data type `dU` of eight unboxed naturals with bound at least `256`. -/
structure DigestBytesLayout (P : Program) (cert : ShapeCert) (dD dU : Nat) (kD kU : CtorKey)
    (iD iU : Nat) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? dD = some D ∧
    ∃ fl : List Shape, D.ctors = [(kD, fl)] ∧ fl.length = 4 ∧
      ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .data dU
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[iD]? = some e ∧ e.key = kD ∧ e.arity = 4
  uniq : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = kD → i = iD
  noPtr : dataIsPtr P cert (scanFeatures P) dD = false
  fieldInline : dataFieldNeedsPtr P cert (scanFeatures P) dD (.data dU) = false
  word : NatStructLayout P cert dU kU iU 8 256

/-- Decidable form of `DigestBytesLayout`. -/
def checkDigestBytesLayout (P : Program) (cert : ShapeCert) (dD dU : Nat) (kD kU : CtorKey)
    (iD iU : Nat) : Bool :=
  (match cert.data? dD with
   | some D =>
     match D.ctors with
     | [(k', fl)] =>
       decide (k' = kD) && decide (fl.length = 4) &&
         fl.all fun sh => decide (repOf P cert (scanFeatures P) sh = .data dU)
     | _ => false
   | none => false) &&
  (match P.ctors[iD]? with
   | some e => decide (e.key = kD) && decide (e.arity = 4)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = kD) || decide (i = iD)) &&
  !dataIsPtr P cert (scanFeatures P) dD &&
  !dataFieldNeedsPtr P cert (scanFeatures P) dD (.data dU) &&
  checkNatStructLayout P cert dU kU iU 8 256

theorem digestBytesLayout_of_check {P : Program} {cert : ShapeCert} {dD dU : Nat}
    {kD kU : CtorKey} {iD iU : Nat} (h : checkDigestBytesLayout P cert dD dU kD kU iD iU = true) :
    DigestBytesLayout P cert dD dU kD kU iD iU := by
  unfold checkDigestBytesLayout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hD, hrow⟩, huniq⟩, hptr⟩, hin⟩, hword⟩ := h
  refine ⟨?_, ?_, ?_, hptr, hin, natStructLayout_of_check hword⟩
  · split at hD
    · next D hd =>
      split at hD
      · next k' fl hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
        obtain ⟨⟨rfl, hl⟩, hall⟩ := hD
        exact ⟨D, hd, fl, hc, hl, hall⟩
      · cases hD
    · cases hD
  · split at hrow
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
      exact ⟨e, he, hrow.1, hrow.2⟩
    · cases hrow
  · intro i e hi hk
    have := allIdx_spec huniq hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- The Aiur names of a `DigestBytesStructSpec` are those of the layout, with unboxed bytes. -/
def DigestBytesNames (s : DigestBytesStructSpec) (dD dU iD iU : Nat) (kD kU : CtorKey) : Prop :=
  qualifyName s.enumName = dataQName dD ∧ s.mkCtor = ctorNameOf iD kD ∧
    qualifyName s.u64Desc.enumName = dataQName dU ∧ s.u64Desc.mkCtor = ctorNameOf iU kU ∧
    s.u64IsObjs = List.replicate 8 false

/-- Decidable form of `DigestBytesNames`. -/
def checkDigestBytesNames (s : DigestBytesStructSpec) (dD dU iD iU : Nat) (kD kU : CtorKey) :
    Bool :=
  decide (qualifyName s.enumName = dataQName dD) && decide (s.mkCtor = ctorNameOf iD kD) &&
    decide (qualifyName s.u64Desc.enumName = dataQName dU) &&
    decide (s.u64Desc.mkCtor = ctorNameOf iU kU) &&
    decide (s.u64IsObjs = List.replicate 8 false)

theorem digestBytesNames_of_check {s : DigestBytesStructSpec} {dD dU iD iU : Nat}
    {kD kU : CtorKey} (h : checkDigestBytesNames s dD dU iD iU kD kU = true) :
    DigestBytesNames s dD dU iD iU kD kU := by
  simp only [checkDigestBytesNames, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## `TVR` at the `DigestBytes` layout -/

section Tvr

variable {P : Program} {cert : ShapeCert}

private theorem tvr_u64_inv {h : Heap F} {dU iU lb : Nat} {kU : CtorKey}
    (L : NatStructLayout P cert dU kU iU 8 lb) {v : IxCC.Fir.Val} {w : SourceValue F}
    (ht : TVR P cert (scanFeatures P) h (.data dU) v w) :
    ∃ (c : CtorInfo) (x : U64Bytes), c.key = kU ∧ (∀ n ∈ u64Nats x, n < Lower.natLimit) ∧
      v = u64Val c x ∧ w = u64W (dataQName dU) (ctorNameOf iU kU) x := by
  obtain ⟨c, ns, hk, hl, hlt, rfl, rfl⟩ := tvr_natStruct_inv L ht
  refine ⟨c, u64OfList ns 0, hk, ?_, ?_, ?_⟩
  · rw [u64Nats_u64OfList hl]; exact hlt
  · simp only [u64Val, u64Nats_u64OfList hl]
  · simp only [u64W, u64Nats_u64OfList hl]

private theorem fields_cons_inv {h : Heap F} {dD dU : Nat} {sh : Shape} {fl : List Shape}
    {fs : List IxCC.Fir.Val} {ws : List (SourceValue F)}
    (hin : dataFieldNeedsPtr P cert (scanFeatures P) dD (.data dU) = false)
    (hr : repOf P cert (scanFeatures P) sh = .data dU)
    (hf : TVRDataFields P cert (scanFeatures P) h dD (sh :: fl) fs ws) :
    ∃ v vs w ws', fs = v :: vs ∧ ws = w :: ws' ∧
      TVR P cert (scanFeatures P) h (.data dU) v w ∧
      TVRDataFields P cert (scanFeatures P) h dD fl vs ws' := by
  cases hf with
  | consInline _ hd tl => exact ⟨_, _, _, _, rfl, rfl, by rw [← hr]; exact hd, tl⟩
  | consPtr hptr _ _ _ =>
    rw [hr, hin] at hptr
    cases hptr

private theorem fields_cons_mk {h : Heap F} {dD dU : Nat} {sh : Shape} {fl : List Shape}
    {v : IxCC.Fir.Val} {vs : List IxCC.Fir.Val} {w : SourceValue F} {ws : List (SourceValue F)}
    (hin : dataFieldNeedsPtr P cert (scanFeatures P) dD (.data dU) = false)
    (hr : repOf P cert (scanFeatures P) sh = .data dU)
    (hd : TVR P cert (scanFeatures P) h (.data dU) v w)
    (tl : TVRDataFields P cert (scanFeatures P) h dD fl vs ws) :
    TVRDataFields P cert (scanFeatures P) h dD (sh :: fl) (v :: vs) (w :: ws) :=
  .consInline (by rw [hr]; exact hin) (by rw [hr]; exact hd) tl

/-- Inversion of `TVR` at the `DigestBytes` layout: the FIR value is a nested constructor value
of naturals below `2^56`, and the Aiur value is its nominal construct. -/
theorem tvr_digestBytes_inv {h : Heap F} {dD dU iD iU : Nat} {kD kU : CtorKey}
    (L : DigestBytesLayout P cert dD dU kD kU iD iU) {v : IxCC.Fir.Val} {w : SourceValue F}
    (ht : TVR P cert (scanFeatures P) h (.data dD) v w) :
    ∃ (c c0 c1 c2 c3 : CtorInfo) (a : DigestBytes),
      c.key = kD ∧ c0.key = kU ∧ c1.key = kU ∧ c2.key = kU ∧ c3.key = kU ∧
      (∀ n ∈ dbBytes a, n < Lower.natLimit) ∧
      v = dbValC c c0 c1 c2 c3 a ∧
      w = dbW (dataQName dD) (ctorNameOf iD kD) (dataQName dU) (ctorNameOf iU kU) a := by
  obtain ⟨D, hD, fl, hctors, hfl, hreps⟩ := L.data
  obtain ⟨s0, s1, s2, s3, rfl⟩ : ∃ s0 s1 s2 s3, fl = [s0, s1, s2, s3] := by
    match fl, hfl with
    | [s0, s1, s2, s3], _ => exact ⟨s0, s1, s2, s3, rfl⟩
  cases ht with
  | @dataVal _ D' c fl' idx' e fs ws hnoPtr hdata hctor atIdx keyEq arityEq flLen fields =>
    rw [hD] at hdata
    cases hdata
    rw [hctors] at hctor
    simp only [List.mem_singleton, Prod.mk.injEq] at hctor
    obtain ⟨hk, rfl⟩ := hctor
    have hidx := L.uniq idx' e atIdx (keyEq.trans hk)
    subst hidx
    obtain ⟨v0, vs0, w0, ws0, rfl, rfl, t0, f1⟩ :=
      fields_cons_inv L.fieldInline (hreps s0 (by simp)) fields
    obtain ⟨v1, vs1, w1, ws1, rfl, rfl, t1, f2⟩ :=
      fields_cons_inv L.fieldInline (hreps s1 (by simp)) f1
    obtain ⟨v2, vs2, w2, ws2, rfl, rfl, t2, f3⟩ :=
      fields_cons_inv L.fieldInline (hreps s2 (by simp)) f2
    obtain ⟨v3, vs3, w3, ws3, rfl, rfl, t3, f4⟩ :=
      fields_cons_inv L.fieldInline (hreps s3 (by simp)) f3
    cases f4
    obtain ⟨c0, x0, hk0, hl0, rfl, rfl⟩ := tvr_u64_inv L.word t0
    obtain ⟨c1, x1, hk1, hl1, rfl, rfl⟩ := tvr_u64_inv L.word t1
    obtain ⟨c2, x2, hk2, hl2, rfl, rfl⟩ := tvr_u64_inv L.word t2
    obtain ⟨c3, x3, hk3, hl3, rfl, rfl⟩ := tvr_u64_inv L.word t3
    refine ⟨c, c0, c1, c2, c3, ⟨x0, x1, x2, x3⟩, hk, hk0, hk1, hk2, hk3, ?_, rfl, ?_⟩
    · intro n hn
      simp only [dbBytes, List.mem_append, or_assoc] at hn
      rcases hn with hn | hn | hn | hn
      exacts [hl0 n hn, hl1 n hn, hl2 n hn, hl3 n hn]
    · rw [hk]; rfl
  | dataPtrVal hptr =>
    rw [L.noPtr] at hptr
    cases hptr

private theorem fields_byte_mk {h : Heap F} {d : Nat} :
    ∀ {fl : List Shape} {ns : List Nat}, fl.length = ns.length → (∀ n ∈ ns, n < 256) →
      (∀ sh ∈ fl, natRepAtLeast 256 (repOf P cert (scanFeatures P) sh) = true) →
      TVRDataFields P cert (scanFeatures P) h d fl (ns.map natLitV)
        (ns.map fun (n : Nat) => .field (n : F))
  | [], [], _, _, _ => .nil
  | sh :: fl, n :: ns, hl, hns, hreps => by
    obtain ⟨b, hb, hle⟩ := natRepAtLeast_iff (hreps sh List.mem_cons_self)
    have hn := hns n List.mem_cons_self
    refine .consInline (by rw [hb]; simp [dataFieldNeedsPtr]) (by
        rw [hb]
        refine .nat (lt_min (by omega) ?_)
        simp only [Lower.natLimit]; omega)
      (fields_byte_mk (Nat.succ.inj hl) (fun m hm => hns m (List.mem_cons_of_mem _ hm))
        (fun s hs => hreps s (List.mem_cons_of_mem _ hs)))
  | [], _ :: _, hl, _, _ => by cases hl
  | _ :: _, [], hl, _, _ => by cases hl

private theorem tvr_u64_mk (h : Heap F) {dU iU : Nat} {kU : CtorKey}
    (L : NatStructLayout P cert dU kU iU 8 256) {c : CtorInfo} (hk : c.key = kU) {x : U64Bytes}
    (hx : ValidU64Bytes x) :
    TVR P cert (scanFeatures P) h (.data dU) (u64Val c x)
      (u64W (dataQName dU) (ctorNameOf iU kU) x) := by
  obtain ⟨D, hD, fl, hctors, hfl, hreps⟩ := L.data
  obtain ⟨e, he, hek, hea⟩ := L.row
  unfold u64Val u64W
  rw [← hk]
  exact .dataVal L.noPtr hD (by rw [hctors, hk]; exact List.mem_singleton_self _) he
    (hek.trans hk.symm) (by simp [u64Nats, hea]) (by rw [hfl, hea])
    (fields_byte_mk (by rw [hfl]; rfl) ((validU64Bytes_iff x).mp hx) hreps)

/-- Construction of `TVR` at the `DigestBytes` layout from a byte-valid digest. -/
theorem tvr_digestBytes_mk (h : Heap F) {dD dU iD iU : Nat} {kD kU : CtorKey}
    (L : DigestBytesLayout P cert dD dU kD kU iD iU) {c cU : CtorInfo} (hk : c.key = kD)
    (hkU : cU.key = kU) {a : DigestBytes} (ha : ValidDigestBytes a) :
    TVR P cert (scanFeatures P) h (.data dD) (dbVal c cU a)
      (dbW (dataQName dD) (ctorNameOf iD kD) (dataQName dU) (ctorNameOf iU kU) a) := by
  obtain ⟨D, hD, fl, hctors, hfl, hreps⟩ := L.data
  obtain ⟨e, he, hek, hea⟩ := L.row
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
  obtain ⟨s0, s1, s2, s3, rfl⟩ : ∃ s0 s1 s2 s3, fl = [s0, s1, s2, s3] := by
    match fl, hfl with
    | [s0, s1, s2, s3], _ => exact ⟨s0, s1, s2, s3, rfl⟩
  unfold dbVal dbValC dbW
  rw [← hk]
  exact .dataVal L.noPtr hD (by rw [hctors, hk]; exact List.mem_singleton_self _) he
    (hek.trans hk.symm) (by simp [dbVal, dbValC, hea]) (by simp [hea])
    (fields_cons_mk L.fieldInline (hreps s0 (by simp)) (tvr_u64_mk h L.word hkU ha0) <|
      fields_cons_mk L.fieldInline (hreps s1 (by simp)) (tvr_u64_mk h L.word hkU ha1) <|
      fields_cons_mk L.fieldInline (hreps s2 (by simp)) (tvr_u64_mk h L.word hkU ha2) <|
      fields_cons_mk L.fieldInline (hreps s3 (by simp)) (tvr_u64_mk h L.word hkU ha3) .nil)

end Tvr

/-! ## The Aiur encoding `DigestBytesStructVal` -/

omit [Field F] in
private theorem getD_toList_map (d : Blake3.Pure.Digest) (i : Nat) (hi : i < 32) :
    (d.toList.map UInt8.toNat).getD i 0 = d[i].toNat := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Under matching names, the `DigestBytesStructVal` of a pure digest `d` is the nominal construct
of `dbOfPure d`. -/
theorem digestBytesStructVal_eq {s : DigestBytesStructSpec} {dD dU iD iU : Nat} {kD kU : CtorKey}
    (hn : DigestBytesNames s dD dU iD iU kD kU) {d : Blake3.Pure.Digest} {v : SourceValue F}
    (hv : DigestBytesStructVal F s d v) :
    v = dbW (dataQName dD) (ctorNameOf iD kD) (dataQName dU) (ctorNameOf iU kU) (dbOfPure d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn
  unfold DigestBytesStructVal at hv
  rw [hv, h1, h2, h3, h4, h5]
  simp [List.range_succ, dbW, u64W, u64Nats, dbOfPure, dbOfList, u64OfList, getD_toList_map]

/-! ## The chip specification -/

/-- The relational FIR meaning of a bound `blake3.mmcs_compress` with output constructors
`cOut` / `cUOut`: both inputs are byte-valid `DigestBytes` values and the output is
`StarkWire.v6MerkleCompress` of them. -/
def blake3MmcsSpec (kD kU : CtorKey) (cOut cUOut : CtorInfo) (vs : List IxCC.Fir.Val)
    (v : IxCC.Fir.Val) : Prop :=
  ∃ (cA cA0 cA1 cA2 cA3 cB cB0 cB1 cB2 cB3 : CtorInfo) (a b : DigestBytes),
    cA.key = kD ∧ cB.key = kD ∧
    cA0.key = kU ∧ cA1.key = kU ∧ cA2.key = kU ∧ cA3.key = kU ∧
    cB0.key = kU ∧ cB1.key = kU ∧ cB2.key = kU ∧ cB3.key = kU ∧
    ValidDigestBytes a ∧ ValidDigestBytes b ∧
    vs = [dbValC cA cA0 cA1 cA2 cA3 a, dbValC cB cB0 cB1 cB2 cB3 b] ∧
    v = dbVal cOut cUOut (v6MerkleCompress a b)

/-- `blake3MmcsSpec` determines its output. -/
theorem blake3MmcsSpec_functional {kD kU : CtorKey} {cOut cUOut : CtorInfo}
    {vs : List IxCC.Fir.Val} {v v' : IxCC.Fir.Val}
    (h1 : blake3MmcsSpec kD kU cOut cUOut vs v) (h2 : blake3MmcsSpec kD kU cOut cUOut vs v') :
    v = v' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, a, b, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, a', b', -, -, -, -, -, -, -, -, -, -, -, -, hvs, rfl⟩ := h2
  simp only [List.cons.injEq, and_true] at hvs
  rw [dbValC_inj hvs.1, dbValC_inj hvs.2]

/-- On byte-valid inputs with the expected constructor keys, `blake3MmcsSpec` holds exactly at
`v6MerkleCompress`. -/
theorem blake3MmcsSpec_iff {kD kU : CtorKey} {cOut cUOut : CtorInfo}
    {cA cA0 cA1 cA2 cA3 cB cB0 cB1 cB2 cB3 : CtorInfo} {a b : DigestBytes}
    (hkA : cA.key = kD) (hkB : cB.key = kD)
    (hkA0 : cA0.key = kU) (hkA1 : cA1.key = kU) (hkA2 : cA2.key = kU) (hkA3 : cA3.key = kU)
    (hkB0 : cB0.key = kU) (hkB1 : cB1.key = kU) (hkB2 : cB2.key = kU) (hkB3 : cB3.key = kU)
    (ha : ValidDigestBytes a) (hb : ValidDigestBytes b) (v : IxCC.Fir.Val) :
    blake3MmcsSpec kD kU cOut cUOut
        [dbValC cA cA0 cA1 cA2 cA3 a, dbValC cB cB0 cB1 cB2 cB3 b] v ↔
      v = dbVal cOut cUOut (v6MerkleCompress a b) := by
  have hspec : blake3MmcsSpec kD kU cOut cUOut
      [dbValC cA cA0 cA1 cA2 cA3 a, dbValC cB cB0 cB1 cB2 cB3 b]
      (dbVal cOut cUOut (v6MerkleCompress a b)) :=
    ⟨cA, cA0, cA1, cA2, cA3, cB, cB0, cB1, cB2, cB3, a, b, hkA, hkB, hkA0, hkA1, hkA2, hkA3,
      hkB0, hkB1, hkB2, hkB3, ha, hb, rfl, rfl⟩
  exact ⟨fun h => blake3MmcsSpec_functional h hspec, fun h => h ▸ hspec⟩

/-- Names and layouts of a function bound to `blake3.mmcs_compress` by `blake3MmcsCompressBody`
with every byte an unboxed raw-`Field` natural. -/
structure Blake3MmcsChipShape (P : Program) (cert : ShapeCert) (g : FunId)
    (sA sB sOut : DigestBytesStructSpec) (kD kU : CtorKey) where
  dD : Nat
  dU : Nat
  iD : Nat
  iU : Nat
  layout : DigestBytesLayout P cert dD dU kD kU iD iU
  nA : DigestBytesNames sA dD dU iD iU kD kU
  nB : DigestBytesNames sB dD dU iD iU kD kU
  nOut : DigestBytesNames sOut dD dU iD iU kD kU
  params : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dD, .data dD]
  ret : funRetRep P cert g = .data dD

/-- **Chip side**: a function bound by `blake3MmcsCompressBody` (all bytes unboxed raw `Field`
naturals) computes `StarkWire.v6MerkleCompress` on `TVR`-related arguments, returning a
`TVR`-related digest. The `< 256` bound of every input byte is not assumed: it follows from the
body's byte validation, so an evaluation of the chip forces both inputs to be byte-valid. -/
theorem blake3Mmcs_chipSpec [DecidableEq F] {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {sA sB sOut : DigestBytesStructSpec} {kD kU : CtorKey}
    {cOut cUOut : CtorInfo} (hk : cOut.key = kD) (hkU : cUOut.key = kU)
    (fc : FieldCompatible F) (lib : Blake3Spec.CW.Blake3CompressWorld world)
    (S : Blake3MmcsChipShape P cert g sA sB sOut kD kU)
    {aN bN : String} (hne : aN ≠ bN)
    (hwf : WorldHasFn world chip [aN, bN]
      (qualifyExprF F (blake3MmcsCompressBody sA sB sOut aN bN))) :
    ChipSpec P cert world g chip (blake3MmcsSpec kD kU cOut cUOut) where
  chip_spec := by
    have hc : U32.Compatible F := Blake3Spec.u32Compat_of_fieldCompatible fc
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [S.params fd hfun] at htvrs
    cases htvrs with | cons t0 r1 =>
    cases r1 with | cons t1 r2 =>
    cases r2
    obtain ⟨cA, cA0, cA1, cA2, cA3, a, hkA, hkA0, hkA1, hkA2, hkA3, hltA, rfl, rfl⟩ :=
      tvr_digestBytes_inv S.layout t0
    obtain ⟨cB, cB0, cB1, cB2, cB3, b, hkB, hkB0, hkB1, hkB2, hkB3, hltB, rfl, rfl⟩ :=
      tvr_digestBytes_inv S.layout t1
    have hplain : isPlainExpr (qualifyExprF F (blake3MmcsCompressBody sA sB sOut aN bN)) = true := by
      rw [isPlainExpr_qualifyExprF]
      exact isPlainExpr_mmcsBody _ _ _ _ _
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    simp only [List.zip_cons_cons, List.zip_nil_left] at evBody
    obtain ⟨dA, dB, hA, hB, hOut, rfl⟩ :=
      CompressionIntrinsicsStarkWireProof.CW.evalExpr_blake3MmcsCompressBody_sound hc lib hne
        evBody
    have hpure : ∀ (x : DigestBytes) (dx : Blake3.Pure.Digest), (∀ n ∈ dbBytes x, n < Lower.natLimit) →
        dbW (F := F) (dataQName S.dD) (ctorNameOf S.iD kD) (dataQName S.dU) (ctorNameOf S.iU kU) x =
          dbW (dataQName S.dD) (ctorNameOf S.iD kD) (dataQName S.dU) (ctorNameOf S.iU kU)
            (dbOfPure dx) → x = dbOfPure dx := by
      intro x dx hlt heq
      apply dbBytes_inj
      refine nats_eq_of_fields fc (by rw [dbBytes_length, dbBytes_length]) hlt ?_ (dbW_fields heq)
      intro n hn
      have := (validDigestBytes_iff _).mp (valid_dbOfPure dx) n hn
      simp only [Lower.natLimit]; omega
    have haE := hpure a dA hltA (digestBytesStructVal_eq S.nA hA)
    have hbE := hpure b dB hltB (digestBytesStructVal_eq S.nB hB)
    subst haE hbE
    obtain ⟨hvOut, hlOut, -⟩ :=
      CompressWrapSpec.v6MerkleCompress_eq_pure (valid_dbOfPure dA) (valid_dbOfPure dB)
    rw [digestBytesToUInt8List_dbOfPure, digestBytesToUInt8List_dbOfPure] at hlOut
    have hoE := eq_of_digestBytesToUInt8List hvOut (valid_dbOfPure _)
      (hlOut.trans (digestBytesToUInt8List_dbOfPure _).symm)
    refine ⟨dbVal cOut cUOut (v6MerkleCompress (dbOfPure dA) (dbOfPure dB)),
      ⟨cA, cA0, cA1, cA2, cA3, cB, cB0, cB1, cB2, cB3, dbOfPure dA, dbOfPure dB, hkA, hkB,
        hkA0, hkA1, hkA2, hkA3, hkB0, hkB1, hkB2, hkB3, valid_dbOfPure dA, valid_dbOfPure dB,
        rfl, rfl⟩, ?_⟩
    rw [S.ret, digestBytesStructVal_eq S.nOut hOut, hoE]
    exact tvr_digestBytes_mk _ S.layout hk hkU (valid_dbOfPure _)

/-- **Backward soundness of the byte check**: under any `ChipSpec` against `blake3MmcsSpec`, the
chip does not evaluate on `TVR`-related inputs with a byte `≥ 256`. -/
theorem blake3Mmcs_chip_fails_of_invalid [DecidableEq F] {P : Program} {cert : ShapeCert}
    {world : World F} {g : FunId} {chip : String} {kD kU : CtorKey} {cOut cUOut : CtorInfo}
    (hchip : ChipSpec P cert world g chip (blake3MmcsSpec kD kU cOut cUOut))
    {fd : Fun} (hfun : P.fun? g = some fd)
    {cA cA0 cA1 cA2 cA3 cB cB0 cB1 cB2 cB3 : CtorInfo} {a b : DigestBytes}
    {ws : List (SourceValue F)} {h : Heap F} {r : SourceValue F} {h' : Heap F}
    (htvrs : TVRs P cert (scanFeatures P) h (funParamReps P cert g fd)
      [dbValC cA cA0 cA1 cA2 cA3 a, dbValC cB cB0 cB1 cB2 cB3 b] ws)
    (hok : ValsOk cert dummyEnc (cert.fn g).params
      [dbValC cA cA0 cA1 cA2 cA3 a, dbValC cB cB0 cB1 cB2 cB3 b])
    (hinv : ¬ (ValidDigestBytes a ∧ ValidDigestBytes b)) :
    ¬ EvalFn world chip ws h r h' := by
  intro ev
  obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, a', b', -, -, -, -, -, -, -, -, -, -, ha', hb',
    hvs, -⟩, -⟩ := hchip.chip_spec fd hfun _ ws h r h' htvrs hok ev
  simp only [List.cons.injEq, and_true] at hvs
  rw [dbValC_inj hvs.1, dbValC_inj hvs.2] at hinv
  exact hinv ⟨ha', hb'⟩

end IxCC.AiurBackend.CertifiedBlake3MmcsChip

#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsChip.blake3Mmcs_chipSpec
#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsChip.digestBytesLayout_of_check
#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsChip.blake3MmcsSpec_iff
#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsChip.blake3Mmcs_chip_fails_of_invalid

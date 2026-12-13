import IxCCAiur.CertifiedBlake3Binding
import IxCCAiur.CertifiedBlake3FieldBody

/-! # `UInt32::from_field` contract for the field-word `blake3.compress` lowerings

Under `--field-lower`, `UInt32` values are carried as `.field` words, and the lowered
`blake3.compress` bodies (`blake3CompressFieldStructBody`, `blake3CompressMixedBody`) rebuild
each word with `UInt32::from_field`. Their soundness theorems take the contract of that function
as a premise (`hu32ff`). This module derives the contract from the BLAKE3 library world plus the
exact body of `UInt32::from_field`, checks that body on a prepared source, and carries the
contract into the gate's unfused world. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBlake3FieldChip

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Fn)
open IxCC.AiurBackend.Gadgets (WorldHasFn evalFn_plain_inv evalExpr_let_bind_inv evalExpr_hint_inv
  evalExpr_call1_inv evalExpr_let_wildcard_inv evalExpr_assertEq_inv)
open IxCC.AiurBackend.Blake3Spec (evalExpr_var_eq)
open IxCC.AiurBackend.TypedWorld (u32FromFieldBody isU32Word)

variable {F : Type} [Field F] [DecidableEq F]

/-- The contract of `UInt32::from_field` that the field-word compress bodies assume. -/
def U32FromFieldSpec (world : World F) : Prop :=
  ∀ v h r h', EvalFn world "UInt32::from_field" [v] h r h' →
    ∃ n, n < U32.base ∧ v = .field (n : F) ∧ isU32Word n r ∧ h' = h

/-- `UInt32::from_field` with its exact body meets `U32FromFieldSpec` in a BLAKE3 library world. -/
theorem u32FromFieldSpec_of_lib {world : World F} (lib : Blake3Spec.Blake3LibraryWorld world)
    (hfn : WorldHasFn world "UInt32::from_field" ["value"] u32FromFieldBody) :
    U32FromFieldSpec world := by
  intro v h r h' ev
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vword, _, evWord, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evWord
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := Blake3Spec.eval_u32_from_fields lib calFF
  obtain ⟨_, _, evAss, k3⟩ := evalExpr_let_wildcard_inv k2
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vw', _, evw', calC⟩ := evalExpr_call1_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw'
  obtain ⟨rfl, rfl⟩ := Blake3Spec.eval_u32_compact lib calC
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k3
  set w := Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3
  refine ⟨w.toNat, w.toNat_lt, heq.symm, ?_, rfl⟩
  rw [← Blake3Spec.wv_wordOfBytes]
  exact Blake3Spec.isU32Val_wv w

/-- Decidable check that a prepared source holds `UInt32::from_field` with its exact body. -/
def checkU32FromField (s : Generic.Source F) : Bool :=
  match s.program.findFunction? "UInt32::from_field" with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ["value"]) &&
      (f.body == u32FromFieldBody)
  | none => false

theorem u32FromFieldSpec_of_check {s : Generic.Source F} (lib : Blake3Spec.Blake3LibraryWorld s.world)
    (h : checkU32FromField s = true) : U32FromFieldSpec s.world :=
  u32FromFieldSpec_of_lib lib (World.worldHasFn_of_check s (by decide) h)

/-- `U32FromFieldSpec` holds in the gate's unfused world when it holds in the source world. -/
theorem u32FromFieldSpec_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hs : U32FromFieldSpec s.world) :
    U32FromFieldSpec (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) :=
  fun v h r h' ev =>
    hs v h r h' (InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fnsRun
      (by decide) ev)

/-! ## Field-word structure layouts -/

open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (qualified qualifyName qualifyExprF ctorNameOf isPlainExpr
  isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (FieldCompatible)
open IxCC.AiurBackend.TypedRep (Rep repOf dataIsPtr dataFieldNeedsPtr dataQName scanFeatures)
open IxCC.AiurBackend.TypedBackward (TVR TVRs TVRDataFields)
open IxCC.AiurBackend.BoundLink (ChipSpec funParamReps funRetRep)
open IxCC.AiurBackend.CompressionIntrinsics (FieldWordsStructSpec blake3CompressFieldStructBody)
open IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof (FieldDigest32StructVal u64OfLoHi)
open IxCC.AiurBackend.CertifiedBlake3FieldBody (fieldOrObjF wordOfF wordOfF_eq
  FieldCompressContracts evalExpr_blake3CompressFieldStructBody_soundF)
open IxCC.AiurBackend.FirSym (digestVal blockVal dList bList)
open IxCC.AiurBackend.CertifiedBlake3Chip (blake3CompressSpec blake3Compress_pure)
open StarkWire (Digest32 Block16)

/-- Whether `r` is a raw-`Field` natural representation with bound at least `lb`. -/
def natRepAtLeast (lb : Nat) : Rep → Bool
  | .nat b => decide (lb ≤ b)
  | _ => false

theorem natRepAtLeast_iff {lb : Nat} {r : Rep} (h : natRepAtLeast lb r = true) :
    ∃ b, r = .nat b ∧ lb ≤ b := by
  cases r <;> simp_all [natRepAtLeast]

/-- A single-constructor data type `d` of `n` unboxed raw-`Field` natural fields, each with
bound at least `lb`, whose constructor key `k` has the unique row `idx` in `P.ctors`. -/
structure NatStructLayout (P : Program) (cert : ShapeCert) (d : Nat) (k : CtorKey)
    (idx n lb : Nat) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? d = some D ∧
    ∃ fl : List Shape, D.ctors = [(k, fl)] ∧ fl.length = n ∧
      ∀ sh ∈ fl, natRepAtLeast lb (repOf P cert (scanFeatures P) sh) = true
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idx]? = some e ∧ e.key = k ∧ e.arity = n
  uniq : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = k → i = idx
  noPtr : dataIsPtr P cert (scanFeatures P) d = false

/-- The FIR value of a natural literal. -/
abbrev natLitV (n : Nat) : IxCC.Fir.Val := .lit (.nat n)

/-- The `.field` encoding of a `UInt32` word. -/
abbrev fw (x : UInt32) : SourceValue F := .field (x.toNat : F)

omit [DecidableEq F] in
theorem tvr_nat_inv {P : Program} {cert : ShapeCert} {h : Heap F} {b : Nat} {v : IxCC.Fir.Val}
    {w : SourceValue F} (ht : TVR P cert (scanFeatures P) h (.nat b) v w) :
    ∃ n, n < b ∧ n < Lower.natLimit ∧ v = natLitV n ∧ w = .field (n : F) := by
  cases ht with
  | @nat _ n hs => exact ⟨n, lt_of_lt_of_le hs (Nat.min_le_left _ _),
      lt_of_lt_of_le hs (Nat.min_le_right _ _), rfl, rfl⟩

omit [DecidableEq F] in
theorem tvr_natWord_mk {P : Program} {cert : ShapeCert} {h : Heap F} {b : Nat}
    (hb : U32.base ≤ b) (x : UInt32) :
    TVR P cert (scanFeatures P) h (.nat b) (FirSym.wv x) (fw x) := by
  have hx := x.toNat_lt
  refine .nat (lt_min ?_ ?_)
  · have : x.toNat < U32.base := by simpa [U32.base] using hx
    omega
  · simp only [Lower.natLimit]; omega

omit [DecidableEq F] in
private theorem fields_nat_inv {P : Program} {cert : ShapeCert} {h : Heap F} {d lb : Nat} :
    ∀ {fl : List Shape} {fs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
      (∀ sh ∈ fl, natRepAtLeast lb (repOf P cert (scanFeatures P) sh) = true) →
      TVRDataFields P cert (scanFeatures P) h d fl fs ws →
      ∃ ns : List Nat, ns.length = fl.length ∧ (∀ n ∈ ns, n < Lower.natLimit) ∧
        fs = ns.map natLitV ∧ ws = ns.map fun (n : Nat) => .field (n : F)
  | [], _, _, _, .nil => ⟨[], rfl, (fun _ h => by cases h), rfl, rfl⟩
  | sh :: fl, _, _, hreps, .consInline _ hd tl => by
    obtain ⟨b, hb, _⟩ := natRepAtLeast_iff (hreps sh List.mem_cons_self)
    rw [hb] at hd
    obtain ⟨n, _, hn, rfl, rfl⟩ := tvr_nat_inv hd
    obtain ⟨ns, hl, hlt, rfl, rfl⟩ :=
      fields_nat_inv (fun s hs => hreps s (List.mem_cons_of_mem _ hs)) tl
    refine ⟨n :: ns, by simp [hl], fun m hm => ?_, rfl, rfl⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn
    · exact hlt m hm
  | sh :: _, _, _, hreps, .consPtr hptr _ _ _ => by
    obtain ⟨b, hb, _⟩ := natRepAtLeast_iff (hreps sh List.mem_cons_self)
    rw [hb] at hptr
    simp [dataFieldNeedsPtr] at hptr

omit [DecidableEq F] in
private theorem fields_natWord_mk {P : Program} {cert : ShapeCert} {h : Heap F} {d : Nat} :
    ∀ {fl : List Shape} {xs : List UInt32}, fl.length = xs.length →
      (∀ sh ∈ fl, natRepAtLeast U32.base (repOf P cert (scanFeatures P) sh) = true) →
      TVRDataFields P cert (scanFeatures P) h d fl (xs.map FirSym.wv) (xs.map fw)
  | [], [], _, _ => .nil
  | sh :: fl, x :: xs, hl, hreps => by
    obtain ⟨b, hb, hle⟩ := natRepAtLeast_iff (hreps sh List.mem_cons_self)
    refine .consInline (by rw [hb]; simp [dataFieldNeedsPtr]) (by rw [hb]; exact tvr_natWord_mk hle x)
      (fields_natWord_mk (Nat.succ.inj hl) (fun s hs => hreps s (List.mem_cons_of_mem _ hs)))
  | [], _ :: _, hl, _ => by cases hl
  | _ :: _, [], hl, _ => by cases hl

omit [DecidableEq F] in
/-- Inversion of `TVR` at a natural-field structure layout. -/
theorem tvr_natStruct_inv {P : Program} {cert : ShapeCert} {h : Heap F} {d idx n lb : Nat}
    {k : CtorKey} (L : NatStructLayout P cert d k idx n lb) {v : IxCC.Fir.Val}
    {w : SourceValue F} (ht : TVR P cert (scanFeatures P) h (.data d) v w) :
    ∃ (c : CtorInfo) (ns : List Nat), c.key = k ∧ ns.length = n ∧
      (∀ x ∈ ns, x < Lower.natLimit) ∧ v = .ctor c (ns.map natLitV) ∧
      w = .construct (dataQName d) (ctorNameOf idx k) (ns.map fun (x : Nat) => .field (x : F)) := by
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
    obtain ⟨ns, hnl, hlt, rfl, rfl⟩ := fields_nat_inv hreps fields
    exact ⟨c, ns, hk, by rw [hnl, hfl], hlt, rfl, by rw [hk]⟩
  | dataPtrVal hptr =>
    rw [L.noPtr] at hptr
    cases hptr

omit [DecidableEq F] in
/-- Construction of `TVR` at a natural-field structure layout whose bounds cover `UInt32`. -/
theorem tvr_natStruct_mk {P : Program} {cert : ShapeCert} (h : Heap F) {d idx n : Nat}
    {k : CtorKey} (L : NatStructLayout P cert d k idx n U32.base) {c : CtorInfo} (hk : c.key = k)
    {xs : List UInt32} (hxl : xs.length = n) :
    TVR P cert (scanFeatures P) h (.data d) (.ctor c (xs.map FirSym.wv))
      (.construct (dataQName d) (ctorNameOf idx k) (xs.map fw)) := by
  obtain ⟨D, hD, fl, hctors, hfl, hreps⟩ := L.data
  obtain ⟨e, he, hek, hea⟩ := L.row
  rw [← hk]
  exact .dataVal L.noPtr hD (by rw [hctors, hk]; exact List.mem_singleton_self _) he
    (hek.trans hk.symm) (by simp [hxl, hea]) (by rw [hfl, hea])
    (fields_natWord_mk (by rw [hfl, hxl]) hreps)

/-! ## Natural inputs that encode words -/

/-- The field elements of a list of naturals, as a vector. -/
def natsVec (ns : List Nat) {n : Nat} (hl : ns.length = n) : Vector F n :=
  ⟨(ns.map fun (x : Nat) => (x : F)).toArray, by simp [hl]⟩

omit [DecidableEq F] in
theorem natsVec_get (ns : List Nat) {n : Nat} (hl : ns.length = n) (i : Nat) (hi : i < n) :
    (natsVec (F := F) ns hl)[i] = ((ns[i]'(by omega) : Nat) : F) := by
  simp [natsVec]

omit [DecidableEq F] in
/-- A natural below `2^56` whose field image encodes a word is that word. -/
theorem nat_eq_word (fc : FieldCompatible F) {n : Nat} {w : UInt32} (hn : n < Lower.natLimit)
    (h : (n : F) = (w.toNat : F)) : n = w.toNat := by
  have hw := w.toNat_lt
  have m1 : n ∈ Set.Iio (2 ^ 57) := by
    change n < 2 ^ 57; simp only [Lower.natLimit] at hn; omega
  have m2 : w.toNat ∈ Set.Iio (2 ^ 57) := by change w.toNat < 2 ^ 57; omega
  exact fc m1 m2 h

omit [DecidableEq F] in
/-- Naturals below `2^56` whose field images all encode words are those words. -/
theorem nats_eq_words (fc : FieldCompatible F) (ns : List Nat) {n : Nat} (hl : ns.length = n)
    (hlt : ∀ x ∈ ns, x < Lower.natLimit)
    (hw : ∀ i (hi : i < n), (natsVec (F := F) ns hl)[i] =
      ((wordOfF (natsVec (F := F) ns hl)[i]).toNat : F)) :
    ns = (List.ofFn fun k : Fin n => wordOfF (natsVec (F := F) ns hl)[k]).map UInt32.toNat := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hi : i < n := by omega
    have := hw i hi
    rw [natsVec_get ns hl i hi] at this
    simp only [List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    rw [natsVec_get ns hl i hi]
    exact nat_eq_word fc (hlt _ (List.getElem_mem _)) this

omit [DecidableEq F] in
theorem natLits_words (xs : List UInt32) :
    (xs.map UInt32.toNat).map natLitV = xs.map FirSym.wv := by
  simp [FirSym.wv, Function.comp_def]

/-! ## The chip specification of the field-word lowering -/

/-- Names and layouts of a function bound to `blake3.compress` by
`blake3CompressFieldStructBody` with every word an unboxed raw-`Field` natural. -/
structure Blake3CompressFieldChipShape (P : Program) (cert : ShapeCert) (g : FunId)
    (sCv sM : FieldWordsStructSpec) (dOutDesc : WitnessIO.DigestWordsDesc) (kD kB : CtorKey) where
  dCv : Nat
  dM : Nat
  dOut : Nat
  iD : Nat
  iB : Nat
  bLo : Nat
  bHi : Nat
  bLen : Nat
  bFl : Nat
  lCv : NatStructLayout P cert dCv kD iD 8 0
  lM : NatStructLayout P cert dM kB iB 16 0
  lOut : NatStructLayout P cert dOut kD iD 8 U32.base
  nCv : qualifyName sCv.enumName = dataQName dCv ∧ sCv.mkCtor = ctorNameOf iD kD ∧
    sCv.isObjs = List.replicate 8 false
  nM : qualifyName sM.enumName = dataQName dM ∧ sM.mkCtor = ctorNameOf iB kB ∧
    sM.isObjs = List.replicate 16 false
  nOut : qualifyName dOutDesc.enumName = dataQName dOut ∧ dOutDesc.mkCtor = ctorNameOf iD kD
  hLen : bLen ≤ U32.base
  hFl : bFl ≤ U32.base
  params : ∀ fd, P.fun? g = some fd →
    funParamReps P cert g fd = [.data dCv, .data dM, .nat bLo, .nat bHi, .nat bLen, .nat bFl]
  ret : funRetRep P cert g = .data dOut

private theorem digest_of_list {xs : List UInt32} (hl : xs.length = 8) :
    ∃ d : Digest32, xs = dList d := by
  match xs, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, rfl⟩

private theorem block_of_list {xs : List UInt32} (hl : xs.length = 16) :
    ∃ m : Block16, xs = bList m := by
  match xs, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    exact ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, rfl⟩

private theorem vector_eq_of_toList {α : Type} {n : Nat} {a b : Vector α n}
    (h : a.toList = b.toList) : a = b := by
  rcases a with ⟨⟨la⟩, ha⟩
  rcases b with ⟨⟨lb⟩, hb⟩
  simp only [Vector.toList_mk] at h
  subst h
  rfl

omit [DecidableEq F] in
private theorem fieldStruct_val (en ctor : String) (isObjs : List Bool) {n : Nat}
    (hObjs : isObjs = List.replicate n false) (ns : List Nat) (hl : ns.length = n) :
    (Value.construct en ctor (ns.map fun (x : Nat) => .field (x : F)) : SourceValue F) =
      .construct en ctor ((List.range n).map fun i =>
        if hi : i < n then fieldOrObjF (isObjs.getD i false) (natsVec (F := F) ns hl)[i]
        else .tuple []) := by
  congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    simp [hObjs, hi, fieldOrObjF, natsVec_get ns hl i hi]

/-- **Chip side**: a function bound by `blake3CompressFieldStructBody` (all words unboxed raw
`Field` naturals) computes `StarkWire.blake3Compress` on `TVR`-related arguments, returning a
`TVR`-related digest. The `< 2^32` bound of every input word is not assumed: it follows from the
body's `UInt32::from_field` calls. -/
theorem blake3CompressField_chipSpec {P : Program} {cert : ShapeCert} {world : World F}
    {g : FunId} {chip : String} {sCv sM : FieldWordsStructSpec}
    {dOutDesc : WitnessIO.DigestWordsDesc} {kD kB : CtorKey}
    {cOut : CtorInfo} (hk : cOut.key = kD)
    (fc : FieldCompatible F) (K : FieldCompressContracts world)
    (hu32ff : U32FromFieldSpec world)
    (S : Blake3CompressFieldChipShape P cert g sCv sM dOutDesc kD kB)
    {cvN mN loN hiN lenN flN : String} (hnd : [cvN, mN, loN, hiN, lenN, flN].Nodup)
    (hwf : WorldHasFn world chip [cvN, mN, loN, hiN, lenN, flN]
      (qualifyExprF F (blake3CompressFieldStructBody sCv sM dOutDesc (List.replicate 8 false)
        cvN mN loN hiN lenN flN false false false false))) :
    ChipSpec P cert world g chip (blake3CompressSpec kD kB cOut) where
  chip_spec := by
    have hc : U32.Compatible F := Blake3Spec.u32Compat_of_fieldCompatible fc
    intro fd hfun vs ws h r h' htvrs _ ev
    rw [S.params fd hfun] at htvrs
    cases htvrs with | cons t0 r1 =>
    cases r1 with | cons t1 r2 =>
    cases r2 with | cons t2 r3 =>
    cases r3 with | cons t3 r4 =>
    cases r4 with | cons t4 r5 =>
    cases r5 with | cons t5 r6 =>
    cases r6
    obtain ⟨c1, ns1, hk1, hl1, hlt1, rfl, rfl⟩ := tvr_natStruct_inv S.lCv t0
    obtain ⟨c2, ns2, hk2, hl2, hlt2, rfl, rfl⟩ := tvr_natStruct_inv S.lM t1
    obtain ⟨nLo, _, hLoLt, rfl, rfl⟩ := tvr_nat_inv t2
    obtain ⟨nHi, _, hHiLt, rfl, rfl⟩ := tvr_nat_inv t3
    obtain ⟨nLen, hLenB, _, rfl, rfl⟩ := tvr_nat_inv t4
    obtain ⟨nFl, hFlB, _, rfl, rfl⟩ := tvr_nat_inv t5
    have hLen32 : nLen < 2 ^ 32 := by have := S.hLen; simp only [U32.base] at this; omega
    have hFl32 : nFl < 2 ^ 32 := by have := S.hFl; simp only [U32.base] at this; omega
    have hLenW : (UInt32.ofNat nLen).toNat = nLen := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hLen32
    have hFlW : (UInt32.ofNat nFl).toNat = nFl := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hFl32
    have hplain : isPlainExpr (qualifyExprF F
        (blake3CompressFieldStructBody sCv sM dOutDesc (List.replicate 8 false)
          cvN mN loN hiN lenN flN false false false false)) = true := by
      rw [isPlainExpr_qualifyExprF]
      rfl
    obtain ⟨_, evBody⟩ := evalFn_plain_inv hwf hplain ev
    obtain ⟨hcvn, hcvc, hcvo⟩ := S.nCv
    obtain ⟨hmn, hmc, hmo⟩ := S.nM
    set cvX : Vector F 8 := natsVec ns1 hl1
    set mX : Vector F 16 := natsVec ns2 hl2
    have hvCv := fieldStruct_val (F := F) (qualifyName sCv.enumName) sCv.mkCtor sCv.isObjs hcvo ns1 hl1
    have hvM := fieldStruct_val (F := F) (qualifyName sM.enumName) sM.mkCtor sM.isObjs hmo ns2 hl2
    rw [hcvn, hcvc] at hvCv
    rw [hmn, hmc] at hvM
    have evB : EvalExpr world []
        [(cvN, .construct (qualifyName sCv.enumName) sCv.mkCtor ((List.range 8).map fun i =>
            if hi : i < 8 then fieldOrObjF (sCv.isObjs.getD i false) cvX[i] else .tuple [])),
         (mN, .construct (qualifyName sM.enumName) sM.mkCtor ((List.range 16).map fun i =>
            if hi : i < 16 then fieldOrObjF (sM.isObjs.getD i false) mX[i] else .tuple [])),
         (loN, fieldOrObjF false (nLo : F)), (hiN, fieldOrObjF false (nHi : F)),
         (lenN, CompressionIntrinsicsStarkWireProof.u32FieldOrObj F false (UInt32.ofNat nLen)),
         (flN, CompressionIntrinsicsStarkWireProof.u32FieldOrObj F false (UInt32.ofNat nFl))]
        (qualifyExprF F (blake3CompressFieldStructBody sCv sM dOutDesc (List.replicate 8 false)
          cvN mN loN hiN lenN flN false false false false)) h r h' := by
      rw [hcvn, hcvc, hmn, hmc, ← hvCv, ← hvM]
      simpa [List.zip, fieldOrObjF, CompressionIntrinsicsStarkWireProof.u32FieldOrObj,
        hLenW, hFlW] using evBody
    obtain ⟨hCvW, hMW, hLoW, hHiW, hOut, rfl⟩ :=
      evalExpr_blake3CompressFieldStructBody_soundF hc K hu32ff hnd cvX mX _ _ evB
    have hns1 := nats_eq_words fc ns1 hl1 hlt1 hCvW
    have hns2 := nats_eq_words fc ns2 hl2 hlt2 hMW
    have hnLo := nat_eq_word fc hLoLt hLoW
    have hnHi := nat_eq_word fc hHiLt hHiW
    set xs1 := List.ofFn fun k : Fin 8 => wordOfF cvX[k]
    set xs2 := List.ofFn fun k : Fin 16 => wordOfF mX[k]
    obtain ⟨cv, hcv⟩ := digest_of_list (xs := xs1) (by simp [xs1])
    obtain ⟨m, hm⟩ := block_of_list (xs := xs2) (by simp [xs2])
    set lo := wordOfF (nLo : F)
    set hi := wordOfF (nHi : F)
    set len := UInt32.ofNat nLen
    set fl := UInt32.ofNat nFl
    have hCvV : (Vector.ofFn fun k : Fin 8 => wordOfF cvX[k]) = CompressWrapSpec.digest32ToCV cv :=
      vector_eq_of_toList (by rw [Vector.toList_ofFn]; exact hcv)
    have hMV : (Vector.ofFn fun k : Fin 16 => wordOfF mX[k]) = CompressWrapSpec.block16ToPure m :=
      vector_eq_of_toList (by rw [Vector.toList_ofFn]; exact hm)
    rw [hCvV, hMV, ← blake3Compress_pure] at hOut
    refine ⟨digestVal cOut (StarkWire.blake3Compress cv m lo hi len fl),
      ⟨c1, c2, cv, m, lo, hi, len, fl, hk1, hk2, ?_, rfl⟩, ?_⟩
    · rw [hns1, hns2, natLits_words, natLits_words, hcv, hm, hnLo, hnHi]
      simp only [digestVal, blockVal, natLitV, FirSym.wv, len, fl, hLenW, hFlW]
    · rw [S.ret]
      have hr : r = .construct (dataQName S.dOut) (ctorNameOf S.iD kD)
          ((dList (StarkWire.blake3Compress cv m lo hi len fl)).map fw) := by
        rw [hOut, S.nOut.1, S.nOut.2]; rfl
      rw [hr]
      exact tvr_natStruct_mk _ S.lOut hk rfl

end IxCC.AiurBackend.CertifiedBlake3FieldChip

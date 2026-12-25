import Ix.Cert.MultiStarkSource.Goldilocks
import Ix.Cert.MultiStarkSource.Blake3KeyedLoop

set_option autoImplicit false

/-! # The Merkle compression `Mmcs::mmcs_compress`

A digest `ProofDeserialize::Digest = [U64; 4]` holds the 32 bytes of a chaining value, four
words of eight bytes each: `digV cv` (a `Cryptix.CertiFRI.P3.Digest` `d` as `digV (digestToCV d)`).
`Mmcs::mmcs_compress(ap, bp)` reads the two digests, lays their 64 bytes out as one block and
compresses it once from the context key of `derive_key("multi-stark/v6/merkle/compress")`
with counter `0`, length `64` and flags `75 = CHUNK_START | CHUNK_END | ROOT |
DERIVE_KEY_MATERIAL`. That is CertiFRI's `Blake3Domain.merkleCompress.hashPair`
(`mmcs_compress_spec`).

The body is read through `Field.Pure`: every expression but the two loads and the final store
leaves the heap and has one value. -/

namespace MultiStarkSource.Aggregate.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open _root_.Blake3.Pure (CV compress wordBytes)
open IxVM.Refinement.Ingress (vecV wv bv u64v u64v_zero vecV_append8)
open MultiStarkSource.Aggregate.Field (Pure Pure.congr pure_var pure_literal pure_index pure_let)
open Ix.Cert.MultiStark (digestToCV)

/-- Eight bytes: those of the words `x` and `y`, little-endian (`UInt64::U64`). -/
def u64w (x y : UInt32) : SourceValue F :=
  .tuple [bv (wordBytes x)[0], bv (wordBytes x)[1], bv (wordBytes x)[2], bv (wordBytes x)[3],
    bv (wordBytes y)[0], bv (wordBytes y)[1], bv (wordBytes y)[2], bv (wordBytes y)[3]]

/-- **A digest** (`ProofDeserialize::Digest`) holding the bytes of the chaining value `cv`. -/
def digV (cv : CV) : SourceValue F :=
  .tuple [u64w cv[0] cv[1], u64w cv[2] cv[3], u64w cv[4] cv[5], u64w cv[6] cv[7]]

/-! ## Pure argument lists -/

/-- Every derivation of the arguments `es` under `locals` returns `vs` and leaves the heap. -/
def PureArgs (locals : Environment F Nat) (es : List (Generic.Expr F))
    (vs : List (SourceValue F)) : Prop :=
  ∀ {h vs' h' : _}, EvalArgs W [] locals es h vs' h' → vs' = vs ∧ h' = h

theorem pureArgs_nil (locals : Environment F Nat) : PureArgs locals [] [] := by
  intro h vs' h' ev
  exact ev.nil_inv

theorem pureArgs_cons {locals : Environment F Nat} {e : Generic.Expr F}
    {es : List (Generic.Expr F)} {v : SourceValue F} {vs : List (SourceValue F)}
    (p : Pure locals e v) (ps : PureArgs locals es vs) : PureArgs locals (e :: es) (v :: vs) := by
  intro h vs' h' ev
  obtain ⟨v', vs'', m, rfl, d, ds⟩ := ev.cons_inv
  obtain ⟨rfl, rfl⟩ := p d
  obtain ⟨rfl, rfl⟩ := ps ds
  exact ⟨rfl, rfl⟩

theorem pure_array {locals : Environment F Nat} {es : List (Generic.Expr F)}
    {vs : List (SourceValue F)} (ps : PureArgs locals es vs) :
    Pure locals (.array es) (.tuple vs) := by
  intro h r h' ev
  obtain ⟨ws, wargs, rfl⟩ := ev.array_inv
  obtain ⟨rfl, rfl⟩ := ps wargs
  exact ⟨rfl, rfl⟩

/-- A call of a one-argument function that returns its argument and leaves the heap. -/
theorem pure_call_id {nm : String}
    (spec : ∀ {x r : SourceValue F} {h h' : Heap F}, EvalFn W nm [x] h r h' → r = x ∧ h' = h)
    {locals : Environment F Nat} {e : Generic.Expr F} {v : SourceValue F} (p : Pure locals e v) :
    Pure locals (.call nm (some []) [e]) v := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p d1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  exact spec callee

/-! ## Library functions -/

theorem u32_fromBytes_spec {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::from_bytes" [x] h r h') : r = x ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.UInt32.from_bytes.lookup
    (by simp [MultiStarkSource.Aggregate.UInt32.from_bytes, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.UInt32.from_bytes] at body
  exact pure_var (by simp) body

theorem u32_toBytes_spec {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::to_bytes" [x] h r h') : r = x ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.UInt32.to_bytes.lookup
    (by simp [MultiStarkSource.Aggregate.UInt32.to_bytes, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.UInt32.to_bytes] at body
  exact pure_var (by simp) body

theorem pure_toBytes {locals : Environment F Nat} {e : Generic.Expr F} {v : SourceValue F}
    (p : Pure locals e v) : Pure locals (.call "UInt32::to_bytes" (some []) [e]) v :=
  pure_call_id u32_toBytes_spec p

theorem pure_fromBytes {locals : Environment F Nat} {e : Generic.Expr F} {v : SourceValue F}
    (p : Pure locals e v) : Pure locals (.call "UInt32::from_bytes" (some []) [e]) v :=
  pure_call_id u32_fromBytes_spec p

/-- A local looked up by evaluation. -/
local macro "lk%" : term => `(pure_var (by first | rfl | simp))

/-- A byte of a local word or digest: `x[i][j]`. -/
local macro "bt%" : term => `(pure_index (pure_index (pure_var (by first | rfl | simp)) (by rfl))
  (by rfl))

/-- A word of four bytes of a local digest. -/
local macro "w4%" : term => `(pure_fromBytes (pure_array <| pureArgs_cons bt% <|
  pureArgs_cons bt% <| pureArgs_cons bt% <| pureArgs_cons bt% <| pureArgs_nil _))

/-- Eight bytes of a local chaining value. -/
local macro "d8%" : term => `(pure_array <| pureArgs_cons bt% <| pureArgs_cons bt% <|
  pureArgs_cons bt% <| pureArgs_cons bt% <| pureArgs_cons bt% <| pureArgs_cons bt% <|
  pureArgs_cons bt% <| pureArgs_cons bt% <| pureArgs_nil _)

/-- A word of a local chaining value, through `UInt32::to_bytes`. -/
local macro "tb%" : term => `(pure_toBytes (pure_index (pure_var (by first | rfl | simp)) (by rfl)))

set_option maxRecDepth 4096 in
/-- **`StarkHash::b3_to_digest(h)`** lays the chaining value `h` out as a digest. -/
theorem b3_to_digest_spec {cv : CV} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_to_digest" [vecV cv] h r h') : r = digV cv ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.StarkHash.b3_to_digest.lookup
    (by simp [MultiStarkSource.Aggregate.StarkHash.b3_to_digest, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.StarkHash.b3_to_digest] at body
  refine Pure.congr
    (pure_let (pure_array <| pureArgs_cons tb% <| pureArgs_cons tb% <| pureArgs_cons tb% <|
        pureArgs_cons tb% <| pureArgs_cons tb% <| pureArgs_cons tb% <| pureArgs_cons tb% <|
        pureArgs_cons tb% <| pureArgs_nil _)
      (pure_array <| pureArgs_cons d8% <| pureArgs_cons d8% <| pureArgs_cons d8% <|
        pureArgs_cons d8% <| pureArgs_nil _))
    (by rfl) body
/-- The context key of `derive_key("multi-stark/v6/merkle/compress")`, word by word. -/
theorem merkleCompressKey_words :
    digestToCV Cryptix.CertiFRI.P3.v6MerkleCompressKey =
      #v[Aiur.Library.Blake3.wordOfBytes 51 118 77 204,
        Aiur.Library.Blake3.wordOfBytes 236 47 73 248,
        Aiur.Library.Blake3.wordOfBytes 253 177 4 87,
        Aiur.Library.Blake3.wordOfBytes 181 166 105 45,
        Aiur.Library.Blake3.wordOfBytes 181 235 113 168,
        Aiur.Library.Blake3.wordOfBytes 13 97 57 100,
        Aiur.Library.Blake3.wordOfBytes 230 107 232 137,
        Aiur.Library.Blake3.wordOfBytes 52 42 226 2] := by
  decide +kernel

open Aiur.Library.Blake3 (wordOfBytes) in
/-- **`StarkHash::v6_merkle_compress_cv()`** is the context key of
`derive_key("multi-stark/v6/merkle/compress")`, CertiFRI's
`Blake3Domain.merkleCompress.keyWords`. -/
theorem merkle_compress_cv_spec {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "StarkHash::v6_merkle_compress_cv" [] h r h' cs) :
    r = vecV (digestToCV Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.keyWords) ∧ h' = h := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, m1, cs1, m2, cs2, m3, cs3, m4, cs4, m5, cs5, m6, cs6,
    m7, cs7, m8, cs8, rfl, e1, e2, e3, e4, e5, e6, e7, e8, rfl, -⟩ :=
    Obs.«StarkHash::v6_merkle_compress_cv».obs ev
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e1
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e2
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e3
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e4
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e5
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e6
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e7
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e8
  refine ⟨?_, rfl⟩
  show _ = vecV (digestToCV Cryptix.CertiFRI.P3.v6MerkleCompressKey)
  rw [merkleCompressKey_words]
  have e : (vecV #v[wordOfBytes 51 118 77 204, wordOfBytes 236 47 73 248,
      wordOfBytes 253 177 4 87, wordOfBytes 181 166 105 45, wordOfBytes 181 235 113 168,
      wordOfBytes 13 97 57 100, wordOfBytes 230 107 232 137, wordOfBytes 52 42 226 2] :
      SourceValue F) =
      .tuple [wv (wordOfBytes 51 118 77 204), wv (wordOfBytes 236 47 73 248),
        wv (wordOfBytes 253 177 4 87), wv (wordOfBytes 181 166 105 45),
        wv (wordOfBytes 181 235 113 168), wv (wordOfBytes 13 97 57 100),
        wv (wordOfBytes 230 107 232 137), wv (wordOfBytes 52 42 226 2)] := rfl
  rw [e]
  simp only [IxVM.Refinement.Ingress.wv_wordOfBytes, IxVM.Refinement.Ingress.w4_lit]
  simp

/-! ## The compression -/

/-- A literal pattern `0`, as a Boolean test. -/
def isLitZero (e : Except EvalError (Aiur.Generic.Pattern F)) : Bool :=
  match e with
  | .ok (.literal x) => x == 0
  | _ => false

theorem eq_of_isLitZero {e : Except EvalError (Aiur.Generic.Pattern F)}
    (h : isLitZero e = true) : e = .ok (.literal 0) := by
  unfold isLitZero at h
  split at h
  · rw [beq_iff_eq] at h
    rw [h]
  · cases h

theorem byte0_const :
    W.constant "UInt8::BYTE_0" (Aiur.Generic.Ty.subst [] .field) = .ok (.literal 0) :=
  eq_of_isLitZero (by decide +kernel)

/-- The block of two digests is the block of their words. -/
theorem pairBlock_words (a b : Cryptix.CertiFRI.P3.Digest) :
    Ix.Cert.MultiStark.blockToPure (Cryptix.CertiFRI.P3.Blake3.pairBlock a b) =
      digestToCV a ++ digestToCV b := by
  rfl

/-- `merkleCompress.hashPair` is one compression with flags `75`. -/
theorem hashPair_cv (a b : Cryptix.CertiFRI.P3.Digest) :
    digestToCV (Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b) =
      compress (digestToCV Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.keyWords)
        (digestToCV a ++ digestToCV b) 0 (64 : Nat).toUInt32 (75 : UInt32) := by
  rw [Cryptix.CertiFRI.P3.Blake3Domain.hashPair, Ix.Cert.MultiStark.compress_eq, pairBlock_words]
  rfl

set_option maxRecDepth 4096 in
/-- **`Mmcs::mmcs_compress(ap, bp)`**: on pointers to the digests of `a` and `b`, the result
points to the digest of CertiFRI's `Blake3Domain.merkleCompress.hashPair a b`, stored in one new
heap cell. -/
theorem mmcs_compress_spec {a b : Cryptix.CertiFRI.P3.Digest} {ap bp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Mmcs::mmcs_compress" [ap, bp] h r h')
    (ha : loadValue h ap = .ok (digV (digestToCV a)))
    (hb : loadValue h bp = .ok (digV (digestToCV b))) :
    h' = h ++ [digV (digestToCV (Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b))] ∧
      r = .ptr (digV (digestToCV (Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b))).type
        h.length := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Mmcs.mmcs_compress.lookup
    (by simp [MultiStarkSource.Aggregate.Mmcs.mmcs_compress, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Mmcs.mmcs_compress] at body
  -- the context key
  obtain ⟨kv, m1, bs1, dk, mt1, d1⟩ := body.letValue_inv
  obtain ⟨vs0, m0, args0, ck⟩ := dk.call_inv
  obtain ⟨rfl, rfl⟩ := args0.nil_inv
  rw [instanceName_plain_some] at ck
  obtain ⟨_, ckObs⟩ := ck.observe
  obtain ⟨rfl, rfl⟩ := merkle_compress_cv_spec ckObs
  rw [matchPattern_bind] at mt1
  simp only [Except.ok.injEq, Option.some.injEq] at mt1
  subst mt1
  -- the two loads
  obtain ⟨av, m2, bs2, dla, mt2, d2⟩ := d1.letValue_inv
  obtain ⟨pa, dpa, lda⟩ := dla.load_inv
  obtain ⟨lpa, rfl⟩ := dpa.var_inv
  simp at lpa
  subst lpa
  rw [ha] at lda
  cases lda
  rw [matchPattern_bind] at mt2
  simp only [Except.ok.injEq, Option.some.injEq] at mt2
  subst mt2
  obtain ⟨bv', m3, bs3, dlb, mt3, d3⟩ := d2.letValue_inv
  obtain ⟨pb, dpb, ldb⟩ := dlb.load_inv
  obtain ⟨lpb, rfl⟩ := dpb.var_inv
  simp at lpb
  subst lpb
  rw [hb] at ldb
  cases ldb
  rw [matchPattern_bind] at mt3
  simp only [Except.ok.injEq, Option.some.injEq] at mt3
  subst mt3
  -- the block
  obtain ⟨blk, m4, bs4, dbl, mt4, d4⟩ := d3.letValue_inv
  obtain ⟨rfl, rfl⟩ := (Pure.congr
    (pure_array <| pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <|
      pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <|
      pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <|
      pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <| pureArgs_cons w4% <|
      pureArgs_cons w4% <| pureArgs_nil _)
    (w := vecV (digestToCV a ++ digestToCV b)) (by rw [vecV_append8]; rfl)) dbl
  rw [matchPattern_bind] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  -- the compression, laid out as a digest and stored
  obtain ⟨dv, m5, dd, rfl, rfl⟩ := d4.store_inv
  obtain ⟨vs1, m6, args1, cdig⟩ := dd.call_inv
  obtain ⟨cv, vs1', m7, rfl, dcomp, args1'⟩ := args1.cons_inv
  obtain ⟨rfl, rfl⟩ := args1'.nil_inv
  obtain ⟨vs2, m8, args2, ccomp⟩ := dcomp.call_inv
  obtain ⟨x1, vs3, m9, rfl, dx1, args3⟩ := args2.cons_inv
  obtain ⟨lx1, rfl⟩ := dx1.var_inv
  simp at lx1
  subst lx1
  obtain ⟨x2, vs4, m10, rfl, dx2, args4⟩ := args3.cons_inv
  obtain ⟨lx2, rfl⟩ := dx2.var_inv
  simp at lx2
  subst lx2
  obtain ⟨x3, vs5, m11, rfl, dx3, args5⟩ := args4.cons_inv
  obtain ⟨z, dz, rfl⟩ := dx3.repeat_inv
  obtain ⟨rfl, rfl⟩ := dz.global_literal_inv byte0_const
  obtain ⟨x4, vs6, m12, rfl, dx4, args6⟩ := args5.cons_inv
  obtain ⟨rfl, rfl⟩ := dx4.literal_inv
  obtain ⟨x5, vs7, m13, rfl, dx5, args7⟩ := args6.cons_inv
  obtain ⟨rfl, rfl⟩ := dx5.literal_inv
  obtain ⟨rfl, rfl⟩ := args7.nil_inv
  rw [instanceName_plain_some] at ccomp cdig
  rw [← u64v_zero, show (64 : F) = ((64 : Nat) : F) by simp,
    show (75 : F) = (((75 : UInt32).toNat : Nat) : F) by simp] at ccomp
  obtain ⟨rfl, rfl⟩ := Keyed.compress_init_spec (len := 64) (by norm_num) (by decide) ccomp
  rw [← hashPair_cv] at cdig
  obtain ⟨rfl, rfl⟩ := b3_to_digest_spec cdig
  exact ⟨rfl, rfl⟩

/-- **`Mmcs::mmcs_compress`** as a load: the result points to the digest of
`merkleCompress.hashPair a b`, in an extension of the heap. -/
theorem mmcs_compress_load {a b : Cryptix.CertiFRI.P3.Digest} {ap bp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Mmcs::mmcs_compress" [ap, bp] h r h')
    (ha : loadValue h ap = .ok (digV (digestToCV a)))
    (hb : loadValue h bp = .ok (digV (digestToCV b))) :
    Heap.Extends h h' ∧
      loadValue h' r =
        .ok (digV (digestToCV (Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b))) := by
  obtain ⟨rfl, rfl⟩ := mmcs_compress_spec ev ha hb
  exact ⟨Heap.Extends.snoc _ _, IxVM.Refinement.Ingress.loadValue_snoc _ _⟩

end MultiStarkSource.Aggregate.Mmcs

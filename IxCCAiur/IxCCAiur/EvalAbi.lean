import IxCCAiur.WitnessIO
import IxCCAiur.WitnessIOProofs
import IxCCAiur.Blake3Spec
import IxCCAiur.TypedClaim
import IxCCAiur.CompiledCert
import IxCC.Ixon.V3.Wire
import IxCC.Ixon.PureHash

/-! # Certified Canonical `ixonAddrPair` ABI Wrapper (`IxCCAiur.EvalAbi`)

Defines and certifies the canonical depth-free 18-word `ixonAddrPair` ABI wrapper
`Prog::main_eval(in_addr : [Field; 8]) -> [Field; 8]` for dynamically linked
`ixcc-aiur` circuits (matching `Ix.DynamicLink.CodecTag.ixonAddrPair`):

1. **Canonical 18-word claim layout (`ixonAddrPairClaim`, `evalAbi_claim_format`)**:
   `[1, entry_idx, in_u32[0..7], out_u32[0..7]]` (depth-free), where
   `in_u32[0..7] = pack32(in_addr)` and `out_u32[0..7] = pack32(out_addr)` match
   `Blake3::pack_digest` and `Ix.DynamicLink.DynamicLinkStatement.expectedMultiStarkClaim`.
2. **Canonical Ixon call-shape & output framing (`EvalCallShape`, `EvalResultShape`,
   `ValueCodec`, `WellFormedEvalPair`)**:
   Given raw Ixon constant bytes `bytes_I` (with `blake3(bytes_I) = in_addr`),
   checks canonical decoding to a safe, universe-monomorphic definition
   (`kind = .defn`, `safety = .safe`, `lvls = 0`, `refs[0] = targetAddr`, body
   `App(Ref(0), argExprs)`), target execution `F(args) = res`, and canonical output
   constant `bytes_O` preserving **identical erased type bytes to `I`**
   (`exprBytes dOut.typ = exprBytes dIn.typ`) with literal body encoding `res`
   and `blake3(bytes_O) = out_addr`.
3. **Formal Aiur authenticated wrapper (`evalAbiWrapperBody`, `evalAbiWrapperFn`,
   `evalAbiWrapper_eval_inv`)**:
   Reads `bytes_I` and `bytes_O` through `WitnessIO`'s checked `StarkIO` / `KzgIO`
   ingress readers, authenticates `bytes_I` in-circuit against the 8 public input
   words using `Blake3::hash` + `Blake3::pack_digest`, invokes the inner ABI checker
   / compiled target, and outputs `Blake3::pack_digest(Blake3::hash(bytes_O))`.
4. **End-to-end bridge theorems (`evalAbi_sound`, `evalAbi_sound_typedCert`,
   `evalAbi_deterministic_output`)**:
   - `evalAbi_sound`: any Goldilocks circuit acceptance of the wrapper (coupled with
     inner compiled circuit soundness) yields authenticated preimages `(bytes_I, bytes_O)`
     such that, barring a BLAKE3 collision against a committed input `bytes_I_ref`,
     `bytes_I_ref` decodes to a well-formed `App(Ref A_F, args)` definition and `bytes_O`
     encodes the canonical result `F(args)` with identical erased type bytes.
   - `evalAbi_sound_typedCert`: direct specialization composing with `CompiledCert.TypedCert`
     / `TypedClaim` (`SrcEval` execution, escape-free via `Progress.checkShape`).
   - `evalAbi_deterministic_output`: for any deterministic `F` and fixed committed `bytes_I`,
     `out_addr` is uniquely determined up to a BLAKE3 collision.

Strictly pure Lean 4, zero `sorry`, zero `admit`, zero custom `axiom`,
zero `native_decide`, zero `bv_decide`, zero `partial`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.EvalAbi

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn vE litE letE seqE callE assertion
   hasDoubleColon qualifyName qualifyExprF isPlainExpr isPlainList)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv
   evalExpr_call1_inv evalExpr_call2_inv evalExpr_array8_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_assertEq_inv)
open IxCC.AiurBackend.Blake3Spec
  (vecV Blake3Contracts checkBlake3World)
open IxCC.AiurBackend.WitnessIO
  (isValidByteList isValidByteList_ofUInt8List ByteStreamRel
   StarkIOWorld KzgIOWorld WitnessChannelKind qualifyName_readerFn
   witness_stream_exists)
open IxCC.AiurBackend.Claim (G)

/-! ## Section 1: 32-Byte BLAKE3 Address ↔ 8-Word `u32` Packing & Canonical 18-Word Claim -/

/-- Typed 32-byte BLAKE3 address for the v0.5 8-word `ixonAddrPair` ABI
(`Blake3::hash` + `Blake3::pack_digest`), distinct from 64-byte `B2M16` `IxCC.Ixon.Address`. -/
structure Blake3Addr where
  hash : ByteArray
  size_eq : hash.size = 32
  deriving DecidableEq, Repr

/-- Indexed byte access into a 32-byte `Blake3Addr`. -/
def Blake3Addr.get (a : Blake3Addr) (i : Fin 32) : UInt8 :=
  a.hash.data[i.val]'(by have h := a.size_eq; change a.hash.data.size = 32 at h; omega)

/-- Pure 32-byte BLAKE3 hash returning a `Blake3Addr`. -/
def Blake3Addr.blake3Pure (x : ByteArray) : Blake3Addr :=
  ⟨(Blake3.Pure.hash x).val, (Blake3.Pure.hash x).property⟩

/-- Extensionality for 32-byte `Blake3Addr` values. -/
theorem address_ext {a b : Blake3Addr}
    (h : ∀ i : Fin 32, a.get i = b.get i) : a = b := by
  cases a with
  | mk ha hsa =>
    cases b with
    | mk hb hsb =>
      have hba : ha = hb := by
        apply ByteArray.ext
        apply Array.ext
        · exact hsa.trans hsb.symm
        · intro i hi1 _
          have hi32 : i < 32 := hsa ▸ hi1
          exact h ⟨i, hi32⟩
      cases hba
      rfl

/-- Convert a 32-byte `Blake3.Pure.Digest` into a typed `Blake3Addr`. -/
def digestToAddress (d : Blake3.Pure.Digest) : Blake3Addr :=
  ⟨⟨d.toArray⟩, by simp [ByteArray.size]⟩

theorem digestToAddress_get (d : Blake3.Pure.Digest) (i : Fin 32) :
    (digestToAddress d).get i = d[i.val] := rfl

theorem digestToAddress_inj : Function.Injective digestToAddress := by
  intro d₁ d₂ h
  apply Vector.ext
  intro i hi
  have hg := congrArg (fun a => a.get ⟨i, hi⟩) h
  simpa [digestToAddress_get] using hg

/-- `Blake3Addr.blake3Pure` on a byte list agrees definitionally with
`digestToAddress (Blake3.Pure.digest bs)`. -/
theorem blake3Pure_ofList (bs : List UInt8) :
    Blake3Addr.blake3Pure ⟨bs.toArray⟩ = digestToAddress (Blake3.Pure.digest bs) := by
  simp [Blake3Addr.blake3Pure, Blake3.Pure.hash, digestToAddress]

/-- Extract the `i`-th little-endian 32-bit word (`4i .. 4i+3`) of a `Blake3Addr`. -/
def pack32Word (a : Blake3Addr) (i : Fin 8) : UInt32 :=
  Aiur.Library.Blake3.wordOfBytes
    (a.get ⟨4 * i.val, by omega⟩)
    (a.get ⟨4 * i.val + 1, by omega⟩)
    (a.get ⟨4 * i.val + 2, by omega⟩)
    (a.get ⟨4 * i.val + 3, by omega⟩)

/-- Pack a 32-byte `Blake3Addr` into its 8 little-endian `UInt32` words
(a BLAKE3 `CV`), matching `Blake3::pack_digest`. -/
def pack32CV (a : Blake3Addr) : Blake3.Pure.CV :=
  Vector.ofFn (pack32Word a)

/-- Pack a 32-byte `Blake3Addr` into 8 `UInt64` words (each `< 2^32`),
matching `Ix.DynamicLink.CodecTag.ixonAddrPair`. -/
def pack32 (a : Blake3Addr) : Array UInt64 :=
  (pack32CV a).toArray.map UInt32.toUInt64

/-- Pack a 32-byte `Blake3Addr` into 8 field elements over `F`,
matching `Aiur.Library.Blake3.packDigest F (pack32CV a)`. -/
def pack32Fields (F : Type) [Field F] (a : Blake3Addr) : List F :=
  (Aiur.Library.Blake3.packDigest F (pack32CV a)).toList

theorem pack32_size (a : Blake3Addr) : (pack32 a).size = 8 := by
  simp [pack32]

theorem pack32Fields_length (F : Type) [Field F] (a : Blake3Addr) :
    (pack32Fields F a).length = 8 := by
  simp [pack32Fields]

theorem pack32_getElem (a : Blake3Addr) (i : Fin 8) :
    (pack32 a)[i.val]'(by rw [pack32_size]; exact i.isLt) = (pack32Word a i).toUInt64 := by
  simp [pack32, pack32CV]

theorem pack32_lt_u32 (a : Blake3Addr) (i : Fin 8) :
    ((pack32 a)[i.val]'(by rw [pack32_size]; exact i.isLt)).toNat < 2 ^ 32 := by
  rw [pack32_getElem]
  simpa using (pack32Word a i).toNat_lt

/-- Left inverse: unpacking a `CV` to 32 bytes and re-packing via `pack32CV`
recovers the exact original `CV`. -/
theorem pack32CV_cvBytes (cv : Blake3.Pure.CV) :
    pack32CV (digestToAddress (Blake3.Pure.cvBytes cv)) = cv := by
  apply Vector.ext
  intro i hi
  simp only [pack32CV, Vector.getElem_ofFn, pack32Word, digestToAddress_get]
  have hd0 : 4 * i / 4 = i := by omega
  have hm0 : 4 * i % 4 = 0 := by omega
  have hd1 : (4 * i + 1) / 4 = i := by omega
  have hm1 : (4 * i + 1) % 4 = 1 := by omega
  have hd2 : (4 * i + 2) / 4 = i := by omega
  have hm2 : (4 * i + 2) % 4 = 2 := by omega
  have hd3 : (4 * i + 3) / 4 = i := by omega
  have hm3 : (4 * i + 3) % 4 = 3 := by omega
  simp only [Blake3.Pure.cvBytes, Vector.getElem_ofFn,
    hd0, hm0, hd1, hm1, hd2, hm2, hd3, hm3, Aiur.Library.Blake3.wordOfBytes_wordBytes]

/-- Right inverse: packing a `Blake3Addr` to 8 `UInt32` words and
converting back via `Blake3.Pure.cvBytes` recovers the exact address. -/
theorem cvBytes_pack32CV (a : Blake3Addr) :
    digestToAddress (Blake3.Pure.cvBytes (pack32CV a)) = a := by
  apply address_ext
  intro j
  rw [digestToAddress_get]
  simp only [Blake3.Pure.cvBytes, Vector.getElem_ofFn, pack32CV, pack32Word,
    Aiur.Library.Blake3.wordBytes_wordOfBytes]
  have hj := j.isLt
  have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hidx : 4 * (j.val / 4) = j.val := by omega
    simp [h]; exact congrArg a.get (Fin.ext hidx)
  · have hidx : 4 * (j.val / 4) + 1 = j.val := by omega
    simp [h]; exact congrArg a.get (Fin.ext hidx)
  · have hidx : 4 * (j.val / 4) + 2 = j.val := by omega
    simp [h]; exact congrArg a.get (Fin.ext hidx)
  · have hidx : 4 * (j.val / 4) + 3 = j.val := by omega
    simp [h]; exact congrArg a.get (Fin.ext hidx)

theorem pack32CV_inj : Function.Injective pack32CV := by
  intro a b h
  rw [← cvBytes_pack32CV a, ← cvBytes_pack32CV b, h]

theorem pack32_inj : Function.Injective pack32 := by
  intro a b h
  apply pack32CV_inj
  ext i hi
  have hget := congrArg (fun arr : Array UInt64 => arr[i]?) h
  simp only [pack32, Array.getElem?_map, Array.getElem?_eq_getElem (by simp; omega : i < (pack32CV a).toArray.size),
    Array.getElem?_eq_getElem (by simp; omega : i < (pack32CV b).toArray.size),
    Option.map_some, Option.some.injEq] at hget
  have hnat := congrArg UInt64.toNat hget
  simpa using hnat

theorem pack32Fields_inj {F : Type} [Field F] (hc : U32.Compatible F) :
    Function.Injective (pack32Fields F) := by
  intro a b h
  apply pack32CV_inj
  apply Aiur.Library.Blake3.pack_digest_inj hc
  apply Vector.ext
  intro i hi
  have hlist := congrArg (fun l : List F => l[i]?) h
  simp only [pack32Fields,
    List.getElem?_eq_getElem (by simp; omega : i < (Aiur.Library.Blake3.packDigest F (pack32CV a)).toList.length),
    List.getElem?_eq_getElem (by simp; omega : i < (Aiur.Library.Blake3.packDigest F (pack32CV b)).toList.length),
    Option.some.injEq] at hlist
  simpa using hlist

theorem pack32Fields_eq_packDigest (F : Type) [Field F] (cv : Blake3.Pure.CV) :
    pack32Fields F (digestToAddress (Blake3.Pure.cvBytes cv)) =
      (Aiur.Library.Blake3.packDigest F cv).toList := by
  rw [pack32Fields, pack32CV_cvBytes]

theorem pack32Fields_blake3Pure (F : Type) [Field F] {bs : List UInt8}
    (hNat : Blake3.Pure.NativeInput bs) :
    pack32Fields F (Blake3Addr.blake3Pure ⟨bs.toArray⟩) =
      (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList := by
  rw [blake3Pure_ofList, ← Aiur.Library.Blake3.hash_model_spec bs hNat, pack32Fields_eq_packDigest]

theorem pack32_map_toField (F : Type) [Field F] (a : Blake3Addr) :
    (pack32 a).toList.map (fun w => (w.toNat : F)) = pack32Fields F a := by
  apply List.ext_getElem
  · simp [pack32, pack32Fields]
  · intro i h1 h2
    simp only [pack32, pack32Fields, Aiur.Library.Blake3.packDigest,
      List.getElem_map, Array.toList_map, Vector.getElem_toList, Vector.getElem_map]
    simp

/-- Formal Aiur call-channel namespace for public Multi-STARK entry claims (`CALL = 1`). -/
def evalAbiCallChannel : UInt64 := 1

/-- Canonical codec tag matching `Ix.DynamicLink.CodecTag.ixonAddrPair.toUInt64` (`1`):
two 32-byte Ixon addresses `(inAddr, outAddr)` packed as `8 + 8` little-endian `u32` words. -/
def codecTagIxonAddrPair : UInt64 := 1

/-- Canonical depth-free 18-word `ixonAddrPair` Multi-STARK public claim:
`[1, entryIdx, pack32(inAddr)[0..7], pack32(outAddr)[0..7]]`, matching
`Ix.DynamicLink.DynamicLinkStatement.expectedMultiStarkClaim` under
`Ix.DynamicLink.CodecTag.ixonAddrPair`. -/
def ixonAddrPairClaim (entryIdx : UInt64) (inAddr outAddr : Blake3Addr) :
    Array UInt64 :=
  #[evalAbiCallChannel, entryIdx] ++ pack32 inAddr ++ pack32 outAddr

/-- Field-element view of the canonical 18-word `ixonAddrPair` Multi-STARK claim. -/
def ixonAddrPairClaimFields (F : Type) [Field F] (entryIdx : UInt64)
    (inAddr outAddr : Blake3Addr) : List F :=
  [(evalAbiCallChannel.toNat : F), (entryIdx.toNat : F)] ++
    pack32Fields F inAddr ++ pack32Fields F outAddr

/-- Pure mirror of `Ix.DynamicLink.DynamicLinkStatement` specialized to the
`ixonAddrPair` codec (`codecTag = 1`, `pubInputs = pack32 inAddr`,
`pubOutputs = pack32 outAddr`, `expectedMultiStarkClaim = #[1, entryIdx] ++ pubInputs ++ pubOutputs`). -/
structure EvalAbiStatement where
  vkDigest : Blake3Addr
  entryIdx : UInt64
  codecTag : UInt64 := codecTagIxonAddrPair
  pubInputs : Array UInt64
  pubOutputs : Array UInt64
  deriving BEq, DecidableEq, Repr

/-- Canonical Multi-STARK public claim words `[1, entryIdx, pubInputs..., pubOutputs...]`
matching `Ix.DynamicLink.DynamicLinkStatement.expectedMultiStarkClaim`. -/
def EvalAbiStatement.expectedMultiStarkClaim (s : EvalAbiStatement) : Array UInt64 :=
  #[evalAbiCallChannel, s.entryIdx] ++ s.pubInputs ++ s.pubOutputs

/-- Construct the canonical `EvalAbiStatement` under `Codec.ixonAddrPair` (`codecTag = 1`). -/
def mkIxonAddrPairStatement (vkDigest : Blake3Addr) (entryIdx : UInt64)
    (inAddr outAddr : Blake3Addr) : EvalAbiStatement :=
  { vkDigest
    entryIdx
    codecTag := codecTagIxonAddrPair
    pubInputs := pack32 inAddr
    pubOutputs := pack32 outAddr }

/-- **Headline Bridge Theorem (`evalAbi_claim_format`)**:
The depth-free `ixonAddrPair` claim `[1, entryIdx, pack32(inAddr), pack32(outAddr)]`
has exact length 18, matches `EvalAbiStatement.expectedMultiStarkClaim` (mirroring
`Ix.DynamicLink.DynamicLinkStatement.expectedMultiStarkClaim`) under
`codecTag = 1` (`Ix.DynamicLink.CodecTag.ixonAddrPair`), places `pack32(inAddr)` at
indices `[2..10)` and `pack32(outAddr)` at indices `[10..18)`, bounds every packed
address word strictly below `2^32`, and casts word-for-word to `ixonAddrPairClaimFields F`
(matching `Blake3::pack_digest`). -/
theorem evalAbi_claim_format (F : Type) [Field F] (vkDigest : Blake3Addr)
    (entryIdx : UInt64) (inAddr outAddr : Blake3Addr) :
    let stmt := mkIxonAddrPairStatement vkDigest entryIdx inAddr outAddr
    let claim := ixonAddrPairClaim entryIdx inAddr outAddr
    claim.size = 18 ∧
    claim = stmt.expectedMultiStarkClaim ∧
    stmt.codecTag = 1 ∧
    claim[0]'(by simp [claim, ixonAddrPairClaim, pack32_size]) = 1 ∧
    claim[1]'(by simp [claim, ixonAddrPairClaim, pack32_size]) = entryIdx ∧
    claim.extract 2 10 = pack32 inAddr ∧
    claim.extract 10 18 = pack32 outAddr ∧
    (∀ i : Fin 8, (stmt.pubInputs[i.val]'(by simp [stmt, mkIxonAddrPairStatement, pack32_size])).toNat < 2 ^ 32) ∧
    (∀ i : Fin 8, (stmt.pubOutputs[i.val]'(by simp [stmt, mkIxonAddrPairStatement, pack32_size])).toNat < 2 ^ 32) ∧
    (ixonAddrPairClaimFields F entryIdx inAddr outAddr).length = 18 ∧
    claim.toList.map (fun w => (w.toNat : F)) =
      ixonAddrPairClaimFields F entryIdx inAddr outAddr := by
  dsimp only
  have hInSz : (pack32 inAddr).size = 8 := pack32_size inAddr
  have hOutSz : (pack32 outAddr).size = 8 := pack32_size outAddr
  have hSz : (ixonAddrPairClaim entryIdx inAddr outAddr).size = 18 := by
    simp [ixonAddrPairClaim, hInSz, hOutSz]
  refine ⟨hSz, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ixonAddrPairClaim, evalAbiCallChannel]
  · simp [ixonAddrPairClaim]
  · apply Array.ext
    · simp [ixonAddrPairClaim, hInSz]
    · intro i hi1 hi2
      have hi8 : i < 8 := by rw [hInSz] at hi2; exact hi2
      simp only [Array.getElem_extract, ixonAddrPairClaim, Array.getElem_append,
        Array.size_append, hInSz]
      have h1 : 2 + i < 2 + 8 := by omega
      have h2 : ¬ 2 + i < 2 := by omega
      simp [h1, h2]
  · apply Array.ext
    · simp [ixonAddrPairClaim, hInSz, hOutSz]
    · intro i hi1 hi2
      have hi8 : i < 8 := by rw [hOutSz] at hi2; exact hi2
      simp only [Array.getElem_extract, ixonAddrPairClaim, Array.getElem_append,
        Array.size_append, hInSz]
      have h1 : ¬ 10 + i < 2 + 8 := by omega
      have hsub : 10 + i - (2 + 8) = i := by omega
      simp [h1, hsub]
  · intro i; exact pack32_lt_u32 inAddr i
  · intro i; exact pack32_lt_u32 outAddr i
  · simp [ixonAddrPairClaimFields, pack32Fields_length]
  · simp only [ixonAddrPairClaim, ixonAddrPairClaimFields, Array.toList_append,
      List.map_append, List.map_cons, List.map_nil, pack32_map_toField]

/-! ## Section 2: Canonical Ixon Call-Shape & Output-Framing Specification -/

/-- Decompose a left-nested Ixon application spine `App(...App(hd, a₀)..., aₖ)`
into `(hd, [a₀, ..., aₖ])`. -/
def collectAppSpine : IxCC.Ixon.V3.Expr → IxCC.Ixon.V3.Expr × List IxCC.Ixon.V3.Expr
  | .app f a =>
    let (hd, args) := collectAppSpine f
    (hd, args ++ [a])
  | e => (e, [])

/-- Build a left-nested Ixon application spine `App(...App(hd, a₀)..., aₖ)`. -/
def mkAppSpine (hd : IxCC.Ixon.V3.Expr) (args : List IxCC.Ixon.V3.Expr) : IxCC.Ixon.V3.Expr :=
  args.foldl .app hd

theorem collectAppSpine_mkAppSpine_of_nonApp {hd : IxCC.Ixon.V3.Expr}
    (hNonApp : ∀ f a, hd ≠ .app f a) :
    ∀ args : List IxCC.Ixon.V3.Expr, collectAppSpine (mkAppSpine hd args) = (hd, args) := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    cases hd with
    | app f a => exact absurd rfl (hNonApp f a)
    | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _
    | lam _ _ | all _ _ | letE _ _ _ _ _ | share _ => rfl
  | append_singleton rest last ih =>
    simp only [mkAppSpine, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (let p := collectAppSpine (mkAppSpine hd rest); (p.1, p.2 ++ [last])) =
      (hd, rest ++ [last])
    rw [ih]

theorem collectAppSpine_mkAppSpine_ref (idx : UInt64) (lvls : Array UInt64)
    (args : List IxCC.Ixon.V3.Expr) :
    collectAppSpine (mkAppSpine (.ref idx lvls) args) = (.ref idx lvls, args) :=
  collectAppSpine_mkAppSpine_of_nonApp (fun _ _ h => by cases h) args

theorem mkAppSpine_ref_inj {idx : UInt64} {lvls : Array UInt64}
    {args₁ args₂ : List IxCC.Ixon.V3.Expr}
    (h : mkAppSpine (.ref idx lvls) args₁ = mkAppSpine (.ref idx lvls) args₂) :
    args₁ = args₂ := by
  have hc := congrArg collectAppSpine h
  rw [collectAppSpine_mkAppSpine_ref, collectAppSpine_mkAppSpine_ref] at hc
  exact (Prod.mk.inj hc).2

/-- Well-formed canonical Ixon call-shape of input constant `I`:
`kind == Definition`, `safety == Safe`, `nlvls == 0`, `refs[0] == targetAddr` (`A_F`),
and body `App(Ref(0), argExprs)`. -/
structure EvalCallShape (targetAddr : IxCC.Ixon.Address)
    (cIn : IxCC.Ixon.V3.Constant) (dIn : IxCC.Ixon.V3.Definition)
    (argExprs : List IxCC.Ixon.V3.Expr) : Prop where
  isDefnInfo : cIn.info = .defn dIn
  kindEq : dIn.kind = .defn
  safetyEq : dIn.safety = .safe
  nlvlsZero : dIn.lvls = 0
  ref0Eq : cIn.refs[0]? = some targetAddr
  bodyShape : dIn.value = mkAppSpine (.ref 0 #[]) argExprs

/-- Well-formed canonical Ixon output constant `O` paired with input definition `dIn`:
safe, universe-monomorphic definition with **identical erased type bytes to `I`**
(`exprBytes dOut.typ = exprBytes dIn.typ`) and canonical literal result body `resBody`. -/
structure EvalResultShape (dIn : IxCC.Ixon.V3.Definition)
    (cOut : IxCC.Ixon.V3.Constant) (dOut : IxCC.Ixon.V3.Definition)
    (resBody : IxCC.Ixon.V3.Expr) : Prop where
  isDefnInfo : cOut.info = .defn dOut
  kindEq : dOut.kind = .defn
  safetyEq : dOut.safety = .safe
  nlvlsZero : dOut.lvls = 0
  assertsEmpty : dOut.asserts = {}
  erasedTypeBytesEq : IxCC.Ixon.V3.exprBytes dOut.typ = IxCC.Ixon.V3.exprBytes dIn.typ
  bodyEq : dOut.value = resBody

/-- Canonical Ixon argument/value ABI codec for a target function `F : Arg → Res`:
decodes concrete argument values from an `App(Ref(0), argExprs)` call constant and
constructs the canonical output `Ixon.Constant` preserving `I`'s erased type bytes. -/
structure ValueCodec (Arg Res : Type) where
  decodeArgs : IxCC.Ixon.V3.Constant → List IxCC.Ixon.V3.Expr → Option Arg
  encodeResultExpr : Res → IxCC.Ixon.V3.Expr
  encodeOutput : IxCC.Ixon.V3.Definition → Res → IxCC.Ixon.V3.Constant
  encodeOutput_shape : ∀ dIn res,
    ∃ dOut, EvalResultShape dIn (encodeOutput dIn res) dOut (encodeResultExpr res)

/-- Concrete canonical `ValueCodec` for unboxed `Nat`-list inputs and `Nat` results
(matching `TypedClaim.typed_accepted_nat` / `CompiledCert.TypedCert.accepted_nat`). -/
def natValueCodec : ValueCodec (List Nat) Nat where
  decodeArgs _ argExprs := argExprs.mapM fun
    | .nat n => some n.toNat
    | _ => none
  encodeResultExpr n := .nat (UInt64.ofNat n)
  encodeOutput dIn n :=
    { info := .defn
        { kind := .defn
          safety := .safe
          asserts := {}
          lvls := 0
          typ := dIn.typ
          value := .nat (UInt64.ofNat n) }
      sharing := #[]
      refs := #[]
      univs := #[]
      binders := #[] }
  encodeOutput_shape dIn n :=
    ⟨{ kind := .defn
       safety := .safe
       asserts := {}
       lvls := 0
       typ := dIn.typ
       value := .nat (UInt64.ofNat n) },
     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Canonical pure semantic relation for a verified `(bytes_I, bytes_O)` Ixon pair:
1. `bytes_I` canonically decodes via `IxCC.Ixon.V3.decodeConstant` to `cIn`
   (so `constantBytes cIn = bytes_I`),
2. `cIn` satisfies `EvalCallShape targetAddr cIn dIn argExprs`,
3. `codec.decodeArgs cIn argExprs = some args`,
4. the target function relation `Rel args res` holds,
5. `cOut = codec.encodeOutput dIn res` satisfies `EvalResultShape dIn cOut dOut _`
   (with identical erased type bytes to `dIn.typ`), and
6. `bytes_O = IxCC.Ixon.V3.constantBytes cOut`. -/
def WellFormedEvalPair {Arg Res : Type} (targetAddr : IxCC.Ixon.Address)
    (codec : ValueCodec Arg Res) (Rel : Arg → Res → Prop)
    (bytesIn bytesOut : ByteArray) : Prop :=
  ∃ (dec : IxCC.Ixon.V3.DecodedConstant bytesIn) (dIn : IxCC.Ixon.V3.Definition)
    (argExprs : List IxCC.Ixon.V3.Expr) (args : Arg) (res : Res)
    (dOut : IxCC.Ixon.V3.Definition),
    IxCC.Ixon.V3.decodeConstant bytesIn = .ok dec ∧
    EvalCallShape targetAddr dec.value dIn argExprs ∧
    codec.decodeArgs dec.value argExprs = some args ∧
    Rel args res ∧
    EvalResultShape dIn (codec.encodeOutput dIn res) dOut (codec.encodeResultExpr res) ∧
    bytesOut = IxCC.Ixon.V3.constantBytes (codec.encodeOutput dIn res)

/-- Explicit pure-Lean BLAKE3 collision witness (zero cryptographic axioms). -/
def Blake3Collision (b₁ b₂ : ByteArray) : Prop :=
  b₁ ≠ b₂ ∧ Blake3Addr.blake3Pure b₁ = Blake3Addr.blake3Pure b₂

/-- Determinism of `WellFormedEvalPair`: for a deterministic relation `Rel` and fixed
canonical input bytes `bytesIn`, the output bytes `bytesOut` are uniquely determined. -/
theorem wellFormedEvalPair_unique_output {Arg Res : Type} {targetAddr : IxCC.Ixon.Address}
    {codec : ValueCodec Arg Res} {Rel : Arg → Res → Prop}
    (hDet : ∀ a r₁ r₂, Rel a r₁ → Rel a r₂ → r₁ = r₂)
    {bytesIn bytesOut₁ bytesOut₂ : ByteArray}
    (h₁ : WellFormedEvalPair targetAddr codec Rel bytesIn bytesOut₁)
    (h₂ : WellFormedEvalPair targetAddr codec Rel bytesIn bytesOut₂) :
    bytesOut₁ = bytesOut₂ := by
  obtain ⟨dec₁, dIn₁, argExprs₁, args₁, res₁, _, hDec₁, hCall₁, hArgs₁, hRel₁, _, rfl⟩ := h₁
  obtain ⟨dec₂, dIn₂, argExprs₂, args₂, res₂, _, hDec₂, hCall₂, hArgs₂, hRel₂, _, rfl⟩ := h₂
  rw [hDec₁, Except.ok.injEq] at hDec₂
  subst hDec₂
  have hdInEq : dIn₁ = dIn₂ := by
    have hInfo := hCall₁.isDefnInfo.symm.trans hCall₂.isDefnInfo
    injection hInfo
  subst hdInEq
  have hArgExprsEq : argExprs₁ = argExprs₂ :=
    mkAppSpine_ref_inj (hCall₁.bodyShape.symm.trans hCall₂.bodyShape)
  subst hArgExprsEq
  rw [hArgs₁, Option.some.injEq] at hArgs₂
  subst hArgs₂
  have hResEq : res₁ = res₂ := hDet args₁ res₁ res₂ hRel₁ hRel₂
  subst hResEq
  rfl

/-! ## Section 3: Formal Aiur Authenticated `ixonAddrPair` Wrapper (`Prog::main_eval`) -/

/-- Canonical 8 input parameter names for `Prog::main_eval(in0..in7 : Field) -> [Field; 8]`. -/
def inParamNames : List String :=
  ["in0", "in1", "in2", "in3", "in4", "in5", "in6", "in7"]

/-- Formal Aiur body of the canonical `ixonAddrPair` ABI wrapper:
1. Reads raw Ixon input constant bytes `bytes_I` from witness channel `(chKind, chIn)`.
2. Hashes `bytes_I` with `Blake3::hash` + `Blake3::pack_digest` and asserts word-for-word
   equality against the 8 public input words `[in0, ..., in7]`.
3. Reads canonical output constant bytes `bytes_O` from witness channel `(chKind, chOut)`.
4. Calls the inner ABI verifier/evaluator `checkFnName(bytes_I, bytes_O)` and asserts `= 1`.
5. Computes and returns `Blake3::pack_digest(Blake3::hash(bytes_O))` (`[Field; 8]`). -/
def evalAbiWrapperBody (chKind : WitnessChannelKind) (chIn chOut : Nat)
    (checkFnName : String) : Expr :=
  letE "_abi_in" (callE chKind.readerFn [litE chIn]) <|
  letE "_abi_h_in" (callE "Blake3::hash" [vE "_abi_in"]) <|
  letE "_abi_p_in" (callE "Blake3::pack_digest" [vE "_abi_h_in"]) <|
  seqE (.builtin (.assertEq (assertion "eval ABI input BLAKE3 digest mismatch"))
    [vE "_abi_p_in", .array (inParamNames.map vE)]) <|
  letE "_abi_out" (callE chKind.readerFn [litE chOut]) <|
  letE "_abi_ok" (callE checkFnName [vE "_abi_in", vE "_abi_out"]) <|
  seqE (.builtin (.assertEq (assertion "eval ABI inner checker rejected"))
    [vE "_abi_ok", litE 1]) <|
  letE "_abi_h_out" (callE "Blake3::hash" [vE "_abi_out"]) <|
  callE "Blake3::pack_digest" [vE "_abi_h_out"]

/-- Complete Formal Aiur `Lower.Fn` wrapper `Prog::main_eval(in0..in7 : Field) -> [Field; 8]`. -/
def evalAbiWrapperFn (checkFnName : String) (wrapperName : String := "main_eval")
    (chKind : WitnessChannelKind := .stark) (chIn : Nat := 0) (chOut : Nat := 1) : Fn :=
  { name := wrapperName
    params := inParamNames.map (·, .field)
    result := .array .field 8
    isInline := false
    body := evalAbiWrapperBody chKind chIn chOut checkFnName }

/-- `evalAbiWrapperBody` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem isPlainExpr_evalAbiWrapperBody (chKind : WitnessChannelKind) (chIn chOut : Nat)
    (checkFnName : String) :
    isPlainExpr (evalAbiWrapperBody chKind chIn chOut checkFnName) = true := by
  cases chKind <;> simp [evalAbiWrapperBody, letE, callE, vE, seqE, litE, inParamNames, WitnessChannelKind.readerFn, isPlainExpr, isPlainList]

section WrapperOperational

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem pack32Fields_expand (a : Blake3Addr) :
    (pack32Fields F a).map (Aiur.Value.field : F → SourceValue F) =
      [.field ((pack32CV a)[0].toNat : F),
       .field ((pack32CV a)[1].toNat : F),
       .field ((pack32CV a)[2].toNat : F),
       .field ((pack32CV a)[3].toNat : F),
       .field ((pack32CV a)[4].toNat : F),
       .field ((pack32CV a)[5].toNat : F),
       .field ((pack32CV a)[6].toNat : F),
       .field ((pack32CV a)[7].toNat : F)] := by
  have hlen : ((pack32Fields F a).map (Aiur.Value.field : F → SourceValue F)).length = 8 := by
    simp [pack32Fields_length]
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 _
    have hi8 : i < 8 := by simp [hlen] at h1; exact h1
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [pack32Fields, Aiur.Library.Blake3.packDigest]

omit [DecidableEq F] in
private theorem packDigest_eq_of_tuple_field_eq {cv₁ cv₂ : Blake3.Pure.CV}
    (h : (.tuple ((Aiur.Library.Blake3.packDigest F cv₁).toList.map .field) : SourceValue F) =
         .tuple ((Aiur.Library.Blake3.packDigest F cv₂).toList.map .field)) :
    Aiur.Library.Blake3.packDigest F cv₁ = Aiur.Library.Blake3.packDigest F cv₂ := by
  have hl := Value.tuple.inj h
  apply Vector.ext
  intro i hi
  have hget := congrArg (fun l : List (SourceValue F) => l[i]?) hl
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem (by simp; omega : i < (Aiur.Library.Blake3.packDigest F cv₁).toList.length),
    List.getElem?_eq_getElem (by simp; omega : i < (Aiur.Library.Blake3.packDigest F cv₂).toList.length),
    Option.map_some, Option.some.injEq, Value.field.injEq] at hget
  simpa using hget

/-- **Operational Backward Inversion of `evalAbiWrapperBody`**:
Over ANY `[Field F] [DecidableEq F]` satisfying `U32.Compatible F`, with checked
`StarkIO`/`KzgIO` ingress worlds and `Blake3Contracts`, ANY accepting derivation of
`wrapperEntry` on public input `pack32Fields F inAddr` guarantees:
1. Finite checked witness byte lists `bsIn, bsOut : List UInt8` (`isValidByteList`),
2. `Aiur.Library.Blake3.hashModel bsIn = pack32CV inAddr` (so for native inputs,
   `Address.blake3Pure ⟨bsIn.toArray⟩ = inAddr`),
3. An accepting derivation `EvalFn world checkFnName [ptrIn, ptrOut] hMid (.field 1) hCheck`,
4. Public return value `r = .tuple ((pack32Fields F outAddr).map .field)` where
   `outAddr = digestToAddress (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bsOut))`
   (so for native inputs, `Address.blake3Pure ⟨bsOut.toArray⟩ = outAddr`). -/
theorem evalAbiWrapper_eval_inv
    {world : World F} (hc : U32.Compatible F)
    (hsio : StarkIOWorld world) (hkio : KzgIOWorld world)
    (hblake3 : Blake3Contracts world)
    {wrapperEntry checkFnName : String}
    {chKind : WitnessChannelKind} {chIn chOut : Nat}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hwrap : WorldHasFn world wrapperEntry inParamNames
      (qualifyExprF F (evalAbiWrapperBody chKind chIn chOut checkFnName)))
    {inAddr : Blake3Addr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world wrapperEntry ((pack32Fields F inAddr).map .field) h r h') :
    ∃ (bsIn bsOut : List UInt8) (ptrIn ptrOut : SourceValue F)
      (hMid hCheck : Heap F) (outAddr : Blake3Addr),
      Heap.Extends h hMid ∧
      Heap.Extends hMid hCheck ∧
      Heap.Extends hCheck h' ∧
      isValidByteList (bsIn.map UInt8.toNat) ∧
      isValidByteList (bsOut.map UInt8.toNat) ∧
      ByteStreamRel hMid bsIn ptrIn ∧
      ByteStreamRel hMid bsOut ptrOut ∧
      Aiur.Library.Blake3.hashModel bsIn = pack32CV inAddr ∧
      (Blake3.Pure.NativeInput bsIn → Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr) ∧
      EvalFn world checkFnName [ptrIn, ptrOut] hMid (.field 1) hCheck ∧
      outAddr = digestToAddress (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bsOut)) ∧
      (Blake3.Pure.NativeInput bsOut → Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr) ∧
      r = .tuple ((pack32Fields F outAddr).map .field) := by
  have hplain : isPlainExpr
      (qualifyExprF F (evalAbiWrapperBody chKind chIn chOut checkFnName)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    exact isPlainExpr_evalAbiWrapperBody chKind chIn chOut checkFnName
  obtain ⟨_, body⟩ := evalFn_plain_inv hwrap hplain ev
  have hqChk : qualifyName checkFnName = checkFnName := by
    simp [qualifyName, hchkQual]
  have hqBHash : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  have hqBPack : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  rw [pack32Fields_expand] at body
  simp only [evalAbiWrapperBody, inParamNames, letE, seqE, callE, vE, litE,
    qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, qualifyName_readerFn, hqChk, hqBHash, hqBPack,
    List.zip_cons_cons, List.zip_nil_right, Nat.cast_one] at body
  -- Step 1: read input stream `_abi_in`
  obtain ⟨ptrIn, h1, evReadInCall, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, evChIn, evReadIn⟩ := evalExpr_call1_inv evReadInCall
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evChIn
  obtain ⟨ext01, bsIn, hInRel1, hInValid⟩ := witness_stream_exists hsio hkio chKind evReadIn
  -- Step 2: hash input stream `_abi_h_in = Blake3::hash(_abi_in)`
  obtain ⟨vHIn, h2, evHashInCall, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vInArg, _, evInVar, evHashIn⟩ := evalExpr_call1_inv evHashInCall
  obtain ⟨hlIn, rfl⟩ := evalExpr_var_inv evInVar
  simp at hlIn; subst hlIn
  obtain ⟨ext12, rfl⟩ := hblake3.hash hInRel1 evHashIn
  -- Step 3: pack input digest `_abi_p_in = Blake3::pack_digest(_abi_h_in)`
  obtain ⟨vPIn, h3, evPackInCall, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vHInArg, _, evHInVar, evPackIn⟩ := evalExpr_call1_inv evPackInCall
  obtain ⟨hlHIn, rfl⟩ := evalExpr_var_inv evHInVar
  simp at hlHIn; subst hlHIn
  obtain ⟨rfl, rfl⟩ := hblake3.pack_digest evPackIn
  -- Step 4: assert `_abi_p_in == [in0, ..., in7]`
  obtain ⟨_, _, evAssIn, k4⟩ := evalExpr_let_wildcard_inv k3
  obtain ⟨vL, vR, _, evL, evR, hEqIn, _⟩ := evalExpr_assertEq_inv evAssIn
  obtain ⟨hlPIn, rfl⟩ := evalExpr_var_inv evL
  simp at hlPIn; subst hlPIn
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, _, _, _, _, _, _, _,
    ea0, ea1, ea2, ea3, ea4, ea5, ea6, ea7, rfl⟩ := evalExpr_array8_inv evR
  obtain ⟨h0, rfl⟩ := evalExpr_var_inv ea0; simp at h0; subst h0
  obtain ⟨h1', rfl⟩ := evalExpr_var_inv ea1; simp at h1'; subst h1'
  obtain ⟨h2', rfl⟩ := evalExpr_var_inv ea2; simp at h2'; subst h2'
  obtain ⟨h3', rfl⟩ := evalExpr_var_inv ea3; simp at h3'; subst h3'
  obtain ⟨h4', rfl⟩ := evalExpr_var_inv ea4; simp at h4'; subst h4'
  obtain ⟨h5', rfl⟩ := evalExpr_var_inv ea5; simp at h5'; subst h5'
  obtain ⟨h6', rfl⟩ := evalExpr_var_inv ea6; simp at h6'; subst h6'
  obtain ⟨h7', rfl⟩ := evalExpr_var_inv ea7; simp at h7'; subst h7'
  have hRHS :
      ([.field ((pack32CV inAddr)[0].toNat : F),
        .field ((pack32CV inAddr)[1].toNat : F),
        .field ((pack32CV inAddr)[2].toNat : F),
        .field ((pack32CV inAddr)[3].toNat : F),
        .field ((pack32CV inAddr)[4].toNat : F),
        .field ((pack32CV inAddr)[5].toNat : F),
        .field ((pack32CV inAddr)[6].toNat : F),
        .field ((pack32CV inAddr)[7].toNat : F)] : List (SourceValue F)) =
      (Aiur.Library.Blake3.packDigest F (pack32CV inAddr)).toList.map .field := by
    simpa [pack32Fields] using (pack32Fields_expand (F := F) inAddr).symm
  rw [hRHS] at hEqIn
  have hModelIn : Aiur.Library.Blake3.hashModel bsIn = pack32CV inAddr :=
    Aiur.Library.Blake3.pack_digest_inj hc (packDigest_eq_of_tuple_field_eq hEqIn)
  have hNativeIn :
      Blake3.Pure.NativeInput bsIn → Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr := by
    intro hNat
    rw [blake3Pure_ofList, ← Aiur.Library.Blake3.hash_model_spec bsIn hNat,
      hModelIn, cvBytes_pack32CV]
  -- Step 5: read output stream `_abi_out`
  obtain ⟨ptrOut, h4, evReadOutCall, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨_, _, evChOut, evReadOut⟩ := evalExpr_call1_inv evReadOutCall
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evChOut
  obtain ⟨ext24, bsOut, hOutRel4, hOutValid⟩ := witness_stream_exists hsio hkio chKind evReadOut
  have hInRel4 : ByteStreamRel h4 bsIn ptrIn := hInRel1.mono (ext12.trans ext24)
  -- Step 6: invoke inner ABI checker `_abi_ok = checkFnName(_abi_in, _abi_out)` & assert `== 1`
  obtain ⟨vOk, h5, evChkCall, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨vArgIn, vArgOut, _, _, evArgIn, evArgOut, evChk⟩ := evalExpr_call2_inv evChkCall
  obtain ⟨hlAIn, rfl⟩ := evalExpr_var_inv evArgIn; simp at hlAIn; subst hlAIn
  obtain ⟨hlAOut, rfl⟩ := evalExpr_var_inv evArgOut; simp at hlAOut; subst hlAOut
  obtain ⟨dChk, evChkN⟩ := Backward.EvalFnN.ofEvalFn evChk
  have ext45 := evChkN.heap_extends
  obtain ⟨_, _, evAssOk, k7⟩ := evalExpr_let_wildcard_inv k6
  obtain ⟨vOkL, vOkR, _, evOkL, evOkR, hEqOk, _⟩ := evalExpr_assertEq_inv evAssOk
  obtain ⟨hlOk, rfl⟩ := evalExpr_var_inv evOkL; simp at hlOk; subst hlOk
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evOkR
  subst hEqOk
  -- Step 7: hash output stream `_abi_h_out = Blake3::hash(_abi_out)` and pack output digest
  obtain ⟨vHOut, h6, evHashOutCall, k8⟩ := evalExpr_let_bind_inv k7
  obtain ⟨vOutArg, _, evOutVar, evHashOut⟩ := evalExpr_call1_inv evHashOutCall
  obtain ⟨hlOut, rfl⟩ := evalExpr_var_inv evOutVar; simp at hlOut; subst hlOut
  have hOutRel5 := hOutRel4.mono ext45
  obtain ⟨ext56, rfl⟩ := hblake3.hash hOutRel5 evHashOut
  obtain ⟨vHOutArg, _, evHOutVar, evPackOut⟩ := evalExpr_call1_inv k8
  obtain ⟨hlHOut, rfl⟩ := evalExpr_var_inv evHOutVar; simp at hlHOut; subst hlHOut
  obtain ⟨rfl, rfl⟩ := hblake3.pack_digest evPackOut
  let outAddr : Blake3Addr :=
    digestToAddress (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bsOut))
  have hNativeOut :
      Blake3.Pure.NativeInput bsOut → Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr := by
    intro hNat
    rw [blake3Pure_ofList, ← Aiur.Library.Blake3.hash_model_spec bsOut hNat]
  refine ⟨bsIn, bsOut, ptrIn, ptrOut, _, _, outAddr,
    ext01.trans (ext12.trans ext24), ext45, ext56,
    hInValid, hOutValid, hInRel4, hOutRel4, hModelIn, hNativeIn, evChk, rfl, hNativeOut, ?_⟩
  rw [pack32Fields_eq_packDigest]

end WrapperOperational

/-! ## Section 4: Goldilocks Circuit Acceptance & Certified Bridge Soundness Theorems -/

private theorem represents_fieldList {F : Type} [Field F] {rom : Aiur.ROM F} {heap : Heap F} :
    ∀ {vs : List (SourceValue F)} {ys : List F},
      List.Forall₂ (Aiur.Represents rom heap) vs (ys.map Aiur.Value.field) →
      vs = ys.map Aiur.Value.field
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | cons hhd htl =>
      cases hhd
      simp [represents_fieldList htl]

private theorem represents_tuple_fieldList {F : Type} [Field F] {rom : Aiur.ROM F}
    {heap : Heap F} {v : SourceValue F} {ys : List F}
    (hrep : Aiur.Represents rom heap v (.tuple (ys.map Aiur.Value.field))) :
    v = .tuple (ys.map Aiur.Value.field) := by
  cases hrep with
  | tuple hfor => rw [represents_fieldList hfor]

/-- **Accepted Goldilocks `ixonAddrPair` wrapper claim**:
for a prepared Goldilocks `Aiur.Modules.Program G`, certified compiled/physical/depth/grouped
circuits accept weighted rows (`≤ 2^39`) for `wrapperEntry` on depth-free public input
`pack32Fields G inAddr` with public output `pack32Fields G outAddr` (an exact 18-word
`ixonAddrPair` claim `[1, entry_idx, in_u32[0..7], out_u32[0..7]]`). -/
def EvalAbiAccepted {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (wrapperEntry : String) (inAddr outAddr : Blake3Addr) : Prop :=
  ∃ (id : String → Except String Nat)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (dcfg : Aiur.Optimized.Depth.Config)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (external : String)
    (entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances)
    (rom : Aiur.WidthROM G)
    (wires : List (Aiur.WireValue G)) (output : Aiur.WireValue G)
    (root : Aiur.Circuit.Message G)
    (rows : List (Aiur.Circuit.WeightedRow G)),
    Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg ∧
    dcfg.bits ≤ 24 ∧
    plan.WellFormedActivation ∧
    prepared.find? external = some entry ∧
    entry.resolved.name = wrapperEntry ∧
    rom.Valid ∧
    Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
    Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨entry.resolved.name, wires, output⟩ ∧
    root.channel ∉ dcfg.names ∧
    rows.length ≤ 2 ^ 39 ∧
    plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () ∧
    Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ((pack32Fields G inAddr).map Aiur.Value.field)) ∧
    output.decode compiled.specialized.program.enums =
      some (.tuple ((pack32Fields G outAddr).map Aiur.Value.field))

/-- Extract an operational `EvalFn` derivation from an accepted Goldilocks `ixonAddrPair`
circuit run via `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_goldilocks`. -/
theorem evalAbiAccepted_evalFn {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {wrapperEntry : String} {inAddr outAddr : Blake3Addr}
    (acc : EvalAbiAccepted prepared wrapperEntry inAddr outAddr) :
    ∃ h' : Heap G,
      EvalFn prepared.environment.source.world wrapperEntry
        ((pack32Fields G inAddr).map .field) []
        (.tuple ((pack32Fields G outAddr).map .field)) h' := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound, checked,
    arguments, decoded⟩ := acc
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits
      plan activated selected valid signed rooted outside bound checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  have hval := represents_tuple_fieldList hrep
  subst hval
  exact ⟨heap, hevalFn⟩

/-- Inner compiled ABI checker soundness contract: whenever `checkFnName` accepts two
checked `Bytes::Stream` witnesses `(bsIn, bsOut)` on heap `hMid`, both streams satisfy
`Blake3.Pure.NativeInput` (`< 2^64` bytes) and `WellFormedEvalPair targetAddr codec Rel`. -/
def InnerEvalAbiSound {F : Type} [Field F] [DecidableEq F] {Arg Res : Type}
    (world : World F) (checkFnName : String) (targetAddr : IxCC.Ixon.Address)
    (codec : ValueCodec Arg Res) (Rel : Arg → Res → Prop) : Prop :=
  ∀ (bsIn bsOut : List UInt8) (ptrIn ptrOut : SourceValue F) (hMid hCheck : Heap F),
    ByteStreamRel hMid bsIn ptrIn →
    ByteStreamRel hMid bsOut ptrOut →
    SourceSemantics.EvalFn world checkFnName [ptrIn, ptrOut] hMid (.field 1) hCheck →
    Blake3.Pure.NativeInput bsIn ∧
    Blake3.Pure.NativeInput bsOut ∧
    WellFormedEvalPair targetAddr codec Rel ⟨bsIn.toArray⟩ ⟨bsOut.toArray⟩

/-- Witness streams read by an accepting evaluation of the `ixonAddrPair` wrapper on
`(inAddr, outAddr)`: the wrapper read `bsIn` and `bsOut` from its witness channels, hashed
`bsIn` to `inAddr` and `bsOut` to `outAddr` (for streams of native BLAKE3 length), and the inner
checker `checkFnName` returned `1` on pointers to the two streams. -/
def EvalAbiWitnessStreams {F : Type} [Field F] [DecidableEq F]
    (world : World F) (checkFnName : String) (inAddr outAddr : Blake3Addr)
    (bsIn bsOut : List UInt8) : Prop :=
  ∃ (ptrIn ptrOut : SourceValue F) (hMid hCheck : Heap F),
    ByteStreamRel hMid bsIn ptrIn ∧
    ByteStreamRel hMid bsOut ptrOut ∧
    (Blake3.Pure.NativeInput bsIn → Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr) ∧
    (Blake3.Pure.NativeInput bsOut → Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr) ∧
    SourceSemantics.EvalFn world checkFnName [ptrIn, ptrOut] hMid (.field 1) hCheck

/-- An accepted Goldilocks `ixonAddrPair` wrapper run on `(inAddr, outAddr)` read witness
streams `(bsIn, bsOut)` satisfying `EvalAbiWitnessStreams`. -/
theorem evalAbiAccepted_witnessStreams
    {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    (hblake3Chk : checkBlake3World prepared.environment.source = true)
    {wrapperEntry checkFnName : String}
    {chKind : WitnessChannelKind} {chIn chOut : Nat}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hwrap : WorldHasFn prepared.environment.source.world wrapperEntry inParamNames
      (qualifyExprF G (evalAbiWrapperBody chKind chIn chOut checkFnName)))
    {inAddr outAddr : Blake3Addr}
    (acc : EvalAbiAccepted prepared wrapperEntry inAddr outAddr) :
    ∃ bsIn bsOut : List UInt8,
      EvalAbiWitnessStreams prepared.environment.source.world checkFnName inAddr outAddr
        bsIn bsOut := by
  obtain ⟨h', evWrap⟩ := evalAbiAccepted_evalFn acc
  have hB3 := Blake3Contracts.ofCheckGoldilocks hblake3Chk
  obtain ⟨bsIn, bsOut, ptrIn, ptrOut, hMid, hCheck, outAddr', _, _, _, _, _,
    hInRel, hOutRel, _, hNativeIn, evChk, _, hNativeOut, hRetEq⟩ :=
    evalAbiWrapper_eval_inv Aiur.Library.U32.Goldilocks.compatible hsio hkio hB3
      hchkQual hwrap evWrap
  have hOutAddrEq : outAddr = outAddr' := by
    apply pack32Fields_inj Aiur.Library.U32.Goldilocks.compatible
    have hT := Value.tuple.inj hRetEq
    apply List.ext_getElem
    · simp [pack32Fields_length]
    · intro i hi1 _
      have hget := congrArg (fun l : List (SourceValue G) => l[i]?) hT
      have hlen1 : i < (pack32Fields G outAddr).length := hi1
      have hlen2 : i < (pack32Fields G outAddr').length := by
        simpa [pack32Fields_length] using hi1
      simp only [List.getElem?_map,
        List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
        Option.map_some, Option.some.injEq, Value.field.injEq] at hget
      exact hget
  subst hOutAddrEq
  exact ⟨bsIn, bsOut, ptrIn, ptrOut, hMid, hCheck, hInRel, hOutRel, hNativeIn, hNativeOut, evChk⟩

/-- Per-run `EvalAbi` soundness: for witness streams `(bsIn, bsOut)` read by an accepting
wrapper evaluation on `(inAddr, outAddr)` and ANY committed input constant `bytesInRef` with
`blake3Pure bytesInRef = inAddr`, the streams hash to `(inAddr, outAddr)`, and either the
stream `bsIn` and `bytesInRef` are a BLAKE3 collision, OR
`WellFormedEvalPair targetAddr codec Rel bytesInRef bsOut` holds. -/
theorem evalAbiWitnessStreams_sound {F : Type} [Field F] [DecidableEq F] {Arg Res : Type}
    {world : World F} {checkFnName : String}
    {targetAddr : IxCC.Ixon.Address} {codec : ValueCodec Arg Res} {Rel : Arg → Res → Prop}
    (hInner : InnerEvalAbiSound world checkFnName targetAddr codec Rel)
    {inAddr outAddr : Blake3Addr} {bsIn bsOut : List UInt8}
    (hw : EvalAbiWitnessStreams world checkFnName inAddr outAddr bsIn bsOut)
    {bytesInRef : ByteArray}
    (hRefAddr : Blake3Addr.blake3Pure bytesInRef = inAddr) :
    Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr ∧
    Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr ∧
    (Blake3Collision ⟨bsIn.toArray⟩ bytesInRef ∨
      WellFormedEvalPair targetAddr codec Rel bytesInRef ⟨bsOut.toArray⟩) := by
  obtain ⟨ptrIn, ptrOut, hMid, hCheck, hInRel, hOutRel, hNativeIn, hNativeOut, evChk⟩ := hw
  obtain ⟨hNatIn, hNatOut, hWF⟩ := hInner bsIn bsOut ptrIn ptrOut hMid hCheck hInRel hOutRel evChk
  have hInHash : Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr := hNativeIn hNatIn
  refine ⟨hInHash, hNativeOut hNatOut, ?_⟩
  by_cases hEq : (⟨bsIn.toArray⟩ : ByteArray) = bytesInRef
  · exact Or.inr (hEq ▸ hWF)
  · exact Or.inl ⟨hEq, hInHash.trans hRefAddr.symm⟩

/-- **Headline Bridge Theorem (`evalAbi_sound`)**:
If an authenticated Goldilocks `ixonAddrPair` wrapper accepts `(inAddr, outAddr)` under
checked `StarkIO` / `KzgIO` ingress, `checkBlake3World`, and inner compiled circuit
soundness `InnerEvalAbiSound`, then the run read witness streams `(bsIn, bsOut)`
(`EvalAbiWitnessStreams`) with `blake3Pure bsIn = inAddr` and `blake3Pure bsOut = outAddr`
such that, for ANY committed input constant `bytesInRef` with `blake3Pure bytesInRef = inAddr`,
either the read stream `bsIn` and `bytesInRef` are a BLAKE3 collision, OR:
- `bytesInRef` canonically decodes to a well-formed `App(Ref A_F, argExprs)` definition
  (`kind = .defn`, `safety = .safe`, `lvls = 0`, `refs[0] = targetAddr`),
- `codec.decodeArgs` yields `args`,
- `Rel args res` holds (target function execution `F(args) = res`), and
- `bsOut` is the canonical output constant encoding `res` with identical erased type
  bytes to `bytesInRef` and `blake3Pure bsOut = outAddr`.
`evalAbiWitnessStreams_sound` states the same conclusion for every pair of streams the
wrapper accepts. -/
theorem evalAbi_sound {Arg Res : Type}
    {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    (hblake3Chk : checkBlake3World prepared.environment.source = true)
    {wrapperEntry checkFnName : String}
    {chKind : WitnessChannelKind} {chIn chOut : Nat}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hwrap : WorldHasFn prepared.environment.source.world wrapperEntry inParamNames
      (qualifyExprF G (evalAbiWrapperBody chKind chIn chOut checkFnName)))
    {targetAddr : IxCC.Ixon.Address} {codec : ValueCodec Arg Res} {Rel : Arg → Res → Prop}
    (hInner : InnerEvalAbiSound prepared.environment.source.world checkFnName targetAddr codec Rel)
    {inAddr outAddr : Blake3Addr}
    (acc : EvalAbiAccepted prepared wrapperEntry inAddr outAddr)
    {bytesInRef : ByteArray}
    (hRefAddr : Blake3Addr.blake3Pure bytesInRef = inAddr) :
    ∃ bsIn bsOut : List UInt8,
      EvalAbiWitnessStreams prepared.environment.source.world checkFnName inAddr outAddr
        bsIn bsOut ∧
      Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr ∧
      Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr ∧
      (Blake3Collision ⟨bsIn.toArray⟩ bytesInRef ∨
        WellFormedEvalPair targetAddr codec Rel bytesInRef ⟨bsOut.toArray⟩) := by
  obtain ⟨bsIn, bsOut, hw⟩ :=
    evalAbiAccepted_witnessStreams hsio hkio hblake3Chk hchkQual hwrap acc
  exact ⟨bsIn, bsOut, hw, evalAbiWitnessStreams_sound hInner hw hRefAddr⟩

/-- Certified `SrcEval` natural-number evaluation relation backed by `CompiledCert.TypedCert`
and `TypedClaim.typed_accepted_nat` (zero escape disjunct via `Progress.checkShape`). -/
def SrcEvalNatRel (f : Recheck.FrontFir) (exportIdx : Nat) (args : List Nat) (res : Nat) : Prop :=
  ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (exportIdx, args) k = .ok v ∧
    Sem.Lang.obs (S := CheckedProgram) v = some (.nat res)

/-- **Certified `TypedCert` / `TypedClaim` Composition (`evalAbi_sound_typedCert`)**:
Specializes `evalAbi_sound` directly to an inner compiled target certified by
`CompiledCert.TypedCert` (`TypedLower.lowerProgram`, `TypedWorld.checkTypedWorld`,
`Physical.Prepared.checkDepthPlan`, `Recheck.runFir`, and `Progress.checkShape`).
Whenever the inner checker checks the `Ixon` call/result framing and invokes a
`TypedCert`-accepted Goldilocks run of `Prog::main<exportIdx>`, any accepted `ixonAddrPair`
wrapper proof certifies `SrcEvalNatRel f exportIdx args res` on the decoded input
(barring a BLAKE3 collision). -/
theorem evalAbi_sound_typedCert
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {innerProg : Aiur.Modules.Program G}
    {innerPrepared : Aiur.Modules.Prepared innerProg} {exportIdx : Nat} {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) innerPrepared exportIdx)
    (hexp : f.fir.exports[exportIdx]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[exportIdx]? = some retR)
    (hfn : retR.isFieldNat = true)
    {shapes : SrcShape.Cert}
    {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    (hblake3Chk : checkBlake3World prepared.environment.source = true)
    {wrapperEntry checkFnName : String}
    {chKind : WitnessChannelKind} {chIn chOut : Nat}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hwrap : WorldHasFn prepared.environment.source.world wrapperEntry inParamNames
      (qualifyExprF G (evalAbiWrapperBody chKind chIn chOut checkFnName)))
    {targetAddr : IxCC.Ixon.Address}
    (hInnerTyped : ∀ (bsIn bsOut : List UInt8) (ptrIn ptrOut : SourceValue G)
      (hMid hCheck : Heap G),
      ByteStreamRel hMid bsIn ptrIn →
      ByteStreamRel hMid bsOut ptrOut →
      EvalFn prepared.environment.source.world checkFnName [ptrIn, ptrOut] hMid (.field 1) hCheck →
      Blake3.Pure.NativeInput bsIn ∧
      Blake3.Pure.NativeInput bsOut ∧
      ∃ (dec : IxCC.Ixon.V3.DecodedConstant ⟨bsIn.toArray⟩)
        (dIn : IxCC.Ixon.V3.Definition) (argExprs : List IxCC.Ixon.V3.Expr)
        (as : List G) (y : G) (dOut : IxCC.Ixon.V3.Definition),
        IxCC.Ixon.V3.decodeConstant ⟨bsIn.toArray⟩ = .ok dec ∧
        EvalCallShape targetAddr dec.value dIn argExprs ∧
        natValueCodec.decodeArgs dec.value argExprs = some (as.map ZMod.val) ∧
        Claim.Accepted innerPrepared exportIdx (as.map Aiur.Value.field) (.field y) ∧
        f.Covered c (exportIdx, as.map ZMod.val) ∧
        Progress.checkShape f.src shapes exportIdx as.length = true ∧
        EvalResultShape dIn (natValueCodec.encodeOutput dIn y.val) dOut
          (natValueCodec.encodeResultExpr y.val) ∧
        (⟨bsOut.toArray⟩ : ByteArray) =
          IxCC.Ixon.V3.constantBytes (natValueCodec.encodeOutput dIn y.val))
    {inAddr outAddr : Blake3Addr}
    (acc : EvalAbiAccepted prepared wrapperEntry inAddr outAddr)
    {bytesInRef : ByteArray}
    (hRefAddr : Blake3Addr.blake3Pure bytesInRef = inAddr) :
    ∃ bsIn bsOut : List UInt8,
      EvalAbiWitnessStreams prepared.environment.source.world checkFnName inAddr outAddr
        bsIn bsOut ∧
      Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr ∧
      Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr ∧
      (Blake3Collision ⟨bsIn.toArray⟩ bytesInRef ∨
        WellFormedEvalPair targetAddr natValueCodec (SrcEvalNatRel f exportIdx)
          bytesInRef ⟨bsOut.toArray⟩) := by
  refine evalAbi_sound hsio hkio hblake3Chk hchkQual hwrap ?_ acc hRefAddr
  intro bsIn bsOut ptrIn ptrOut hMid hCheck hInRel hOutRel evChk
  obtain ⟨hNatIn, hNatOut, dec, dIn, argExprs, as, y, dOut,
    hDec, hCall, hArgs, hInnerAcc, hCov, hShape, hOutShape, hOutBytes⟩ :=
    hInnerTyped bsIn bsOut ptrIn ptrOut hMid hCheck hInRel hOutRel evChk
  have hSrc : SrcEvalNatRel f exportIdx (as.map ZMod.val) y.val :=
    TypedClaim.typed_accepted_nat hf cert.natCoreOk cert.lowered innerPrepared cert.worldOk
      hexp hret hfn hInnerAcc hCov hShape
  exact ⟨hNatIn, hNatOut, dec, dIn, argExprs, as.map ZMod.val, y.val, dOut,
    hDec, hCall, hArgs, hSrc, hOutShape, hOutBytes⟩

/-- **Bundled Certified `EvalAbi` + `TypedCert` Circuit Certificate (`TypedEvalAbiCert`):**
Packages all compile-time certificates of an authenticated Goldilocks `ixonAddrPair` wrapper
around a `CompiledCert.TypedCert`-certified `IxCC → Aiur` target circuit for Ixon constant
`targetAddr`:
- `Recheck.runFir` front-half acceptance, `CompiledCert.TypedCert`, field-`Nat` export, and
  `Progress.checkShape` certificate (`shapes`),
- Authenticated `evalAbiWrapperBody` (`StarkIOWorld`, `KzgIOWorld`, `checkBlake3World`), and
- Inner `Ixon` call/result framing + `TypedCert` acceptance contract (`hInnerTyped`). -/
structure TypedEvalAbiCert (targetAddr : IxCC.Ixon.Address) where
  cfg : Recheck.Config
  P : Src.Program
  c : Recheck.Cert
  f : Recheck.FrontFir
  hf : Recheck.runFir cfg P c = .ok f
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : TypedLower.LoweredProgram
  innerProg : Aiur.Modules.Program G
  innerPrepared : Aiur.Modules.Prepared innerProg
  exportIdx : Nat
  g : Fir.FunId
  cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
    (sched := sched) (lp := lp) innerPrepared exportIdx
  hexp : f.fir.exports[exportIdx]? = some g
  retR : TypedRep.Rep
  hret : lp.exportReps[exportIdx]? = some retR
  hfn : retR.isFieldNat = true
  shapes : SrcShape.Cert
  moduleProg : Aiur.Modules.Program G
  prepared : Aiur.Modules.Prepared moduleProg
  hsio : StarkIOWorld prepared.environment.source.world
  hkio : KzgIOWorld prepared.environment.source.world
  hblake3Chk : checkBlake3World prepared.environment.source = true
  wrapperEntry : String
  checkFnName : String
  chKind : WitnessChannelKind
  chIn : Nat
  chOut : Nat
  hchkQual : hasDoubleColon checkFnName.toList = true
  hwrap : WorldHasFn prepared.environment.source.world wrapperEntry inParamNames
    (qualifyExprF G (evalAbiWrapperBody chKind chIn chOut checkFnName))
  hInnerTyped : ∀ (bsIn bsOut : List UInt8) (ptrIn ptrOut : SourceValue G)
    (hMid hCheck : Heap G),
    ByteStreamRel hMid bsIn ptrIn →
    ByteStreamRel hMid bsOut ptrOut →
    EvalFn prepared.environment.source.world checkFnName [ptrIn, ptrOut] hMid (.field 1) hCheck →
    Blake3.Pure.NativeInput bsIn ∧
    Blake3.Pure.NativeInput bsOut ∧
    ∃ (dec : IxCC.Ixon.V3.DecodedConstant ⟨bsIn.toArray⟩)
      (dIn : IxCC.Ixon.V3.Definition) (argExprs : List IxCC.Ixon.V3.Expr)
      (as : List G) (y : G) (dOut : IxCC.Ixon.V3.Definition),
      IxCC.Ixon.V3.decodeConstant ⟨bsIn.toArray⟩ = .ok dec ∧
      EvalCallShape targetAddr dec.value dIn argExprs ∧
      natValueCodec.decodeArgs dec.value argExprs = some (as.map ZMod.val) ∧
      Claim.Accepted innerPrepared exportIdx (as.map Aiur.Value.field) (.field y) ∧
      f.Covered c (exportIdx, as.map ZMod.val) ∧
      Progress.checkShape f.src shapes exportIdx as.length = true ∧
      EvalResultShape dIn (natValueCodec.encodeOutput dIn y.val) dOut
        (natValueCodec.encodeResultExpr y.val) ∧
      (⟨bsOut.toArray⟩ : ByteArray) =
        IxCC.Ixon.V3.constantBytes (natValueCodec.encodeOutput dIn y.val)

/-- Semantic evaluation conclusion certified by a `TypedEvalAbiCert` for an authenticated
`(inAddr, outAddr)` pair: the run read witness streams `(bsIn, bsOut)`
(`EvalAbiWitnessStreams`) hashing to `(inAddr, outAddr)` such that, for EVERY committed input
constant `bytesInRef` hashing to `inAddr`, either the read stream `bsIn` and `bytesInRef` are a
BLAKE3 collision OR
`WellFormedEvalPair targetAddr natValueCodec (SrcEvalNatRel C.f C.exportIdx) bytesInRef bsOut`
holds (certified `SrcEval` execution + identical erased type bytes). -/
def EvalAbiPairConclusion {targetAddr : IxCC.Ixon.Address}
    (C : TypedEvalAbiCert targetAddr) (inAddr outAddr : Blake3Addr) : Prop :=
  ∃ bsIn bsOut : List UInt8,
    EvalAbiWitnessStreams C.prepared.environment.source.world C.checkFnName inAddr outAddr
      bsIn bsOut ∧
    Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr ∧
    Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr ∧
    ∀ bytesInRef : ByteArray,
      Blake3Addr.blake3Pure bytesInRef = inAddr →
      (Blake3Collision ⟨bsIn.toArray⟩ bytesInRef ∨
        WellFormedEvalPair targetAddr natValueCodec (SrcEvalNatRel C.f C.exportIdx)
          bytesInRef ⟨bsOut.toArray⟩)

/-- Bundled soundness theorem for `TypedEvalAbiCert`, delegating directly to
`evalAbi_sound_typedCert`. -/
theorem TypedEvalAbiCert.sound {targetAddr : IxCC.Ixon.Address}
    (C : TypedEvalAbiCert targetAddr)
    {inAddr outAddr : Blake3Addr}
    (acc : EvalAbiAccepted C.prepared C.wrapperEntry inAddr outAddr)
    {bytesInRef : ByteArray}
    (hRefAddr : Blake3Addr.blake3Pure bytesInRef = inAddr) :
    ∃ bsIn bsOut : List UInt8,
      EvalAbiWitnessStreams C.prepared.environment.source.world C.checkFnName inAddr outAddr
        bsIn bsOut ∧
      Blake3Addr.blake3Pure ⟨bsIn.toArray⟩ = inAddr ∧
      Blake3Addr.blake3Pure ⟨bsOut.toArray⟩ = outAddr ∧
      (Blake3Collision ⟨bsIn.toArray⟩ bytesInRef ∨
        WellFormedEvalPair targetAddr natValueCodec (SrcEvalNatRel C.f C.exportIdx)
          bytesInRef ⟨bsOut.toArray⟩) :=
  evalAbi_sound_typedCert C.hf C.cert C.hexp C.hret C.hfn C.hsio C.hkio C.hblake3Chk
    C.hchkQual C.hwrap C.hInnerTyped acc hRefAddr

/-- The inner checker of a `TypedEvalAbiCert` satisfies `InnerEvalAbiSound` for the certified
`SrcEvalNatRel` relation. -/
theorem TypedEvalAbiCert.innerSound {targetAddr : IxCC.Ixon.Address}
    (C : TypedEvalAbiCert targetAddr) :
    InnerEvalAbiSound C.prepared.environment.source.world C.checkFnName targetAddr
      natValueCodec (SrcEvalNatRel C.f C.exportIdx) := by
  intro bsIn bsOut ptrIn ptrOut hMid hCheck hInRel hOutRel evChk
  obtain ⟨hNatIn, hNatOut, dec, dIn, argExprs, as, y, dOut,
    hDec, hCall, hArgs, hInnerAcc, hCov, hShape, hOutShape, hOutBytes⟩ :=
    C.hInnerTyped bsIn bsOut ptrIn ptrOut hMid hCheck hInRel hOutRel evChk
  have hSrc : SrcEvalNatRel C.f C.exportIdx (as.map ZMod.val) y.val :=
    TypedClaim.typed_accepted_nat C.hf C.cert.natCoreOk C.cert.lowered C.innerPrepared
      C.cert.worldOk C.hexp C.hret C.hfn hInnerAcc hCov hShape
  exact ⟨hNatIn, hNatOut, dec, dIn, argExprs, as.map ZMod.val, y.val, dOut,
    hDec, hCall, hArgs, hSrc, hOutShape, hOutBytes⟩

/-- Direct `EvalAbiPairConclusion` extraction from `EvalAbiAccepted` for any `TypedEvalAbiCert`. -/
theorem TypedEvalAbiCert.pairConclusion_of_accepted {targetAddr : IxCC.Ixon.Address}
    (C : TypedEvalAbiCert targetAddr)
    {inAddr outAddr : Blake3Addr}
    (acc : EvalAbiAccepted C.prepared C.wrapperEntry inAddr outAddr) :
    EvalAbiPairConclusion C inAddr outAddr := by
  obtain ⟨bsIn, bsOut, hw⟩ :=
    evalAbiAccepted_witnessStreams C.hsio C.hkio C.hblake3Chk C.hchkQual C.hwrap acc
  have hInner := C.innerSound
  obtain ⟨ptrIn, ptrOut, hMid, hCheck, hInRel, hOutRel, hNativeIn, hNativeOut, evChk⟩ := id hw
  obtain ⟨hNatIn, hNatOut, _⟩ := hInner bsIn bsOut ptrIn ptrOut hMid hCheck hInRel hOutRel evChk
  exact ⟨bsIn, bsOut, hw, hNativeIn hNatIn, hNativeOut hNatOut,
    fun _ hRef => (evalAbiWitnessStreams_sound hInner hw hRef).2.2⟩

/-- **Headline Bridge Theorem (`evalAbi_deterministic_output`)**:
For any deterministic target function `F` (`∀ a r₁ r₂, Rel a r₁ → Rel a r₂ → r₁ = r₂`)
and any fixed committed input `bytesInRef` (`blake3Pure bytesInRef = inAddr`), if two runs of
the authenticated `ixonAddrPair` wrapper on `(inAddr, outAddr₁)` and `(inAddr, outAddr₂)` read
witness streams `(bsIn₁, bsOut₁)` and `(bsIn₂, bsOut₂)` (`EvalAbiWitnessStreams`, obtained
from `EvalAbiAccepted` by `evalAbiAccepted_witnessStreams`), then `outAddr₁ = outAddr₂`, or one
of the read input streams `bsIn₁`, `bsIn₂` and `bytesInRef` are a BLAKE3 collision. -/
theorem evalAbi_deterministic_output {F : Type} [Field F] [DecidableEq F] {Arg Res : Type}
    {world : World F} {checkFnName : String}
    {targetAddr : IxCC.Ixon.Address} {codec : ValueCodec Arg Res} {Rel : Arg → Res → Prop}
    (hDet : ∀ a r₁ r₂, Rel a r₁ → Rel a r₂ → r₁ = r₂)
    (hInner : InnerEvalAbiSound world checkFnName targetAddr codec Rel)
    {inAddr outAddr₁ outAddr₂ : Blake3Addr} {bsIn₁ bsOut₁ bsIn₂ bsOut₂ : List UInt8}
    (hw₁ : EvalAbiWitnessStreams world checkFnName inAddr outAddr₁ bsIn₁ bsOut₁)
    (hw₂ : EvalAbiWitnessStreams world checkFnName inAddr outAddr₂ bsIn₂ bsOut₂)
    {bytesInRef : ByteArray}
    (hRefAddr : Blake3Addr.blake3Pure bytesInRef = inAddr) :
    outAddr₁ = outAddr₂ ∨
      Blake3Collision ⟨bsIn₁.toArray⟩ bytesInRef ∨
      Blake3Collision ⟨bsIn₂.toArray⟩ bytesInRef := by
  obtain ⟨_, hOut₁, hCase₁⟩ := evalAbiWitnessStreams_sound hInner hw₁ hRefAddr
  obtain ⟨_, hOut₂, hCase₂⟩ := evalAbiWitnessStreams_sound hInner hw₂ hRefAddr
  rcases hCase₁ with hCol₁ | hWF₁
  · exact Or.inr (Or.inl hCol₁)
  · rcases hCase₂ with hCol₂ | hWF₂
    · exact Or.inr (Or.inr hCol₂)
    · left
      have hBytesEq : (⟨bsOut₁.toArray⟩ : ByteArray) = ⟨bsOut₂.toArray⟩ :=
        wellFormedEvalPair_unique_output hDet hWF₁ hWF₂
      rw [← hOut₁, ← hOut₂, hBytesEq]

/-! ## Section 5: Axiom Hygiene Guards (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbi_claim_format' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbi_claim_format

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbiWrapper_eval_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbiWrapper_eval_inv

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbiAccepted_witnessStreams' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbiAccepted_witnessStreams

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbiWitnessStreams_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbiWitnessStreams_sound

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbi_sound

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbi_sound_typedCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbi_sound_typedCert

/--
info: 'IxCC.AiurBackend.EvalAbi.TypedEvalAbiCert.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TypedEvalAbiCert.sound

/--
info: 'IxCC.AiurBackend.EvalAbi.TypedEvalAbiCert.pairConclusion_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TypedEvalAbiCert.pairConclusion_of_accepted

/--
info: 'IxCC.AiurBackend.EvalAbi.evalAbi_deterministic_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAbi_deterministic_output

end IxCC.AiurBackend.EvalAbi

import IxCCAiur.BigNatLower
import IxCCAiur.TypedBackwardCore
import IxCCAiur.KernelPrimCore

/-! # BigNat binding contracts

The representation relations have their upstream names under `BigNatWholeProof`.
The `BigNatChainBridge` declarations use those relations to connect a chip execution to a FIR
result, a call-depth-relative clock bound, and a redirect preserving the result and heap.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatWholeProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open Fir (Program CtorInfo FunId Fun)
open Key
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open Lower (natLimit objQName bytesQName ctorNameOf)
open TypedRep
open BigNatLower
open Gadgets (isU64Val)
open TypedGadgets (isU32Val)
open KernelPrimSpec (RepLimbs)
open Backward (BytesRep)
/-- Per-`(d, ci, fi)` data field representation matching `BigCx.dataFieldRep`. -/
def bigDataFieldRep (plan : BigNatPlan) (fast : FastRepEnv) (d ci fi : Nat) (sh : Shape) : BigRep :=
  let r := fast.repOf sh
  match r with
  | .nat _ => if plan.isBigDataField d ci fi then .bigNat else .base r
  | _ => .base r

/-- Per-owner data field pointer-boxing predicate matching `BigCx.dataFieldNeedsPtr`. -/
def bigDataFieldNeedsPtr (fast : FastRepEnv) (owner : Nat) : BigRep → Bool
  | .bigNat => false
  | .base r => fast.dataFieldNeedsPtr owner r

/-- Parameter `BigRep` list for function `f` under `(P, cert, plan, fast)`. -/
def paramBigReps (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (f : FunId) (fd : Fun) : List BigRep :=
  (fd.params.map Prod.fst).map fun p =>
    let r := fast.repOf ((cert.fn f).var p)
    match r with
    | .nat _ => if plan.isBigVar f p then .bigNat else .base r
    | _ => .base r

/-- Return `BigRep` for function `f` under `(cert, plan, fast)`. -/
def retBigRep (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv) (f : FunId) : BigRep :=
  let r := fast.repOf (cert.fn f).ret
  match r with
  | .nat _ => if plan.isBigRet f then .bigNat else .base r
  | _ => .base r

/-- Canonical `FastRepEnv` built for `(P, cert)` from `scanFeatures P`. -/
abbrev bigFast (P : Program) (cert : ShapeCert) : FastRepEnv :=
  buildFastRepEnv P cert (scanFeatures P)

variable {F : Type} [Field F]

mutual

/-- Extended `Obj` value relation supporting `Obj::BN(Lists::List<UInt64::U64>)` for
arbitrary-precision `Nat` values alongside `Obj::N`, `Obj::S`, `Obj::E`, and `Obj::C<idx>`. -/
inductive BVR (P : Program) (e be : String) (h : Heap F) : Fir.Val → SourceValue F → Prop where
  | erased : BVR P e be h .erased (.construct e "E" [])
  | nat {n : Nat} (hsmall : n < natLimit) :
      BVR P e be h (.lit (.nat n)) (.construct e "N" [.field (n : F)])
  | natBig {n : Nat} {p : SourceValue F} (hp : RepLimbs h n p) :
      BVR P e be h (.lit (.nat n)) (.construct e "BN" [p])
  | str {s : String} {v : SourceValue F} (hbs : BytesRep be h s.toUTF8.toList v) :
      BVR P e be h (.lit (.str s)) (.construct e "S" [v])
  | ctor {c : CtorInfo} {idx : Nat} {entry : Lam.CtorInfo}
      {fs : List Fir.Val} {ps : List (SourceValue F)}
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (arityEq : fs.length = entry.arity)
      (fields : BVRs P e be h fs ps) :
      BVR P e be h (.ctor c fs) (.construct e (ctorNameOf idx c.key) ps)

inductive BVRs (P : Program) (e be : String) (h : Heap F) :
    List Fir.Val → List (SourceValue F) → Prop where
  | nil : BVRs P e be h [] []
  | cons {v : Fir.Val} {vs : List Fir.Val} {addr : Nat} {w : SourceValue F}
      {ps : List (SourceValue F)}
      (atAddr : h[addr]? = some w)
      (head : BVR P e be h v w)
      (tail : BVRs P e be h vs ps) :
      BVRs P e be h (v :: vs) (.ptr (.enum e) addr :: ps)

end

mutual

/-- BigNat-aware typed value relation connecting a Fir runtime value `v` to its lowered
Aiur representation `w` on heap `h` at `br : BigRep`. -/
inductive BTVR (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv) (h : Heap F) :
    BigRep → Fir.Val → SourceValue F → Prop where
  | bigNat {n : Nat} {p : SourceValue F} (hp : RepLimbs h n p) :
      BTVR P cert plan fast h .bigNat (.lit (.nat n)) p
  | irr :
      BTVR P cert plan fast h (.base .irr) .erased (.tuple [])
  | nat {b n : Nat} (hsmall : n < min b natLimit) :
      BTVR P cert plan fast h (.base (.nat b)) (.lit (.nat n)) (.field (n : F))
  | w8 {n : Nat} (hsmall : n < 256) :
      BTVR P cert plan fast h (.base .w8) (.lit (.nat n)) (.field (n : F))
  | w16 {n : Nat} (hsmall : n < 65536) :
      BTVR P cert plan fast h (.base .w16) (.lit (.nat n)) (.field (n : F))
  | w32 {n : Nat} {w : SourceValue F} (hw : isU32Val n w) :
      BTVR P cert plan fast h (.base .w32) (.lit (.nat n)) w
  | w64 {n : Nat} {w : SourceValue F} (hw : isU64Val n w) :
      BTVR P cert plan fast h (.base .w64) (.lit (.nat n)) w
  | enumVal {ind : Src.CId} {ks : List CtorKey} {c : CtorInfo} {idx : Nat} {entry : Lam.CtorInfo}
      (henum : cert.enum? ind = some ks)
      (hmem : c.key ∈ ks)
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (harity : entry.arity = 0) :
      BTVR P cert plan fast h (.base (.enum ind)) (.ctor c [])
        (.construct (enumQName ind) (ctorNameOf idx c.key) [])
  | dataVal {d ci : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
      {fl : List Shape} {idx : Nat} {entry : Lam.CtorInfo}
      {fs : List Fir.Val} {ws : List (SourceValue F)}
      (hnoPtr : fast.isPtrData d = false)
      (hdata : cert.data? d = some D)
      (hctor : D.ctors[ci]? = some (c.key, fl))
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (arityEq : fs.length = entry.arity)
      (flLen : fl.length = entry.arity)
      (fields : BTVRDataFields P cert plan fast h d ci 0 fl fs ws) :
      BTVR P cert plan fast h (.base (.data d)) (.ctor c fs)
        (.construct (dataQName d) (ctorNameOf idx c.key) ws)
  | dataPtrVal {d ci : Nat} {D : DataDecl CtorKey} {c : CtorInfo}
      {fl : List Shape} {idx : Nat} {entry : Lam.CtorInfo}
      {fs : List Fir.Val} {ws : List (SourceValue F)} {addr : Nat}
      (hptr : fast.isPtrData d = true)
      (atAddr : h[addr]? = some (.construct (dataQName d) (ctorNameOf idx c.key) ws))
      (hdata : cert.data? d = some D)
      (hctor : D.ctors[ci]? = some (c.key, fl))
      (atIdx : P.ctors[idx]? = some entry)
      (keyEq : entry.key = c.key)
      (arityEq : fs.length = entry.arity)
      (flLen : fl.length = entry.arity)
      (fields : BTVRDataFields P cert plan fast h d ci 0 fl fs ws) :
      BTVR P cert plan fast h (.base (.data d)) (.ctor c fs)
        (.ptr (.enum (dataQName d)) addr)
  | obj {v : Fir.Val} {w : SourceValue F}
      (hbvr : BVR P objQName bytesQName h v w) :
      BTVR P cert plan fast h (.base .obj) v w

/-- Field-list relation for dedicated inductive enum `D<owner>`, constructor index `ci`,
starting at field index `fi`. -/
inductive BTVRDataFields (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fast : FastRepEnv) (h : Heap F) :
    Nat → Nat → Nat → List Shape → List Fir.Val → List (SourceValue F) → Prop where
  | nil {owner ci fi : Nat} :
      BTVRDataFields P cert plan fast h owner ci fi [] [] []
  | consInline {owner ci fi : Nat} {sh : Shape} {fl : List Shape} {v : Fir.Val} {vs : List Fir.Val}
      {w : SourceValue F} {ws : List (SourceValue F)}
      (hnoPtr : bigDataFieldNeedsPtr fast owner (bigDataFieldRep plan fast owner ci fi sh) = false)
      (head : BTVR P cert plan fast h (bigDataFieldRep plan fast owner ci fi sh) v w)
      (tail : BTVRDataFields P cert plan fast h owner ci (fi + 1) fl vs ws) :
      BTVRDataFields P cert plan fast h owner ci fi (sh :: fl) (v :: vs) (w :: ws)
  | consPtr {owner ci fi : Nat} {sh : Shape} {fl : List Shape} {v : Fir.Val} {vs : List Fir.Val}
      {addr : Nat} {w : SourceValue F} {ws : List (SourceValue F)}
      (hptr : bigDataFieldNeedsPtr fast owner (bigDataFieldRep plan fast owner ci fi sh) = true)
      (atAddr : h[addr]? = some w)
      (head : BTVR P cert plan fast h (bigDataFieldRep plan fast owner ci fi sh) v w)
      (tail : BTVRDataFields P cert plan fast h owner ci (fi + 1) fl vs ws) :
      BTVRDataFields P cert plan fast h owner ci fi (sh :: fl) (v :: vs) (.ptr w.type addr :: ws)

end

theorem BTVR_bigNat_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h .bigNat v w) :
    ∃ n : Nat, v = .lit (.nat n) ∧ RepLimbs h n w := by
  cases hr with | bigNat hp => exact ⟨_, rfl, hp⟩

/-- List lifting of `BTVR` for function and join-point argument lists. -/
inductive BTVRs (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv) (h : Heap F) :
    List BigRep → List Fir.Val → List (SourceValue F) → Prop where
  | nil : BTVRs P cert plan fast h [] [] []
  | cons {r : BigRep} {rs : List BigRep} {v : Fir.Val} {vs : List Fir.Val}
      {w : SourceValue F} {ws : List (SourceValue F)}
      (head : BTVR P cert plan fast h r v w)
      (tail : BTVRs P cert plan fast h rs vs ws) :
      BTVRs P cert plan fast h (r :: rs) (v :: vs) (w :: ws)

end IxCC.AiurBackend.BigNatWholeProof

namespace IxCC.AiurBackend.BigNatChainBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Fir (Program FunId Fun)
open Fir.Shape (ShapeCert ValsOk)
open Lower (qualified funName)
open BigNatLower
open BigNatWholeProof
open TypedBackward (dummyEnc)
open Backward (EvalFnN)

variable {F : Type} [Field F] [DecidableEq F]
/-- BigNat-aware chip-level behavioral contract connecting an external/library Aiur chip `chip`
to a relational Fir specification `firSpec` under `BTVRs` / `BTVR`. Supports arbitrary BigNat
(`KernelPrim::Limbs`), scalar, enum, data, and `Obj` parameter/return slots. -/
structure BigChipSpec (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop) : Prop where
  chip_spec : ∀ (fd : Fun), P.fun? g = some fd →
    ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      ValsOk cert dummyEnc (cert.fn g).params vs →
      EvalFn world chip ws h r h' →
      ∃ v, firSpec vs v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r

/-- Depth-indexed BigNat-aware chip-level behavioral contract connecting an external/library
Aiur chip `chip` to a depth-indexed relational Fir specification `firSpec d' vs v` under
`BTVRs` / `BTVR`. Allows recursive chips (e.g. `addrNatInsert`, `skipBytesN`, `blake3Hash`)
to bound their Fir clock proportionally to the Aiur call depth `d'`. -/
structure BigChipSpecN (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop) : Prop where
  chip_specN : ∀ (fd : Fun), P.fun? g = some fd →
    ∀ (d' : Nat) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      ValsOk cert dummyEnc (cert.fn g).params vs →
      EvalFnN world d' chip ws h r h' →
      ∃ v, firSpec d' vs v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r

theorem BigChipSpec.toBigChipSpecN {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpec P cert plan world g chip firSpec) :
    BigChipSpecN P cert plan world g chip (fun _ vs v => firSpec vs v) where
  chip_specN := fun fd hfun _ vs ws h r h' hbtvrs hvsOk evN =>
    hchip.chip_spec fd hfun vs ws h r h' hbtvrs hvsOk evN.toEvalFn

/-- **Call-Depth-Relative Clock-Bounded Link Rule (`BigBoundSoundRelative`, closes `H5`/`R1-2`):**
Every `EvalFnN` call to `Prog::f<g>` at call depth `d'` simulates `Fir.run P k g vs = .ok v`
within `k ≤ (slope + 1) * (d' + 1) + slack` Fir clock steps, composing directly with
`RelClockBound (some (slope, slack)) (d' + 1) k`.

Because `firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop` is indexed by the `EvalFnN`
depth `d'`, recursive bound precompiles (`addrNatInsert`, `skipBytesN`, `read_bytes_slice`,
`blake3Hash`, `bytestream_*`, `utf8_last_codepoint`) can expose depth-derived input-size or
step bounds inside `firSpec d' vs v` so `hbody` is satisfiable under fuel erasure (unlike
depth-independent `BigBoundSoundBounded` / `ofBigChipSpec`, which are only for O(1) chips). -/
def BigBoundSoundRelative (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (slope slack : Nat) : Prop :=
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
      firSpec d' vs v → ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (d' : Nat) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h')

theorem BigBoundSoundRelative.ofChipAndBody {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpecN P cert plan world g chip firSpec)
    (hbody : ∀ d' vs v, firSpec d' vs v →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  ⟨firSpec, hchip.chip_specN, hbody, hred⟩

end IxCC.AiurBackend.BigNatChainBridge

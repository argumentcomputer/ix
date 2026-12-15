import IxCCAiur.GoldilocksLimbMul
import IxCCAiur.BigNatExtGlProof
import IxCCAiur.BigNatU64BytesProof
import IxCCAiur.BigNatGlSubProof
import IxCC.Fir.Proof.Mono

/-! # Guarded native Goldilocks row-opening fold (`roFold2ptChecked`, `roFold3ptChecked`) proofs

Certifies the tail-recursive raw-`Field` accumulator loops (`GoldilocksLimbMul.guardedRoFold2LoopFn`,
`GoldilocksLimbMul.guardedRoFold3LoopFn`) and shared out-of-line canonical `ExtGl` encoder
(`GoldilocksLimbMul.encodeExtFn`):

1. **Extension algebra & lockstep traces (`ExtVal`, `RoFold2Trace`, `RoFold3Trace`)**:
   Captures exact lockstep list traversal and cubic-extension accumulation over `GLF`, handling
   arbitrary incoming limb magnitudes, early length mismatches, and short `colWs` prefixes.
2. **Shared data layouts (`U64ListLayout`, `ExtListLayout`, `BoolEnumLayout`, `RoFoldOutLayout`)**:
   Decidable `ShapeCert` + `BigNatPlan` layout checks and `BTVR` inversion/construction lemmas.
3. **Aiur operational contracts (`encodeExt_world`, `guardedRoFold2_world`, `guardedRoFold3_world`)**:
   Reuses `GlLimbPrimProof.{toField_world,fastEncodeVar_world}` and `BigNatExtGlProof.karatsuba_eq_extMul`
   to prove depth-indexed backward simulation (`EvalFnN`) with zero per-iteration limb encodings.
4. **Symbolic FIR matcher & relative clock bounds**:
   Certifies `BigBoundSoundRelative ... 0 1` for both direct `Source GLF` worlds and
   `InlineFuseDriverBridge.unfusedWorldExcept` worlds. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatRoFoldProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code Alt CtorInfo Val)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open Lower (qualified funName qualifyExprF ctorNameOf)
open TypedRep (dataName dataQName enumName enumQName)
open GoldilocksLimbMul
open GlLimbPrimProof (GlToFieldWorld toField_world fastEncodeVar_world
  ExtLimbLayout checkExtLimbLayout extLimbLayout_of_check
  ByteStructLayout checkByteStructLayout byteStructLayout_of_check)
open BigNatExtGlProof (extMulC0 extMulC1 extMulC2 karatsuba_eq_extMul)
open BigNatU64BytesProof (glValBytesNat)
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimWorld KernelPrimContracts)
open NativeGlBytesProof (byteNames)
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVR BTVRs BTVRDataFields paramBigReps retBigRep bigFast
  bigDataFieldRep bigDataFieldNeedsPtr)
open BigNatChainBridge (BigChipSpecN BigBoundSoundRelative)
open Backward (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
  evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
  evalExprN_call_inv evalExprN_construct_inv evalExprN_load_inv evalExprN_binary_inv)

/-! ## Section 1: Cubic Extension Accumulator Algebra & Lockstep Traces -/

abbrev ExtVal := GLF × GLF × GLF

def extValZero : ExtVal := (0, 0, 0)

def extValAdd (a b : ExtVal) : ExtVal :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def extValMul (w d : ExtVal) : ExtVal :=
  (extMulC0 w.1 w.2.1 w.2.2 d.1 d.2.1 d.2.2,
   extMulC1 w.1 w.2.1 w.2.2 d.1 d.2.1 d.2.2,
   extMulC2 w.1 w.2.1 w.2.2 d.1 d.2.1 d.2.2)

def extValStep (w z : ExtVal) (v : GLF) : ExtVal :=
  extValMul w (z.1 - v, z.2.1, z.2.2)

theorem extVal_add_assoc (a b c : ExtVal) :
    extValAdd (extValAdd a b) c = extValAdd a (extValAdd b c) := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
  simp only [extValAdd, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem extVal_zero_add (a : ExtVal) : extValAdd extValZero a = a := by
  rcases a with ⟨a0, a1, a2⟩
  simp [extValAdd, extValZero]

theorem extVal_add_zero (a : ExtVal) : extValAdd a extValZero = a := by
  rcases a with ⟨a0, a1, a2⟩
  simp [extValAdd, extValZero]

/-- Lockstep traversal trace of a 2-point row-opening fold on `Fir.Val` list inputs. -/
inductive RoFold2Trace (kUNil kUCons kByte kENil kECons kExt : CtorKey) :
    Val → Val → Val → Val → Nat → Bool × ExtVal × ExtVal → Prop where
  | nilOk {cu c0 c1 : CtorInfo} {vw : Val} :
      cu.key = kUNil → c0.key = kENil → c1.key = kENil →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 []) (.ctor c1 []) vw 0 (true, extValZero, extValZero)
  | nilFail0 {cu c0 : CtorInfo} {v1 vw h0 t0 : Val} :
      cu.key = kUNil → c0.key = kECons →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 [h0, t0]) v1 vw 0 (false, extValZero, extValZero)
  | nilFail1 {cu c0 c1 : CtorInfo} {vw h1 t1 : Val} :
      cu.key = kUNil → c0.key = kENil → c1.key = kECons →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 []) (.ctor c1 [h1, t1]) vw 0 (false, extValZero, extValZero)
  | consFail0 {cu c0 : CtorInfo} {vl vt v1 vw : Val} :
      cu.key = kUCons → c0.key = kENil →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 []) v1 vw 0 (false, extValZero, extValZero)
  | consFail1 {cu c0 c1 : CtorInfo} {vl vt z0 r0 vw : Val} :
      cu.key = kUCons → c0.key = kECons → c1.key = kENil →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 [z0, r0]) (.ctor c1 []) vw 0 (false, extValZero, extValZero)
  | consWsNil {cu c0 c1 cw : CtorInfo} {vl vt z0 r0 z1 r1 : Val}
      {steps : Nat} {ok : Bool} {e0 e1 : ExtVal} :
      cu.key = kUCons → c0.key = kECons → c1.key = kECons → cw.key = kENil →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        vt r0 r1 (.ctor cw []) steps (ok, e0, e1) →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 [z0, r0]) (.ctor c1 [z1, r1]) (.ctor cw [])
        (steps + 1) (ok, e0, e1)
  | consWsCons {cu cB c0 cE0 c1 cE1 cw cEw : CtorInfo}
      {b0 b1 b2 b3 b4 b5 b6 b7 a00 a01 a02 a10 a11 a12 w0 w1 w2 : Nat}
      {vt r0 r1 wr : Val} {steps : Nat} {ok : Bool} {e0 e1 : ExtVal} :
      cu.key = kUCons → cB.key = kByte →
      c0.key = kECons → cE0.key = kExt →
      c1.key = kECons → cE1.key = kExt →
      cw.key = kECons → cEw.key = kExt →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt vt r0 r1 wr steps (ok, e0, e1) →
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [.ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                             .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)], vt])
        (.ctor c0 [.ctor cE0 [.lit (.nat a00), .lit (.nat a01), .lit (.nat a02)], r0])
        (.ctor c1 [.ctor cE1 [.lit (.nat a10), .lit (.nat a11), .lit (.nat a12)], r1])
        (.ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], wr])
        (steps + 1)
        (if ok then
           let v : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
           let wv : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
           let z0v : ExtVal := ((a00 : GLF), (a01 : GLF), (a02 : GLF))
           let z1v : ExtVal := ((a10 : GLF), (a11 : GLF), (a12 : GLF))
           (true, extValAdd (extValStep wv z0v v) e0, extValAdd (extValStep wv z1v v) e1)
         else (false, extValZero, extValZero))

/-- Lockstep traversal trace of a 3-point row-opening fold on `Fir.Val` list inputs. -/
inductive RoFold3Trace (kUNil kUCons kByte kENil kECons kExt : CtorKey) :
    Val → Val → Val → Val → Val → Nat → Bool × ExtVal × ExtVal × ExtVal → Prop where
  | nilOk {cu c0 c1 c2 : CtorInfo} {vw : Val} :
      cu.key = kUNil → c0.key = kENil → c1.key = kENil → c2.key = kENil →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 []) (.ctor c1 []) (.ctor c2 []) vw
        0 (true, extValZero, extValZero, extValZero)
  | nilFail0 {cu c0 : CtorInfo} {v1 v2 vw h0 t0 : Val} :
      cu.key = kUNil → c0.key = kECons →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 [h0, t0]) v1 v2 vw
        0 (false, extValZero, extValZero, extValZero)
  | nilFail1 {cu c0 c1 : CtorInfo} {v2 vw h1 t1 : Val} :
      cu.key = kUNil → c0.key = kENil → c1.key = kECons →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 []) (.ctor c1 [h1, t1]) v2 vw
        0 (false, extValZero, extValZero, extValZero)
  | nilFail2 {cu c0 c1 c2 : CtorInfo} {vw h2 t2 : Val} :
      cu.key = kUNil → c0.key = kENil → c1.key = kENil → c2.key = kECons →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu []) (.ctor c0 []) (.ctor c1 []) (.ctor c2 [h2, t2]) vw
        0 (false, extValZero, extValZero, extValZero)
  | consFail0 {cu c0 : CtorInfo} {vl vt v1 v2 vw : Val} :
      cu.key = kUCons → c0.key = kENil →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 []) v1 v2 vw
        0 (false, extValZero, extValZero, extValZero)
  | consFail1 {cu c0 c1 : CtorInfo} {vl vt z0 r0 v2 vw : Val} :
      cu.key = kUCons → c0.key = kECons → c1.key = kENil →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 [z0, r0]) (.ctor c1 []) v2 vw
        0 (false, extValZero, extValZero, extValZero)
  | consFail2 {cu c0 c1 c2 : CtorInfo} {vl vt z0 r0 z1 r1 vw : Val} :
      cu.key = kUCons → c0.key = kECons → c1.key = kECons → c2.key = kENil →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 [z0, r0]) (.ctor c1 [z1, r1]) (.ctor c2 []) vw
        0 (false, extValZero, extValZero, extValZero)
  | consWsNil {cu c0 c1 c2 cw : CtorInfo} {vl vt z0 r0 z1 r1 z2 r2 : Val}
      {steps : Nat} {ok : Bool} {e0 e1 e2 : ExtVal} :
      cu.key = kUCons → c0.key = kECons → c1.key = kECons → c2.key = kECons → cw.key = kENil →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        vt r0 r1 r2 (.ctor cw []) steps (ok, e0, e1, e2) →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [vl, vt]) (.ctor c0 [z0, r0]) (.ctor c1 [z1, r1]) (.ctor c2 [z2, r2])
        (.ctor cw []) (steps + 1) (ok, e0, e1, e2)
  | consWsCons {cu cB c0 cE0 c1 cE1 c2 cE2 cw cEw : CtorInfo}
      {b0 b1 b2 b3 b4 b5 b6 b7 a00 a01 a02 a10 a11 a12 a20 a21 a22 w0 w1 w2 : Nat}
      {vt r0 r1 r2 wr : Val} {steps : Nat} {ok : Bool} {e0 e1 e2 : ExtVal} :
      cu.key = kUCons → cB.key = kByte →
      c0.key = kECons → cE0.key = kExt →
      c1.key = kECons → cE1.key = kExt →
      c2.key = kECons → cE2.key = kExt →
      cw.key = kECons → cEw.key = kExt →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt vt r0 r1 r2 wr steps (ok, e0, e1, e2) →
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt
        (.ctor cu [.ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                             .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)], vt])
        (.ctor c0 [.ctor cE0 [.lit (.nat a00), .lit (.nat a01), .lit (.nat a02)], r0])
        (.ctor c1 [.ctor cE1 [.lit (.nat a10), .lit (.nat a11), .lit (.nat a12)], r1])
        (.ctor c2 [.ctor cE2 [.lit (.nat a20), .lit (.nat a21), .lit (.nat a22)], r2])
        (.ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], wr])
        (steps + 1)
        (if ok then
           let v : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
           let wv : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
           let z0v : ExtVal := ((a00 : GLF), (a01 : GLF), (a02 : GLF))
           let z1v : ExtVal := ((a10 : GLF), (a11 : GLF), (a12 : GLF))
           let z2v : ExtVal := ((a20 : GLF), (a21 : GLF), (a22 : GLF))
           (true, extValAdd (extValStep wv z0v v) e0,
                  extValAdd (extValStep wv z1v v) e1,
                  extValAdd (extValStep wv z2v v) e2)
         else (false, extValZero, extValZero, extValZero))

/-! ## Section 2: Shared Data Layouts (`U64List`, `ExtGlList`, `Bool`, `RoFoldOut`) -/

private def allIdx {α : Type} (xs : List α) (p : Nat → α → Bool) : Bool :=
  go 0 xs
where
  go (i : Nat) : List α → Bool
    | [] => true
    | x :: rest => p i x && go (i + 1) rest

private theorem allIdx_spec {α : Type} {xs : List α} {p : Nat → α → Bool}
    (h : allIdx xs p = true) : ∀ {i : Nat} {x : α}, xs[i]? = some x → p i x = true := by
  suffices ∀ (k : Nat) (ys : List α), allIdx.go p k ys = true →
      ∀ (i : Nat) (x : α), ys[i]? = some x → p (k + i) x = true by
    intro i x hx; simpa using this 0 xs h i x hx
  intro k ys
  induction ys generalizing k with
  | nil => intro _ i _ hx; simp at hx
  | cons y rest ih =>
    intro hg i x hx
    simp only [allIdx.go, Bool.and_eq_true] at hg
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; simpa using hg.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hx
      have := ih (k + 1) hg.2 i' x hx
      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using this

/-- Pointer-boxed 2-constructor list of `U64Bytes` (`ByteStructLayout`). -/
structure U64ListLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList ciNil ciCons idxNil idxCons : Nat) (kNil kCons : CtorKey)
    (dByte idxByte : Nat) (kByte : CtorKey) (laneIsPtr : Bool) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? dList = some D ∧
    D.ctors.length = 2 ∧
    D.ctors[ciNil]? = some (kNil, []) ∧
    ∃ shH shT : Shape, D.ctors[ciCons]? = some (kCons, [shH, shT]) ∧
      ciNil ≠ ciCons ∧
      bigDataFieldRep plan (bigFast P cert) dList ciCons 0 shH = .base (.data dByte) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dList (.base (.data dByte)) = laneIsPtr ∧
      bigDataFieldRep plan (bigFast P cert) dList ciCons 1 shT = .base (.data dList) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dList (.base (.data dList)) = false
  rowNil : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxNil]? = some e ∧ e.key = kNil ∧ e.arity = 0
  rowCons : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxCons]? = some e ∧ e.key = kCons ∧ e.arity = 2
  uniqNil : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = kNil → i = idxNil
  uniqCons : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = kCons → i = idxCons
  nameNe : ctorNameOf idxNil kNil ≠ ctorNameOf idxCons kCons
  isPtr : (bigFast P cert).isPtrData dList = true
  byteLay : ByteStructLayout P cert plan dByte kByte idxByte

def checkU64ListLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList ciNil ciCons idxNil idxCons : Nat) (kNil kCons : CtorKey)
    (dByte idxByte : Nat) (kByte : CtorKey) (laneIsPtr : Bool) : Bool :=
  let fast := bigFast P cert
  (match cert.data? dList with
   | some D =>
     decide (D.ctors.length = 2) &&
     decide (D.ctors[ciNil]? = some (kNil, [])) &&
     decide (ciNil ≠ ciCons) &&
     (match D.ctors[ciCons]? with
      | some (kc, [shH, shT]) =>
        decide (kc = kCons) &&
        decide (bigDataFieldRep plan fast dList ciCons 0 shH = .base (.data dByte)) &&
        decide (bigDataFieldNeedsPtr fast dList (.base (.data dByte)) = laneIsPtr) &&
        decide (bigDataFieldRep plan fast dList ciCons 1 shT = .base (.data dList)) &&
        decide (bigDataFieldNeedsPtr fast dList (.base (.data dList)) = false)
      | _ => false)
   | none => false) &&
  (match P.ctors[idxNil]? with
   | some e => decide (e.key = kNil) && decide (e.arity = 0)
   | none => false) &&
  (match P.ctors[idxCons]? with
   | some e => decide (e.key = kCons) && decide (e.arity = 2)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = kNil) || decide (i = idxNil)) &&
  allIdx P.ctors (fun i e => !decide (e.key = kCons) || decide (i = idxCons)) &&
  decide (ctorNameOf idxNil kNil ≠ ctorNameOf idxCons kCons) &&
  fast.isPtrData dList &&
  checkByteStructLayout P cert plan dByte kByte idxByte

theorem u64ListLayout_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dList ciNil ciCons idxNil idxCons : Nat} {kNil kCons : CtorKey}
    {dByte idxByte : Nat} {kByte : CtorKey} {laneIsPtr : Bool}
    (h : checkU64ListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons
      dByte idxByte kByte laneIsPtr = true) :
    U64ListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons
      dByte idxByte kByte laneIsPtr := by
  unfold checkU64ListLayout at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hD, hRN⟩, hRC⟩, hUN⟩, hUC⟩, hNe⟩, hPtr⟩, hB⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, hNe, hPtr, byteStructLayout_of_check hB⟩
  · split at hD
    · next D hd =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
      obtain ⟨⟨⟨hlen, hnil⟩, hciNe⟩, hcons⟩ := hD
      split at hcons
      · next kc shH shT hcc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcons
        obtain ⟨⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩, h3⟩ := hcons
        exact ⟨D, hd, hlen, hnil, shH, shT, hcc, hciNe, h0, h1, h2, h3⟩
      · cases hcons
    · cases hD
  · split at hRN
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRN
      exact ⟨e, he, hRN.1, hRN.2⟩
    · cases hRN
  · split at hRC
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRC
      exact ⟨e, he, hRC.1, hRC.2⟩
    · cases hRC
  · intro i e hi hk
    have := allIdx_spec hUN hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this
  · intro i e hi hk
    have := allIdx_spec hUC hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

inductive U64ListView (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList idxNil idxCons : Nat) (kNil kCons : CtorKey)
    (dByte idxByte : Nat) (kByte : CtorKey) (laneIsPtr : Bool)
    (h : Heap GLF) (v : Val) (w : SourceValue GLF) : Prop where
  | nil (addr : Nat) (cNil : CtorInfo)
      (hk : cNil.key = kNil)
      (hv : v = .ctor cNil [])
      (hw : w = .ptr (.enum (dataQName dList)) addr)
      (hload : h[addr]? = some (.construct (dataQName dList) (ctorNameOf idxNil kNil) []))
  | cons (addr : Nat) (cCons cByte : CtorInfo)
      (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (vTail : Val)
      (wLane wTail : SourceValue GLF)
      (hk : cCons.key = kCons) (hkB : cByte.key = kByte)
      (hv : v = .ctor cCons [.ctor cByte [
        .lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
        .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)], vTail])
      (hw : w = .ptr (.enum (dataQName dList)) addr)
      (hload : h[addr]? = some (.construct (dataQName dList) (ctorNameOf idxCons kCons)
        [wLane, wTail]))
      (hlane : if laneIsPtr then
          ∃ lAddr, wLane = .ptr (.enum (dataQName dByte)) lAddr ∧
            h[lAddr]? = some (.construct (dataQName dByte) (ctorNameOf idxByte kByte) [
              .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
              .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)])
        else
          wLane = .construct (dataQName dByte) (ctorNameOf idxByte kByte) [
            .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
            .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)])
      (htail : BTVR P cert plan (bigFast P cert) h (.base (.data dList)) vTail wTail)

private theorem two_idx_cases {α : Type} {xs : List α} {a b i : Nat}
    (hlen : xs.length = 2) (ha : xs[a]?.isSome) (hb : xs[b]?.isSome)
    (hne : a ≠ b) (hi : xs[i]?.isSome) : i = a ∨ i = b := by
  have ha' : a < 2 := by
    cases h : xs[a]? with
    | none => simp [h] at ha
    | some _ => have := (List.getElem?_eq_some_iff.mp h).1; omega
  have hb' : b < 2 := by
    cases h : xs[b]? with
    | none => simp [h] at hb
    | some _ => have := (List.getElem?_eq_some_iff.mp h).1; omega
  have hi' : i < 2 := by
    cases h : xs[i]? with
    | none => simp [h] at hi
    | some _ => have := (List.getElem?_eq_some_iff.mp h).1; omega
  omega

theorem U64ListLayout.btvr_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dList ciNil ciCons idxNil idxCons : Nat} {kNil kCons : CtorKey}
    {dByte idxByte : Nat} {kByte : CtorKey} {laneIsPtr : Bool}
    (L : U64ListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons
      dByte idxByte kByte laneIsPtr)
    {h : Heap GLF} {v : Val} {w : SourceValue GLF}
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data dList)) v w) :
    U64ListView P cert plan dList idxNil idxCons kNil kCons dByte idxByte kByte laneIsPtr h v w := by
  obtain ⟨D, hD, hlen, hnil, shH, shT, hcons, hciNe, hf0, hp0, hf1, hp1⟩ := L.data
  cases hr with
  | dataVal hnoPtr => rw [L.isPtr] at hnoPtr; cases hnoPtr
  | @dataPtrVal _ ci _ _ _ _ _ _ _ _ _ atAddr hdata hctor atIdx keyEq _ _ fields =>
    rw [hD] at hdata; cases hdata
    have hci := two_idx_cases hlen
      (Option.isSome_iff_exists.mpr ⟨_, hnil⟩)
      (Option.isSome_iff_exists.mpr ⟨_, hcons⟩) hciNe
      (Option.isSome_iff_exists.mpr ⟨_, hctor⟩)
    rcases hci with rfl | rfl
    · rw [hnil] at hctor
      simp only [Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, rfl⟩ := hctor
      have hidx := L.uniqNil _ _ atIdx (keyEq.trans hk.symm)
      subst hidx
      cases fields
      exact .nil _ _ hk.symm rfl rfl (by simpa [hk] using atAddr)
    · rw [hcons] at hctor
      simp only [Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, rfl⟩ := hctor
      have hidx := L.uniqCons _ _ atIdx (keyEq.trans hk.symm)
      subst hidx
      cases fields with
      | consInline hnp hd tl =>
        rw [hf0] at hnp hd
        have hlp : laneIsPtr = false := hp0.symm.trans hnp
        obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, hkB, _, _, _, _, _, _, _, _, rfl, rfl⟩ :=
          L.byteLay.btvr_inv hd
        cases tl with
        | consPtr hp => rw [hf1, hp1] at hp; cases hp
        | consInline _ htail tl' =>
          rw [hf1] at htail
          cases tl'
          refine .cons _ _ cB b0 b1 b2 b3 b4 b5 b6 b7 _ _ _ hk.symm hkB rfl rfl
            (by simpa [hk] using atAddr) ?_ htail
          simp [hlp]
      | consPtr hp haddr hd tl =>
        rw [hf0] at hp hd
        have hlp : laneIsPtr = true := hp0.symm.trans hp
        obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, hkB, _, _, _, _, _, _, _, _, rfl, rfl⟩ :=
          L.byteLay.btvr_inv hd
        cases tl with
        | consPtr hp' => rw [hf1, hp1] at hp'; cases hp'
        | consInline _ htail tl' =>
          rw [hf1] at htail
          cases tl'
          refine .cons _ _ cB b0 b1 b2 b3 b4 b5 b6 b7 _ _ _ hk.symm hkB rfl rfl
            (by simpa [hk] using atAddr) ?_ htail
          simp only [hlp, ↓reduceIte]
          exact ⟨_, rfl, haddr⟩

/-- Pointer-boxed 2-constructor list of inline `ExtGl` (`ExtLimbLayout`). -/
structure ExtListLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList ciNil ciCons idxNil idxCons : Nat) (kNil kCons : CtorKey)
    (dExt idxExt : Nat) (kExt : CtorKey) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? dList = some D ∧
    D.ctors.length = 2 ∧
    D.ctors[ciNil]? = some (kNil, []) ∧
    ∃ shH shT : Shape, D.ctors[ciCons]? = some (kCons, [shH, shT]) ∧
      ciNil ≠ ciCons ∧
      bigDataFieldRep plan (bigFast P cert) dList ciCons 0 shH = .base (.data dExt) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dList (.base (.data dExt)) = false ∧
      bigDataFieldRep plan (bigFast P cert) dList ciCons 1 shT = .base (.data dList) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dList (.base (.data dList)) = false
  rowNil : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxNil]? = some e ∧ e.key = kNil ∧ e.arity = 0
  rowCons : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxCons]? = some e ∧ e.key = kCons ∧ e.arity = 2
  uniqNil : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = kNil → i = idxNil
  uniqCons : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = kCons → i = idxCons
  nameNe : ctorNameOf idxNil kNil ≠ ctorNameOf idxCons kCons
  isPtr : (bigFast P cert).isPtrData dList = true
  extLay : ExtLimbLayout P cert plan dExt kExt idxExt

def checkExtListLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList ciNil ciCons idxNil idxCons : Nat) (kNil kCons : CtorKey)
    (dExt idxExt : Nat) (kExt : CtorKey) : Bool :=
  let fast := bigFast P cert
  (match cert.data? dList with
   | some D =>
     decide (D.ctors.length = 2) &&
     decide (D.ctors[ciNil]? = some (kNil, [])) &&
     decide (ciNil ≠ ciCons) &&
     (match D.ctors[ciCons]? with
      | some (kc, [shH, shT]) =>
        decide (kc = kCons) &&
        decide (bigDataFieldRep plan fast dList ciCons 0 shH = .base (.data dExt)) &&
        decide (bigDataFieldNeedsPtr fast dList (.base (.data dExt)) = false) &&
        decide (bigDataFieldRep plan fast dList ciCons 1 shT = .base (.data dList)) &&
        decide (bigDataFieldNeedsPtr fast dList (.base (.data dList)) = false)
      | _ => false)
   | none => false) &&
  (match P.ctors[idxNil]? with
   | some e => decide (e.key = kNil) && decide (e.arity = 0)
   | none => false) &&
  (match P.ctors[idxCons]? with
   | some e => decide (e.key = kCons) && decide (e.arity = 2)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = kNil) || decide (i = idxNil)) &&
  allIdx P.ctors (fun i e => !decide (e.key = kCons) || decide (i = idxCons)) &&
  decide (ctorNameOf idxNil kNil ≠ ctorNameOf idxCons kCons) &&
  fast.isPtrData dList &&
  checkExtLimbLayout P cert plan dExt kExt idxExt

theorem extListLayout_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dList ciNil ciCons idxNil idxCons : Nat} {kNil kCons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    (h : checkExtListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons
      dExt idxExt kExt = true) :
    ExtListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons
      dExt idxExt kExt := by
  unfold checkExtListLayout at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hD, hRN⟩, hRC⟩, hUN⟩, hUC⟩, hNe⟩, hPtr⟩, hE⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, hNe, hPtr, extLimbLayout_of_check hE⟩
  · split at hD
    · next D hd =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
      obtain ⟨⟨⟨hlen, hnil⟩, hciNe⟩, hcons⟩ := hD
      split at hcons
      · next kc shH shT hcc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcons
        obtain ⟨⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩, h3⟩ := hcons
        exact ⟨D, hd, hlen, hnil, shH, shT, hcc, hciNe, h0, h1, h2, h3⟩
      · cases hcons
    · cases hD
  · split at hRN
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRN
      exact ⟨e, he, hRN.1, hRN.2⟩
    · cases hRN
  · split at hRC
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRC
      exact ⟨e, he, hRC.1, hRC.2⟩
    · cases hRC
  · intro i e hi hk
    have := allIdx_spec hUN hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this
  · intro i e hi hk
    have := allIdx_spec hUC hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

inductive ExtListView (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dList idxNil idxCons : Nat) (kNil kCons : CtorKey)
    (dExt idxExt : Nat) (kExt : CtorKey)
    (h : Heap GLF) (v : Val) (w : SourceValue GLF) : Prop where
  | nil (addr : Nat) (cNil : CtorInfo)
      (hk : cNil.key = kNil)
      (hv : v = .ctor cNil [])
      (hw : w = .ptr (.enum (dataQName dList)) addr)
      (hload : h[addr]? = some (.construct (dataQName dList) (ctorNameOf idxNil kNil) []))
  | cons (addr : Nat) (cCons cExt : CtorInfo)
      (a0 a1 a2 : Nat) (p0 p1 p2 : SourceValue GLF) (vTail : Val) (wTail : SourceValue GLF)
      (hk : cCons.key = kCons) (hkE : cExt.key = kExt)
      (hv : v = .ctor cCons [.ctor cExt [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)], vTail])
      (hw : w = .ptr (.enum (dataQName dList)) addr)
      (hload : h[addr]? = some (.construct (dataQName dList) (ctorNameOf idxCons kCons)
        [.construct (dataQName dExt) (ctorNameOf idxExt kExt) [p0, p1, p2], wTail]))
      (r0 : RepLimbs h a0 p0) (r1 : RepLimbs h a1 p1) (r2 : RepLimbs h a2 p2)
      (htail : BTVR P cert plan (bigFast P cert) h (.base (.data dList)) vTail wTail)

theorem ExtListLayout.btvr_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dList ciNil ciCons idxNil idxCons : Nat} {kNil kCons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    (L : ExtListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons dExt idxExt kExt)
    {h : Heap GLF} {v : Val} {w : SourceValue GLF}
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data dList)) v w) :
    ExtListView P cert plan dList idxNil idxCons kNil kCons dExt idxExt kExt h v w := by
  obtain ⟨D, hD, hlen, hnil, shH, shT, hcons, hciNe, hf0, hp0, hf1, hp1⟩ := L.data
  cases hr with
  | dataVal hnoPtr => rw [L.isPtr] at hnoPtr; cases hnoPtr
  | @dataPtrVal _ ci _ _ _ _ _ _ _ _ _ atAddr hdata hctor atIdx keyEq _ _ fields =>
    rw [hD] at hdata; cases hdata
    have hci := two_idx_cases hlen
      (Option.isSome_iff_exists.mpr ⟨_, hnil⟩)
      (Option.isSome_iff_exists.mpr ⟨_, hcons⟩) hciNe
      (Option.isSome_iff_exists.mpr ⟨_, hctor⟩)
    rcases hci with rfl | rfl
    · rw [hnil] at hctor
      simp only [Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, rfl⟩ := hctor
      have hidx := L.uniqNil _ _ atIdx (keyEq.trans hk.symm)
      subst hidx
      cases fields
      exact .nil _ _ hk.symm rfl rfl (by simpa [hk] using atAddr)
    · rw [hcons] at hctor
      simp only [Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, rfl⟩ := hctor
      have hidx := L.uniqCons _ _ atIdx (keyEq.trans hk.symm)
      subst hidx
      cases fields with
      | consPtr hp => rw [hf0, hp0] at hp; cases hp
      | consInline _ hd tl =>
        rw [hf0] at hd
        obtain ⟨cE, a0, a1, a2, p0, p1, p2, hkE, rfl, rfl, r0, r1, r2⟩ := L.extLay.btvr_inv hd
        cases tl with
        | consPtr hp => rw [hf1, hp1] at hp; cases hp
        | consInline _ htail tl' =>
          rw [hf1] at htail
          cases tl'
          exact .cons _ _ cE a0 a1 a2 p0 p1 p2 _ _ hk.symm hkE rfl rfl
            (by simpa [hk] using atAddr) r0 r1 r2 htail

/-- Dedicated `Bool` enum layout (`cert.enum? ind`) carrying `false` and `true`. -/
structure BoolEnumLayout (P : Program) (cert : ShapeCert)
    (ind : Src.CId) (kFalse kTrue : CtorKey) (idxFalse idxTrue : Nat) : Prop where
  enumMem : ∃ ks, cert.enum? ind = some ks ∧ kFalse ∈ ks ∧ kTrue ∈ ks
  rowFalse : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxFalse]? = some e ∧ e.key = kFalse ∧ e.arity = 0
  rowTrue : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxTrue]? = some e ∧ e.key = kTrue ∧ e.arity = 0
  kNe : kFalse ≠ kTrue

def checkBoolEnumLayout (P : Program) (cert : ShapeCert)
    (ind : Src.CId) (kFalse kTrue : CtorKey) (idxFalse idxTrue : Nat) : Bool :=
  (match cert.enum? ind with
   | some ks => ks.contains kFalse && ks.contains kTrue
   | none => false) &&
  (match P.ctors[idxFalse]? with
   | some e => decide (e.key = kFalse) && decide (e.arity = 0)
   | none => false) &&
  (match P.ctors[idxTrue]? with
   | some e => decide (e.key = kTrue) && decide (e.arity = 0)
   | none => false) &&
  decide (kFalse ≠ kTrue)

theorem boolEnumLayout_of_check {P : Program} {cert : ShapeCert}
    {ind : Src.CId} {kFalse kTrue : CtorKey} {idxFalse idxTrue : Nat}
    (h : checkBoolEnumLayout P cert ind kFalse kTrue idxFalse idxTrue = true) :
    BoolEnumLayout P cert ind kFalse kTrue idxFalse idxTrue := by
  unfold checkBoolEnumLayout at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨he, hrf⟩, hrt⟩, hne⟩ := h
  refine ⟨?_, ?_, ?_, hne⟩
  · split at he
    · next ks hks =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at he
      exact ⟨ks, hks, he.1, he.2⟩
    · cases he
  · split at hrf
    · next e he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
      exact ⟨e, he', hrf.1, hrf.2⟩
    · cases hrf
  · split at hrt
    · next e he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrt
      exact ⟨e, he', hrt.1, hrt.2⟩
    · cases hrt

theorem BoolEnumLayout.btvr_mk_false {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {ind : Src.CId} {kFalse kTrue : CtorKey} {idxFalse idxTrue : Nat}
    (L : BoolEnumLayout P cert ind kFalse kTrue idxFalse idxTrue) {h : Heap GLF}
    {c : CtorInfo} (hk : c.key = kFalse) :
    BTVR P cert plan (bigFast P cert) h (.base (.enum ind)) (.ctor c [])
      (.construct (enumQName ind) (ctorNameOf idxFalse kFalse) []) := by
  obtain ⟨ks, hks, hmem, _⟩ := L.enumMem
  obtain ⟨e, he, hek, har⟩ := L.rowFalse
  rw [← hk]
  exact BTVR.enumVal hks (hk ▸ hmem) he (hek.trans hk.symm) har

theorem BoolEnumLayout.btvr_mk_true {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {ind : Src.CId} {kFalse kTrue : CtorKey} {idxFalse idxTrue : Nat}
    (L : BoolEnumLayout P cert ind kFalse kTrue idxFalse idxTrue) {h : Heap GLF}
    {c : CtorInfo} (hk : c.key = kTrue) :
    BTVR P cert plan (bigFast P cert) h (.base (.enum ind)) (.ctor c [])
      (.construct (enumQName ind) (ctorNameOf idxTrue kTrue) []) := by
  obtain ⟨ks, hks, _, hmem⟩ := L.enumMem
  obtain ⟨e, he, hek, har⟩ := L.rowTrue
  rw [← hk]
  exact BTVR.enumVal hks (hk ▸ hmem) he (hek.trans hk.symm) har

/-- Unboxed `RoFold2Out` layout: single constructor `[Bool, ExtGl, ExtGl]`. -/
structure RoFold2OutLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dOut idxOut : Nat) (kOut : CtorKey) (indBool : Src.CId) (dExt : Nat) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? dOut = some D ∧
    ∃ shB sh0 sh1 : Shape, D.ctors = [(kOut, [shB, sh0, sh1])] ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 0 shB = .base (.enum indBool) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dOut (.base (.enum indBool)) = false ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 1 sh0 = .base (.data dExt) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dOut (.base (.data dExt)) = false ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 2 sh1 = .base (.data dExt)
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxOut]? = some e ∧ e.key = kOut ∧ e.arity = 3
  noPtr : (bigFast P cert).isPtrData dOut = false

def checkRoFold2OutLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dOut idxOut : Nat) (kOut : CtorKey) (indBool : Src.CId) (dExt : Nat) : Bool :=
  let fast := bigFast P cert
  (match cert.data? dOut with
   | some D =>
     match D.ctors with
     | [(k', [shB, sh0, sh1])] =>
       decide (k' = kOut) &&
       decide (bigDataFieldRep plan fast dOut 0 0 shB = .base (.enum indBool)) &&
       decide (bigDataFieldNeedsPtr fast dOut (.base (.enum indBool)) = false) &&
       decide (bigDataFieldRep plan fast dOut 0 1 sh0 = .base (.data dExt)) &&
       decide (bigDataFieldNeedsPtr fast dOut (.base (.data dExt)) = false) &&
       decide (bigDataFieldRep plan fast dOut 0 2 sh1 = .base (.data dExt))
     | _ => false
   | none => false) &&
  (match P.ctors[idxOut]? with
   | some e => decide (e.key = kOut) && decide (e.arity = 3)
   | none => false) &&
  !fast.isPtrData dOut

theorem roFold2OutLayout_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dOut idxOut : Nat} {kOut : CtorKey} {indBool : Src.CId} {dExt : Nat}
    (h : checkRoFold2OutLayout P cert plan dOut idxOut kOut indBool dExt = true) :
    RoFold2OutLayout P cert plan dOut idxOut kOut indBool dExt := by
  unfold checkRoFold2OutLayout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hD, hR⟩, hP⟩ := h
  refine ⟨?_, ?_, hP⟩
  · split at hD
    · next D hd =>
      split at hD
      · next k' shB sh0 sh1 hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
        obtain ⟨⟨⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hD
        exact ⟨D, hd, shB, sh0, sh1, hc, h0, h1, h2, h3, h4⟩
      · cases hD
    · cases hD
  · split at hR
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
      exact ⟨e, he, hR.1, hR.2⟩
    · cases hR

theorem RoFold2OutLayout.btvr_mk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dOut idxOut : Nat} {kOut : CtorKey} {indBool : Src.CId} {dExt : Nat}
    (L : RoFold2OutLayout P cert plan dOut idxOut kOut indBool dExt) {h : Heap GLF}
    {cOut : CtorInfo} (hk : cOut.key = kOut)
    {vB v0 v1 : Val} {wB w0 w1 : SourceValue GLF}
    (rB : BTVR P cert plan (bigFast P cert) h (.base (.enum indBool)) vB wB)
    (r0 : BTVR P cert plan (bigFast P cert) h (.base (.data dExt)) v0 w0)
    (r1 : BTVR P cert plan (bigFast P cert) h (.base (.data dExt)) v1 w1) :
    BTVR P cert plan (bigFast P cert) h (.base (.data dOut))
      (.ctor cOut [vB, v0, v1])
      (.construct (dataQName dOut) (ctorNameOf idxOut kOut) [wB, w0, w1]) := by
  obtain ⟨D, hD, shB, sh0, sh1, hc, fB, pB, f0, p0, f1⟩ := L.data
  obtain ⟨e, he, hek, har⟩ := L.row
  rw [← hk]
  exact BTVR.dataVal (ci := 0) L.noPtr hD (by rw [hc, hk]; rfl) he (hek.trans hk.symm)
    (by simp [har]) (by simp [har])
    (.consInline (by rw [fB]; exact pB) (by rw [fB]; exact rB)
      (.consInline (by rw [f0]; exact p0) (by rw [f0]; exact r0)
        (.consInline (by rw [f1]; exact p0) (by rw [f1]; exact r1) .nil)))

/-- Unboxed `RoFold3Out` layout: single constructor `[Bool, ExtGl, ExtGl, ExtGl]`. -/
structure RoFold3OutLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dOut idxOut : Nat) (kOut : CtorKey) (indBool : Src.CId) (dExt : Nat) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? dOut = some D ∧
    ∃ shB sh0 sh1 sh2 : Shape, D.ctors = [(kOut, [shB, sh0, sh1, sh2])] ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 0 shB = .base (.enum indBool) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dOut (.base (.enum indBool)) = false ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 1 sh0 = .base (.data dExt) ∧
      bigDataFieldNeedsPtr (bigFast P cert) dOut (.base (.data dExt)) = false ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 2 sh1 = .base (.data dExt) ∧
      bigDataFieldRep plan (bigFast P cert) dOut 0 3 sh2 = .base (.data dExt)
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idxOut]? = some e ∧ e.key = kOut ∧ e.arity = 4
  noPtr : (bigFast P cert).isPtrData dOut = false

def checkRoFold3OutLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dOut idxOut : Nat) (kOut : CtorKey) (indBool : Src.CId) (dExt : Nat) : Bool :=
  let fast := bigFast P cert
  (match cert.data? dOut with
   | some D =>
     match D.ctors with
     | [(k', [shB, sh0, sh1, sh2])] =>
       decide (k' = kOut) &&
       decide (bigDataFieldRep plan fast dOut 0 0 shB = .base (.enum indBool)) &&
       decide (bigDataFieldNeedsPtr fast dOut (.base (.enum indBool)) = false) &&
       decide (bigDataFieldRep plan fast dOut 0 1 sh0 = .base (.data dExt)) &&
       decide (bigDataFieldNeedsPtr fast dOut (.base (.data dExt)) = false) &&
       decide (bigDataFieldRep plan fast dOut 0 2 sh1 = .base (.data dExt)) &&
       decide (bigDataFieldRep plan fast dOut 0 3 sh2 = .base (.data dExt))
     | _ => false
   | none => false) &&
  (match P.ctors[idxOut]? with
   | some e => decide (e.key = kOut) && decide (e.arity = 4)
   | none => false) &&
  !fast.isPtrData dOut

theorem roFold3OutLayout_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dOut idxOut : Nat} {kOut : CtorKey} {indBool : Src.CId} {dExt : Nat}
    (h : checkRoFold3OutLayout P cert plan dOut idxOut kOut indBool dExt = true) :
    RoFold3OutLayout P cert plan dOut idxOut kOut indBool dExt := by
  unfold checkRoFold3OutLayout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hD, hR⟩, hP⟩ := h
  refine ⟨?_, ?_, hP⟩
  · split at hD
    · next D hd =>
      split at hD
      · next k' shB sh0 sh1 sh2 hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
        obtain ⟨⟨⟨⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hD
        exact ⟨D, hd, shB, sh0, sh1, sh2, hc, h0, h1, h2, h3, h4, h5⟩
      · cases hD
    · cases hD
  · split at hR
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
      exact ⟨e, he, hR.1, hR.2⟩
    · cases hR

theorem RoFold3OutLayout.btvr_mk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dOut idxOut : Nat} {kOut : CtorKey} {indBool : Src.CId} {dExt : Nat}
    (L : RoFold3OutLayout P cert plan dOut idxOut kOut indBool dExt) {h : Heap GLF}
    {cOut : CtorInfo} (hk : cOut.key = kOut)
    {vB v0 v1 v2 : Val} {wB w0 w1 w2 : SourceValue GLF}
    (rB : BTVR P cert plan (bigFast P cert) h (.base (.enum indBool)) vB wB)
    (r0 : BTVR P cert plan (bigFast P cert) h (.base (.data dExt)) v0 w0)
    (r1 : BTVR P cert plan (bigFast P cert) h (.base (.data dExt)) v1 w1)
    (r2 : BTVR P cert plan (bigFast P cert) h (.base (.data dExt)) v2 w2) :
    BTVR P cert plan (bigFast P cert) h (.base (.data dOut))
      (.ctor cOut [vB, v0, v1, v2])
      (.construct (dataQName dOut) (ctorNameOf idxOut kOut) [wB, w0, w1, w2]) := by
  obtain ⟨D, hD, shB, sh0, sh1, sh2, hc, fB, pB, f0, p0, f1, f2⟩ := L.data
  obtain ⟨e, he, hek, har⟩ := L.row
  rw [← hk]
  exact BTVR.dataVal (ci := 0) L.noPtr hD (by rw [hc, hk]; rfl) he (hek.trans hk.symm)
    (by simp [har]) (by simp [har])
    (.consInline (by rw [fB]; exact pB) (by rw [fB]; exact rB)
      (.consInline (by rw [f0]; exact p0) (by rw [f0]; exact r0)
        (.consInline (by rw [f1]; exact p0) (by rw [f1]; exact r1)
          (.consInline (by rw [f2]; exact p0) (by rw [f2]; exact r2) .nil))))

/-! ## Section 3: Aiur Operational Soundness (`encodeExt`, `roFold2Loop`, `roFold3Loop`) -/

section AiurEval

private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVarN {world : World GLF} {d : Nat} {env : Loc} {name : String}
    {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExprN world d [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := evalExprN_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem evalExprN_match_inv {world : World GLF} {d : Nat} {env : Loc}
    {scrut : Aiur.Generic.Expr GLF} {arms : List (Aiur.Generic.Pattern GLF × Aiur.Generic.Expr GLF)}
    {h h' : Heap GLF} {r : V}
    (ev : EvalExprN world d [] env (.matchValue scrut arms) h r h') :
    ∃ v hm bs armBody,
      EvalExprN world d [] env scrut h v hm ∧
      SourceSemantics.selectArm world [] hm v arms = .ok (some (bs, armBody)) ∧
      EvalExprN world d [] (bs ++ env) armBody hm r h' := by
  cases ev with
  | matchValue hv hsel hbr => exact ⟨_, _, _, _, hv, hsel, hbr⟩

private theorem evalLitMulVarN {world : World GLF} {d : Nat} {env : Loc} {c : GLF}
    {nm : String} {v : GLF} {r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == nm) = some (nm, .field v))
    (ev : EvalExprN world d [] env (.binary .mul (.literal c) (.var nm)) h r h') :
    r = .field (c * v) ∧ h' = h := by
  obtain ⟨_, _, _, evL, evR, hop⟩ := evalExprN_binary_inv ev
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
  obtain ⟨rfl, rfl⟩ := readVarN lookup evR
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

private theorem evalLin4N {world : World GLF} {d : Nat} {env : Loc} {n0 n1 n2 n3 : String}
    {v0 v1 v2 v3 : GLF} {r : V} {h h' : Heap GLF}
    (l0 : env.find? (·.1 == n0) = some (n0, .field v0))
    (l1 : env.find? (·.1 == n1) = some (n1, .field v1))
    (l2 : env.find? (·.1 == n2) = some (n2, .field v2))
    (l3 : env.find? (·.1 == n3) = some (n3, .field v3))
    (ev : EvalExprN world d [] env
      (.binary .add
        (.binary .add
          (.binary .add (.var n0) (.binary .mul (.literal (256 : GLF)) (.var n1)))
          (.binary .mul (.literal (65536 : GLF)) (.var n2)))
        (.binary .mul (.literal (16777216 : GLF)) (.var n3)))
      h r h') :
    r = .field (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) ∧ h' = h := by
  obtain ⟨_, _, _, e012, e3, hop3⟩ := evalExprN_binary_inv ev
  obtain ⟨_, _, _, e01, e2, hop2⟩ := evalExprN_binary_inv e012
  obtain ⟨_, _, _, e0, e1, hop1⟩ := evalExprN_binary_inv e01
  obtain ⟨rfl, rfl⟩ := readVarN l0 e0
  obtain ⟨rfl, rfl⟩ := evalLitMulVarN l1 e1
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨rfl, rfl⟩ := evalLitMulVarN l2 e2
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  obtain ⟨rfl, rfl⟩ := evalLitMulVarN l3 e3
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  exact ⟨rfl, rfl⟩

private theorem evalBinVarsN {world : World GLF} {d : Nat} {env : Loc}
    {op : Aiur.BinOp} {n1 n2 : String} {v1 v2 : GLF} {r : V} {h h' : Heap GLF}
    (l1 : env.find? (·.1 == n1) = some (n1, .field v1))
    (l2 : env.find? (·.1 == n2) = some (n2, .field v2))
    (ev : EvalExprN world d [] env (.binary op (.var n1) (.var n2)) h r h') :
    evalBinOp op (.field v1) (.field v2) = .ok r ∧ h' = h := by
  obtain ⟨_, _, _, e1, e2, hop⟩ := evalExprN_binary_inv ev
  obtain ⟨rfl, rfl⟩ := readVarN l1 e1
  obtain ⟨rfl, rfl⟩ := readVarN l2 e2
  exact ⟨hop, rfl⟩

private theorem call1VarN {world : World GLF} {d : Nat} {env : Loc} {fnName argName : String}
    {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == argName) = some (argName, v))
    (ev : EvalExprN world d [] env (.call fnName (some []) [.var argName]) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' fnName [v] h r h' := by
  obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons e0 t0 =>
  cases t0
  obtain ⟨rfl, rfl⟩ := readVarN lookup e0
  exact ⟨d', hlt, hcal⟩

private theorem qualifyName_encodeExt :
    Lower.qualifyName encodeExtName = qualified encodeExtName := by
  decide

private theorem qualifyName_glToField :
    Lower.qualifyName glToFieldName = glToFieldName := by
  decide

private theorem qualifyName_klimbsNil :
    Lower.qualifyName "KernelPrim::klimbs_nil" = "KernelPrim::klimbs_nil" := by
  decide

private theorem qualifyName_roFoldLoop (g : FunId) :
    Lower.qualifyName (roFoldLoopName (funName g)) = qualified (roFoldLoopName (funName g)) := by
  have hdig : ∀ n c, c ∈ Lower.natDigits n → c ≠ ':' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hc
      unfold Lower.natDigits at hc
      have hd : ∀ a, a < 10 → Nat.digitChar a ≠ ':' := by
        intro a ha
        have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ ':' := by decide
        exact this ⟨a, ha⟩
      split at hc
      · simp only [List.mem_singleton] at hc; subst hc; exact hd _ ‹_›
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hl | rfl
        · exact ih (n / 10) (by omega) c hl
        · exact hd _ (Nat.mod_lt n (by omega))
  have htoList : "_rofold_loop".toList =
      ['_', 'r', 'o', 'f', 'o', 'l', 'd', '_', 'l', 'o', 'o', 'p'] := rfl
  unfold Lower.qualifyName
  have hnc : Lower.hasDoubleColon (roFoldLoopName (funName g)).toList = false := by
    apply Lower.hasDoubleColon_false_of_no_colon
    intro c hc
    simp only [roFoldLoopName, funName, String.toList_append, String.toList_ofList, htoList,
      List.mem_append, List.mem_cons] at hc
    rcases hc with (rfl | hd) | hsf
    · decide
    · exact hdig g c hd
    · simp only [List.not_mem_nil, or_false] at hsf
      rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
  simp [hnc]

private theorem plain_encodeExtFn (extEnum extCtor : String) :
    Lower.isPlainExpr (encodeExtFn extEnum extCtor).body = true := by
  simp [encodeExtFn, fastEncodeExpr, Lower.matchE, Lower.callE, Lower.vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem plain_roFoldDecodeLaneWExpr (L : RoFoldAiurLayout) {cont : Lower.Expr}
    (hc : Lower.isPlainExpr cont = true) :
    Lower.isPlainExpr (roFoldDecodeLaneWExpr L cont) = true := by
  cases h : L.laneIsPtr <;>
    simp [roFoldDecodeLaneWExpr, h, Lower.matchE, Lower.letE, Lower.callE, Lower.litE, Lower.vE,
      Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms, hc]

private theorem plain_roFoldAccStepExpr (extEnum extCtor zVar a0 a1 a2 pfx : String)
    {cont : Lower.Expr} (hc : Lower.isPlainExpr cont = true) :
    Lower.isPlainExpr (roFoldAccStepExpr extEnum extCtor zVar a0 a1 a2 pfx cont) = true := by
  simp [roFoldAccStepExpr, Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms, hc]

private theorem plain_guardedRoFold2LoopBody (L : RoFoldAiurLayout) (loopName : String) :
    Lower.isPlainExpr (guardedRoFold2LoopBody L loopName) = true := by
  unfold guardedRoFold2LoopBody
  simp only [Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms, Bool.and_true, Bool.true_and]
  exact plain_roFoldDecodeLaneWExpr L
    (plain_roFoldAccStepExpr _ _ _ _ _ _ _
      (plain_roFoldAccStepExpr _ _ _ _ _ _ _ (by simp [Lower.isPlainExpr, Lower.isPlainList])))

private theorem plain_guardedRoFold3LoopBody (L : RoFoldAiurLayout) (loopName : String) :
    Lower.isPlainExpr (guardedRoFold3LoopBody L loopName) = true := by
  unfold guardedRoFold3LoopBody
  simp only [Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms, Bool.and_true, Bool.true_and]
  exact plain_roFoldDecodeLaneWExpr L
    (plain_roFoldAccStepExpr _ _ _ _ _ _ _
      (plain_roFoldAccStepExpr _ _ _ _ _ _ _
        (plain_roFoldAccStepExpr _ _ _ _ _ _ _ (by simp [Lower.isPlainExpr, Lower.isPlainList]))))

private theorem plain_guardedRoFold2Body (fnName px pz0 pz1 ws : String) :
    Lower.isPlainExpr (guardedRoFold2Body fnName px pz0 pz1 ws) = true := by
  simp [guardedRoFold2Body, Lower.callE, Lower.vE, Lower.litE, Lower.isPlainExpr, Lower.isPlainList]

private theorem plain_guardedRoFold3Body (fnName px pz0 pz1 pz2 ws : String) :
    Lower.isPlainExpr (guardedRoFold3Body fnName px pz0 pz1 pz2 ws) = true := by
  simp [guardedRoFold3Body, Lower.callE, Lower.vE, Lower.litE, Lower.isPlainExpr, Lower.isPlainList]

/-- Operational soundness of `_gl_encode_ext`: encodes 3 raw `GLF` values into an unboxed
`ExtGl` constructor value whose 3 limb pointers satisfy `RepLimbsC`. -/
theorem encodeExt_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    {dExt idxExt : Nat} {kExt : CtorKey}
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    {a0 a1 a2 : GLF} {out : V} {h h' : Heap GLF}
    (ev : EvalFn world (qualified encodeExtName) [.field a0, .field a1, .field a2] h out h') :
    ∃ p0 p1 p2 : V,
      Heap.Extends h h' ∧
      out = .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p0, p1, p2] ∧
      RepLimbsC h' a0.val p0 ∧ RepLimbsC h' a1.val p1 ∧ RepLimbsC h' a2.val p2 := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfEnc
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_encodeExtFn _ _) ev
  have hq :
      qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body =
      .construct (dataQName dExt) (some []) (ctorNameOf idxExt kExt)
        [qualifyExprF GLF (fastEncodeExpr (Lower.vE "c0")),
         qualifyExprF GLF (fastEncodeExpr (Lower.vE "c1")),
         qualifyExprF GLF (fastEncodeExpr (Lower.vE "c2"))] := by
    simp only [encodeExtFn, Lower.qualifyExprF, Lower.qualifyExpr,
      TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map, List.map_cons, List.map_nil,
      Option.map_some]
  rw [hq] at body
  have kc := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  cases body with
  | construct hargs =>
    cases hargs with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2
    obtain ⟨hext0, r0⟩ := fastEncodeVar_world agree kc (varName := "c0") (by rfl) e0
    obtain ⟨hext1, r1⟩ := fastEncodeVar_world agree kc (varName := "c1") (by rfl) e1
    obtain ⟨hext2, r2⟩ := fastEncodeVar_world agree kc (varName := "c2") (by rfl) e2
    refine ⟨_, _, _, hext0.trans (hext1.trans hext2), by simp [instanceName, Instance.symbol],
      KernelPrimSpec.repLimbsC_mono (hext1.trans hext2) r0,
      KernelPrimSpec.repLimbsC_mono hext2 r1, r2⟩

/-- Evaluation of `roFoldDecodeLaneWExpr` inside `EvalExprN`. -/
private theorem eval_roFoldDecodeLaneW {world : World GLF} {d : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {dByte idxByte dExt idxExt : Nat} {kByte kExt : CtorKey} {laneIsPtr : Bool}
    {L : RoFoldAiurLayout}
    (hB : L.byteEnum = dataName dByte ∧ L.byteCtor = ctorNameOf idxByte kByte)
    (hE : L.extEnum = dataName dExt ∧ L.extCtor = ctorNameOf idxExt kExt)
    (hLP : L.laneIsPtr = laneIsPtr)
    {env : Loc} {h h' : Heap GLF} {r : V} {cont : Lower.Expr}
    {b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 : Nat} {wLane wp0 wp1 wp2 : V}
    (hEnvLane : env.find? (·.1 == "_rf_lane") = some ("_rf_lane", wLane))
    (hLaneVal : if laneIsPtr then
        ∃ lAddr, wLane = .ptr (.enum (dataQName dByte)) lAddr ∧
          h[lAddr]? = some (.construct (dataQName dByte) (ctorNameOf idxByte kByte) [
            .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
            .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)])
      else
        wLane = .construct (dataQName dByte) (ctorNameOf idxByte kByte) [
          .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
          .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)])
    (hEnvW : env.find? (·.1 == "_rf_w") =
      some ("_rf_w", .construct (dataQName dExt) (ctorNameOf idxExt kExt) [wp0, wp1, wp2]))
    (rw0 : RepLimbs h w0 wp0) (rw1 : RepLimbs h w1 wp1) (rw2 : RepLimbs h w2 wp2)
    (ev : EvalExprN world d [] env (qualifyExprF GLF (roFoldDecodeLaneWExpr L cont)) h r h') :
    ∃ h1 : Heap GLF, Heap.Extends h h1 ∧
      let v : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
      let fw0 : GLF := (w0 : GLF)
      let fw1 : GLF := (w1 : GLF)
      let fw2 : GLF := (w2 : GLF)
      let env1 : Loc :=
        [("_rf_w12", .field (fw1 + fw2)), ("_rf_w02", .field (fw0 + fw2)),
         ("_rf_w01", .field (fw0 + fw1)),
         ("_rf_w2", .field fw2), ("_rf_w1", .field fw1), ("_rf_w0", .field fw0),
         ("_rf_w0p", wp0), ("_rf_w1p", wp1), ("_rf_w2p", wp2),
         ("_rf_v", .field v),
         ("_rf_hi", .field ((b4 : GLF) + 256 * (b5 : GLF) + 65536 * (b6 : GLF) + 16777216 * (b7 : GLF))),
         ("_rf_lo", .field ((b0 : GLF) + 256 * (b1 : GLF) + 65536 * (b2 : GLF) + 16777216 * (b3 : GLF))),
         ("_rf_b0", .field (b0 : GLF)), ("_rf_b1", .field (b1 : GLF)),
         ("_rf_b2", .field (b2 : GLF)), ("_rf_b3", .field (b3 : GLF)),
         ("_rf_b4", .field (b4 : GLF)), ("_rf_b5", .field (b5 : GLF)),
         ("_rf_b6", .field (b6 : GLF)), ("_rf_b7", .field (b7 : GLF))] ++ env
      EvalExprN world d [] env1 (qualifyExprF GLF cont) h1 r h' := by
  have hqual :
      qualifyExprF GLF (roFoldDecodeLaneWExpr L cont) =
      .matchValue (if laneIsPtr then .load (.var "_rf_lane") else .var "_rf_lane")
        [(.construct (.named (dataQName dByte) []) (ctorNameOf idxByte kByte)
            [.bind "_rf_b0", .bind "_rf_b1", .bind "_rf_b2", .bind "_rf_b3",
             .bind "_rf_b4", .bind "_rf_b5", .bind "_rf_b6", .bind "_rf_b7"],
          .letValue (.bind "_rf_lo")
            (.binary .add
              (.binary .add
                (.binary .add (.var "_rf_b0") (.binary .mul (.literal (256 : GLF)) (.var "_rf_b1")))
                (.binary .mul (.literal (65536 : GLF)) (.var "_rf_b2")))
              (.binary .mul (.literal (16777216 : GLF)) (.var "_rf_b3")))
            (.letValue (.bind "_rf_hi")
              (.binary .add
                (.binary .add
                  (.binary .add (.var "_rf_b4") (.binary .mul (.literal (256 : GLF)) (.var "_rf_b5")))
                  (.binary .mul (.literal (65536 : GLF)) (.var "_rf_b6")))
                (.binary .mul (.literal (16777216 : GLF)) (.var "_rf_b7")))
              (.letValue (.bind "_rf_v")
                (.binary .add (.var "_rf_lo") (.binary .mul (.literal (4294967296 : GLF)) (.var "_rf_hi")))
                (.matchValue (.var "_rf_w")
                  [(.construct (.named (dataQName dExt) []) (ctorNameOf idxExt kExt)
                      [.bind "_rf_w0p", .bind "_rf_w1p", .bind "_rf_w2p"],
                    .letValue (.bind "_rf_w0") (.call glToFieldName (some []) [.var "_rf_w0p"])
                      (.letValue (.bind "_rf_w1") (.call glToFieldName (some []) [.var "_rf_w1p"])
                        (.letValue (.bind "_rf_w2") (.call glToFieldName (some []) [.var "_rf_w2p"])
                          (.letValue (.bind "_rf_w01") (.binary .add (.var "_rf_w0") (.var "_rf_w1"))
                            (.letValue (.bind "_rf_w02") (.binary .add (.var "_rf_w0") (.var "_rf_w2"))
                              (.letValue (.bind "_rf_w12") (.binary .add (.var "_rf_w1") (.var "_rf_w2"))
                                (qualifyExprF GLF cont)))))))]))))] := by
    cases laneIsPtr <;>
      simp only [roFoldDecodeLaneWExpr, hB.1, hB.2, hE.1, hE.2, hLP,
        Lower.matchE, Lower.letE, Lower.callE, Lower.litE, Lower.vE,
        Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
        TypedBackward.qualifyName_dataName, qualifyName_glToField,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
        Option.map_some, ↓reduceIte, Bool.false_eq_true]
    all_goals rfl
  rw [hqual] at ev
  obtain ⟨vscr, hscr, bsB, armB, evScr, hselB, evArmB⟩ := evalExprN_match_inv ev
  have hscrEq : vscr = .construct (dataQName dByte) (ctorNameOf idxByte kByte) [
      .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
      .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)] ∧ hscr = h := by
    cases laneIsPtr
    · simp only [Bool.false_eq_true, ↓reduceIte] at evScr hLaneVal
      subst hLaneVal
      exact readVarN hEnvLane evScr
    · simp only [↓reduceIte] at evScr hLaneVal
      obtain ⟨lAddr, rfl, hget⟩ := hLaneVal
      obtain ⟨vptr, evPtr, hld⟩ := evalExprN_load_inv evScr
      obtain ⟨rfl, rfl⟩ := readVarN hEnvLane evPtr
      simp [loadValue, hget] at hld
      exact ⟨hld.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := hscrEq
  rcases Blake3Spec.selectArm_cons_inv hselB with ⟨hmatchB, rfl⟩ | ⟨_, hnil⟩
  · have hctorB : constructorName [] (.named (dataQName dByte) []) = dataQName dByte := by
      simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, Instance.symbol]
    simp [World.matchPattern, matchPatternWith, hctorB, matchListWith,
      bind, Except.bind, pure, Except.pure] at hmatchB
    subst hmatchB
    obtain ⟨vlo, hlo, evLo, ev1⟩ := evalExprN_let_bind_inv evArmB
    obtain ⟨rfl, rfl⟩ := evalLin4N (by rfl) (by rfl) (by rfl) (by rfl) evLo
    obtain ⟨vhi, hhi, evHi, ev2⟩ := evalExprN_let_bind_inv ev1
    obtain ⟨rfl, rfl⟩ := evalLin4N (by rfl) (by rfl) (by rfl) (by rfl) evHi
    obtain ⟨vv, hv, evV, ev3⟩ := evalExprN_let_bind_inv ev2
    obtain ⟨_, _, _, evLoV, evMulHi, hopV⟩ := evalExprN_binary_inv evV
    obtain ⟨rfl, rfl⟩ := readVarN (by rfl) evLoV
    obtain ⟨rfl, rfl⟩ := evalLitMulVarN (by rfl) evMulHi
    simp only [evalBinOp, Except.ok.injEq] at hopV; subst hopV
    have hvEq :
        ((b0 : GLF) + 256 * (b1 : GLF) + 65536 * (b2 : GLF) + 16777216 * (b3 : GLF) +
          4294967296 * ((b4 : GLF) + 256 * (b5 : GLF) + 65536 * (b6 : GLF) + 16777216 * (b7 : GLF))) =
        ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF) := by
      simp only [glValBytesNat, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hvEq] at ev3
    obtain ⟨vw, hw, bsW, armW, evW, hselW, evArmW⟩ := evalExprN_match_inv ev3
    obtain ⟨rfl, rfl⟩ := readVarN (by simpa [List.find?] using hEnvW) evW
    rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmatchW, rfl⟩ | ⟨_, hnilW⟩
    · have hctorE : constructorName [] (.named (dataQName dExt) []) = dataQName dExt := by
        simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, Instance.symbol]
      simp [World.matchPattern, matchPatternWith, hctorE, matchListWith,
        bind, Except.bind, pure, Except.pure] at hmatchW
      subst hmatchW
      obtain ⟨vw0, hw0, evW0, ev4⟩ := evalExprN_let_bind_inv evArmW
      obtain ⟨_, _, calW0⟩ := call1VarN (by rfl) evW0
      obtain ⟨rfl, hext0⟩ := toField_world agree kw gw rw0 calW0.toEvalFn
      obtain ⟨vw1, hw1, evW1, ev5⟩ := evalExprN_let_bind_inv ev4
      obtain ⟨_, _, calW1⟩ := call1VarN (by rfl) evW1
      obtain ⟨rfl, hext1⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono hext0 rw1) calW1.toEvalFn
      obtain ⟨vw2, hw2, evW2, ev6⟩ := evalExprN_let_bind_inv ev5
      obtain ⟨_, _, calW2⟩ := call1VarN (by rfl) evW2
      obtain ⟨rfl, hext2⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono (hext0.trans hext1) rw2) calW2.toEvalFn
      obtain ⟨vw01, hw01, evW01, ev7⟩ := evalExprN_let_bind_inv ev6
      obtain ⟨hop01, rfl⟩ := evalBinVarsN (by rfl) (by rfl) evW01
      simp only [evalBinOp, Except.ok.injEq] at hop01; subst hop01
      obtain ⟨vw02, hw02, evW02, ev8⟩ := evalExprN_let_bind_inv ev7
      obtain ⟨hop02, rfl⟩ := evalBinVarsN (by rfl) (by rfl) evW02
      simp only [evalBinOp, Except.ok.injEq] at hop02; subst hop02
      obtain ⟨vw12, hw12, evW12, ev9⟩ := evalExprN_let_bind_inv ev8
      obtain ⟨hop12, rfl⟩ := evalBinVarsN (by rfl) (by rfl) evW12
      simp only [evalBinOp, Except.ok.injEq] at hop12; subst hop12
      exact ⟨_, hext0.trans (hext1.trans hext2), ev9⟩
    · exact False.elim (Blake3Spec.selectArm_nil_inv hnilW)
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-- Evaluation of one `roFoldAccStepExpr` inside `EvalExprN`. -/
private def accStepSufs : List String :=
  ["_n2", "_n1", "_n0", "_m12", "_m02", "_m01", "_v2", "_v1", "_v0",
   "_d0", "_z2", "_z1", "_z0", "_z0p", "_z1p", "_z2p"]

private theorem eval_roFoldAccStep {world : World GLF} {d : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {dExt idxExt : Nat} {kExt : CtorKey}
    {zVar a0 a1 a2 pfx : String}
    (hFresh : ∀ nm ∈ ["_rf_v", "_rf_w0", "_rf_w1", "_rf_w2", "_rf_w01", "_rf_w02", "_rf_w12",
                      a0, a1, a2],
      ∀ suf ∈ accStepSufs, nm ≠ pfx ++ suf)
    {env : Loc} {h h' : Heap GLF} {r : V} {cont : Lower.Expr}
    {z0 z1 z2 : Nat} {zp0 zp1 zp2 : V} {v fw0 fw1 fw2 acc0 acc1 acc2 : GLF}
    (hEnvZ : env.find? (·.1 == zVar) =
      some (zVar, .construct (dataQName dExt) (ctorNameOf idxExt kExt) [zp0, zp1, zp2]))
    (hEnvV : env.find? (·.1 == "_rf_v") = some ("_rf_v", .field v))
    (hEnvW0 : env.find? (·.1 == "_rf_w0") = some ("_rf_w0", .field fw0))
    (hEnvW1 : env.find? (·.1 == "_rf_w1") = some ("_rf_w1", .field fw1))
    (hEnvW2 : env.find? (·.1 == "_rf_w2") = some ("_rf_w2", .field fw2))
    (hEnvW01 : env.find? (·.1 == "_rf_w01") = some ("_rf_w01", .field (fw0 + fw1)))
    (hEnvW02 : env.find? (·.1 == "_rf_w02") = some ("_rf_w02", .field (fw0 + fw2)))
    (hEnvW12 : env.find? (·.1 == "_rf_w12") = some ("_rf_w12", .field (fw1 + fw2)))
    (hEnvA0 : env.find? (·.1 == a0) = some (a0, .field acc0))
    (hEnvA1 : env.find? (·.1 == a1) = some (a1, .field acc1))
    (hEnvA2 : env.find? (·.1 == a2) = some (a2, .field acc2))
    (rz0 : RepLimbs h z0 zp0) (rz1 : RepLimbs h z1 zp1) (rz2 : RepLimbs h z2 zp2)
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF (roFoldAccStepExpr (dataName dExt) (ctorNameOf idxExt kExt) zVar a0 a1 a2 pfx cont))
      h r h') :
    ∃ (h1 : Heap GLF) (env1 : Loc),
      Heap.Extends h h1 ∧
      (let st := extValStep (fw0, fw1, fw2) ((z0 : GLF), (z1 : GLF), (z2 : GLF)) v
       env1.find? (·.1 == pfx ++ "_n0") = some (pfx ++ "_n0", .field (acc0 + st.1)) ∧
       env1.find? (·.1 == pfx ++ "_n1") = some (pfx ++ "_n1", .field (acc1 + st.2.1)) ∧
       env1.find? (·.1 == pfx ++ "_n2") = some (pfx ++ "_n2", .field (acc2 + st.2.2)) ∧
       (∀ nm, (∀ suf ∈ accStepSufs, nm ≠ pfx ++ suf) →
         env1.find? (·.1 == nm) = env.find? (·.1 == nm))) ∧
      EvalExprN world d [] env1 (qualifyExprF GLF cont) h1 r h' := by
  simp only [roFoldAccStepExpr, Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    TypedBackward.qualifyName_dataName, qualifyName_glToField,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some] at ev
  obtain ⟨vz, hz, bsZ, armZ, evZ, hselZ, evArmZ⟩ := evalExprN_match_inv ev
  obtain ⟨rfl, rfl⟩ := readVarN hEnvZ evZ
  rcases Blake3Spec.selectArm_cons_inv hselZ with ⟨hmatchZ, rfl⟩ | ⟨_, hnil⟩
  · have hctorE : constructorName [] (.named (dataQName dExt) []) = dataQName dExt := by
      simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, Instance.symbol]
    simp [World.matchPattern, matchPatternWith, hctorE, matchListWith,
      bind, Except.bind, pure, Except.pure] at hmatchZ
    subst hmatchZ
    have hSufNe : ∀ (s1 s2 : String), s1 ≠ s2 → pfx ++ s1 ≠ pfx ++ s2 := by
      intro s1 s2 hne heq
      have := congrArg String.toList heq
      simp only [String.toList_append, List.append_cancel_left_eq] at this
      exact hne (String.ext this)
    have stepFind : ∀ (k : String) (x : V) (l : Loc) (target : String),
        target ≠ k → ((k, x) :: l).find? (·.1 == target) = l.find? (·.1 == target) := by
      intro k x l target hne
      simp [List.find?, beq_eq_false_iff_ne.mpr hne.symm]
    have skipAll : ∀ (nm : String) (l : Loc) (xs : List (String × V)),
        (∀ p ∈ xs, ∃ suf ∈ accStepSufs, p.1 = pfx ++ suf) →
        (∀ suf ∈ accStepSufs, nm ≠ pfx ++ suf) →
        (xs ++ l).find? (·.1 == nm) = l.find? (·.1 == nm) := by
      intro nm l xs hxs hnm
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        obtain ⟨suf, hsuf, hp⟩ := hxs p List.mem_cons_self
        rw [List.cons_append, stepFind _ _ _ _ (hp ▸ hnm suf hsuf)]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
    have findOuter : ∀ (nm : String) (val : V) (xs : List (String × V)),
        nm ∈ ["_rf_v", "_rf_w0", "_rf_w1", "_rf_w2", "_rf_w01", "_rf_w02", "_rf_w12", a0, a1, a2] →
        env.find? (·.1 == nm) = some (nm, val) →
        (∀ p ∈ xs, ∃ suf ∈ accStepSufs, p.1 = pfx ++ suf) →
        (xs ++ env).find? (·.1 == nm) = some (nm, val) := by
      intro nm val xs hmem hfind hxs
      rw [skipAll nm env xs hxs (hFresh nm hmem), hfind]
    have mkxs : ∀ (s : String) {x : V} {xs : List (String × V)},
        s ∈ accStepSufs →
        (∀ p ∈ xs, ∃ suf ∈ accStepSufs, p.1 = pfx ++ suf) →
        ∀ p ∈ ((pfx ++ s, x) :: xs), ∃ suf ∈ accStepSufs, p.1 = pfx ++ suf := by
      intro s x xs hs hxs p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨s, hs, rfl⟩
      · exact hxs p hp'
    have hxs0 : ∀ p ∈ [(pfx ++ "_z0p", zp0), (pfx ++ "_z1p", zp1), (pfx ++ "_z2p", zp2)],
        ∃ suf ∈ accStepSufs, p.1 = pfx ++ suf := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨_, by simp [accStepSufs], rfl⟩
    obtain ⟨vz0, hz0, evZ0, e1⟩ := evalExprN_let_bind_inv evArmZ
    obtain ⟨_, _, calZ0⟩ := call1VarN (v := zp0) (by simp) evZ0
    obtain ⟨rfl, hext0⟩ := toField_world agree kw gw rz0 calZ0.toEvalFn
    obtain ⟨vz1, hz1, evZ1, e2⟩ := evalExprN_let_bind_inv e1
    obtain ⟨_, _, calZ1⟩ := call1VarN (v := zp1)
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_z0" "_z1p" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z0p" "_z1p" (by decide))]) evZ1
    obtain ⟨rfl, hext1⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono hext0 rz1) calZ1.toEvalFn
    obtain ⟨vz2, hz2, evZ2, e3⟩ := evalExprN_let_bind_inv e2
    obtain ⟨_, _, calZ2⟩ := call1VarN (v := zp2)
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_z1" "_z2p" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z0" "_z2p" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z0p" "_z2p" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z1p" "_z2p" (by decide))]) evZ2
    obtain ⟨rfl, hext2⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono (hext0.trans hext1) rz2) calZ2.toEvalFn
    have hxs3 := mkxs "_z2" (x := .field (z2 : GLF)) (by simp [accStepSufs])
      (mkxs "_z1" (x := .field (z1 : GLF)) (by simp [accStepSufs])
        (mkxs "_z0" (x := .field (z0 : GLF)) (by simp [accStepSufs]) hxs0))
    obtain ⟨vd0, hd0, evD0, e4⟩ := evalExprN_let_bind_inv e3
    obtain ⟨hopD0, rfl⟩ := evalBinVarsN (v1 := (z0 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_z2" "_z0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z1" "_z0" (by decide))])
      (findOuter "_rf_v" (.field v) _ (by simp) hEnvV hxs3) evD0
    simp only [evalBinOp, Except.ok.injEq] at hopD0; subst hopD0
    have hxs4 := mkxs "_d0" (x := .field ((z0 : GLF) - v)) (by simp [accStepSufs]) hxs3
    obtain ⟨vv0, hv0, evV0, e5⟩ := evalExprN_let_bind_inv e4
    obtain ⟨hopV0, rfl⟩ := evalBinVarsN (v2 := (z0 : GLF) - v)
      (findOuter "_rf_w0" (.field fw0) _ (by simp) hEnvW0 hxs4)
      (by simp) evV0
    simp only [evalBinOp, Except.ok.injEq] at hopV0; subst hopV0
    have hxs5 := mkxs "_v0" (x := .field (fw0 * ((z0 : GLF) - v))) (by simp [accStepSufs]) hxs4
    obtain ⟨vv1, hv1, evV1, e6⟩ := evalExprN_let_bind_inv e5
    obtain ⟨hopV1, rfl⟩ := evalBinVarsN (v2 := (z1 : GLF))
      (findOuter "_rf_w1" (.field fw1) _ (by simp) hEnvW1 hxs5)
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_d0" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z2" "_z1" (by decide))]) evV1
    simp only [evalBinOp, Except.ok.injEq] at hopV1; subst hopV1
    have hxs6 := mkxs "_v1" (x := .field (fw1 * (z1 : GLF))) (by simp [accStepSufs]) hxs5
    obtain ⟨vv2, hv2, evV2, e7⟩ := evalExprN_let_bind_inv e6
    obtain ⟨hopV2, rfl⟩ := evalBinVarsN (v2 := (z2 : GLF))
      (findOuter "_rf_w2" (.field fw2) _ (by simp) hEnvW2 hxs6)
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_d0" "_z2" (by decide))]) evV2
    simp only [evalBinOp, Except.ok.injEq] at hopV2; subst hopV2
    have hxs7 := mkxs "_v2" (x := .field (fw2 * (z2 : GLF))) (by simp [accStepSufs]) hxs6
    obtain ⟨vm01, hm01, evM01, e8⟩ := evalExprN_let_bind_inv e7
    obtain ⟨_, _, _, evM01a, evV1b, hopM01⟩ := evalExprN_binary_inv evM01
    obtain ⟨_, _, _, evM01b, evV0b, hopM01a⟩ := evalExprN_binary_inv evM01a
    obtain ⟨_, _, _, evW01, evD0Z1, hopM01b⟩ := evalExprN_binary_inv evM01b
    obtain ⟨rfl, rfl⟩ := readVarN (findOuter "_rf_w01" (.field (fw0 + fw1)) _ (by simp) hEnvW01 hxs7) evW01
    obtain ⟨hopD0Z1, rfl⟩ := evalBinVarsN (v1 := (z0 : GLF) - v) (v2 := (z1 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_d0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_d0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_d0" (by decide))])
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_d0" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z2" "_z1" (by decide))]) evD0Z1
    simp only [evalBinOp, Except.ok.injEq] at hopD0Z1; subst hopD0Z1
    simp only [evalBinOp, Except.ok.injEq] at hopM01b; subst hopM01b
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw0 * ((z0 : GLF) - v)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_v0" (by decide))]) evV0b
    simp only [evalBinOp, Except.ok.injEq] at hopM01a; subst hopM01a
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw1 * (z1 : GLF)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_v1" (by decide))]) evV1b
    simp only [evalBinOp, Except.ok.injEq] at hopM01; subst hopM01
    have hxs8 := mkxs "_m01" (x := .field ((fw0 + fw1) * (((z0 : GLF) - v) + (z1 : GLF)) - fw0 * ((z0 : GLF) - v) - fw1 * (z1 : GLF))) (by simp [accStepSufs]) hxs7
    obtain ⟨vm02, hm02, evM02, e9⟩ := evalExprN_let_bind_inv e8
    obtain ⟨_, _, _, evM02a, evV2b, hopM02⟩ := evalExprN_binary_inv evM02
    obtain ⟨_, _, _, evM02b, evV0c, hopM02a⟩ := evalExprN_binary_inv evM02a
    obtain ⟨_, _, _, evW02, evD0Z2, hopM02b⟩ := evalExprN_binary_inv evM02b
    obtain ⟨rfl, rfl⟩ := readVarN (findOuter "_rf_w02" (.field (fw0 + fw2)) _ (by simp) hEnvW02 hxs8) evW02
    obtain ⟨hopD0Z2, rfl⟩ := evalBinVarsN (v1 := (z0 : GLF) - v) (v2 := (z2 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_d0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_d0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_d0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_d0" (by decide))])
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_d0" "_z2" (by decide))]) evD0Z2
    simp only [evalBinOp, Except.ok.injEq] at hopD0Z2; subst hopD0Z2
    simp only [evalBinOp, Except.ok.injEq] at hopM02b; subst hopM02b
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw0 * ((z0 : GLF) - v)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_v0" (by decide))]) evV0c
    simp only [evalBinOp, Except.ok.injEq] at hopM02a; subst hopM02a
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw2 * (z2 : GLF)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v2" (by decide))]) evV2b
    simp only [evalBinOp, Except.ok.injEq] at hopM02; subst hopM02
    have hxs9 := mkxs "_m02" (x := .field ((fw0 + fw2) * (((z0 : GLF) - v) + (z2 : GLF)) - fw0 * ((z0 : GLF) - v) - fw2 * (z2 : GLF))) (by simp [accStepSufs]) hxs8
    obtain ⟨vm12, hm12, evM12, e10⟩ := evalExprN_let_bind_inv e9
    obtain ⟨_, _, _, evM12a, evV2c, hopM12⟩ := evalExprN_binary_inv evM12
    obtain ⟨_, _, _, evM12b, evV1c, hopM12a⟩ := evalExprN_binary_inv evM12a
    obtain ⟨_, _, _, evW12, evZ1Z2, hopM12b⟩ := evalExprN_binary_inv evM12b
    obtain ⟨rfl, rfl⟩ := readVarN (findOuter "_rf_w12" (.field (fw1 + fw2)) _ (by simp) hEnvW12 hxs9) evW12
    obtain ⟨hopZ1Z2, rfl⟩ := evalBinVarsN (v1 := (z1 : GLF)) (v2 := (z2 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_d0" "_z1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_z2" "_z1" (by decide))])
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v0" "_z2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_d0" "_z2" (by decide))]) evZ1Z2
    simp only [evalBinOp, Except.ok.injEq] at hopZ1Z2; subst hopZ1Z2
    simp only [evalBinOp, Except.ok.injEq] at hopM12b; subst hopM12b
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw1 * (z1 : GLF)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_v1" (by decide))]) evV1c
    simp only [evalBinOp, Except.ok.injEq] at hopM12a; subst hopM12a
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw2 * (z2 : GLF)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v2" (by decide))]) evV2c
    simp only [evalBinOp, Except.ok.injEq] at hopM12; subst hopM12
    have hxs10 := mkxs "_m12" (x := .field ((fw1 + fw2) * ((z1 : GLF) + (z2 : GLF)) - fw1 * (z1 : GLF) - fw2 * (z2 : GLF))) (by simp [accStepSufs]) hxs9
    obtain ⟨vn0, hn0, evN0, e11⟩ := evalExprN_let_bind_inv e10
    obtain ⟨_, _, _, evA0, evP0, hopN0⟩ := evalExprN_binary_inv evN0
    obtain ⟨rfl, rfl⟩ := readVarN (findOuter a0 (.field acc0) _ (by simp) hEnvA0 hxs10) evA0
    obtain ⟨hopP0, rfl⟩ := evalBinVarsN
      (v1 := fw0 * ((z0 : GLF) - v))
      (v2 := (fw1 + fw2) * ((z1 : GLF) + (z2 : GLF)) - fw1 * (z1 : GLF) - fw2 * (z2 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_m12" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_v0" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v1" "_v0" (by decide))])
      (by simp [List.find?]) evP0
    simp only [evalBinOp, Except.ok.injEq] at hopP0; subst hopP0
    simp only [evalBinOp, Except.ok.injEq] at hopN0; subst hopN0
    have hxs11 := mkxs "_n0" (x := .field (acc0 + (fw0 * ((z0 : GLF) - v) + ((fw1 + fw2) * ((z1 : GLF) + (z2 : GLF)) - fw1 * (z1 : GLF) - fw2 * (z2 : GLF))))) (by simp [accStepSufs]) hxs10
    obtain ⟨vn1, hn1, evN1, e12⟩ := evalExprN_let_bind_inv e11
    obtain ⟨_, _, _, evA1, evP1, hopN1⟩ := evalExprN_binary_inv evN1
    obtain ⟨rfl, rfl⟩ := readVarN (findOuter a1 (.field acc1) _ (by simp) hEnvA1 hxs11) evA1
    obtain ⟨_, _, _, evP1a, evV2d, hopP1⟩ := evalExprN_binary_inv evP1
    obtain ⟨hopP1a, rfl⟩ := evalBinVarsN
      (v1 := (fw0 + fw1) * (((z0 : GLF) - v) + (z1 : GLF)) - fw0 * ((z0 : GLF) - v) - fw1 * (z1 : GLF))
      (v2 := (fw1 + fw2) * ((z1 : GLF) + (z2 : GLF)) - fw1 * (z1 : GLF) - fw2 * (z2 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n0" "_m01" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m12" "_m01" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_m01" (by decide))])
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n0" "_m12" (by decide))]) evP1a
    simp only [evalBinOp, Except.ok.injEq] at hopP1a; subst hopP1a
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw2 * (z2 : GLF)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n0" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m12" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v2" (by decide))]) evV2d
    simp only [evalBinOp, Except.ok.injEq] at hopP1; subst hopP1
    simp only [evalBinOp, Except.ok.injEq] at hopN1; subst hopN1
    have hxs12 := mkxs "_n1" (x := .field (acc1 + (((fw0 + fw1) * (((z0 : GLF) - v) + (z1 : GLF)) - fw0 * ((z0 : GLF) - v) - fw1 * (z1 : GLF)) + ((fw1 + fw2) * ((z1 : GLF) + (z2 : GLF)) - fw1 * (z1 : GLF) - fw2 * (z2 : GLF)) + fw2 * (z2 : GLF)))) (by simp [accStepSufs]) hxs11
    obtain ⟨vn2, hn2, evN2, e13⟩ := evalExprN_let_bind_inv e12
    obtain ⟨_, _, _, evA2, evP2, hopN2⟩ := evalExprN_binary_inv evN2
    obtain ⟨rfl, rfl⟩ := readVarN (findOuter a2 (.field acc2) _ (by simp) hEnvA2 hxs12) evA2
    obtain ⟨_, _, _, evP2a, evV2e, hopP2⟩ := evalExprN_binary_inv evP2
    obtain ⟨hopP2a, rfl⟩ := evalBinVarsN
      (v1 := (fw0 + fw2) * (((z0 : GLF) - v) + (z2 : GLF)) - fw0 * ((z0 : GLF) - v) - fw2 * (z2 : GLF))
      (v2 := fw1 * (z1 : GLF))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n1" "_m02" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_n0" "_m02" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m12" "_m02" (by decide))])
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n1" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_n0" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m12" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v1" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_v2" "_v1" (by decide))]) evP2a
    simp only [evalBinOp, Except.ok.injEq] at hopP2a; subst hopP2a
    obtain ⟨rfl, rfl⟩ := readVarN (v := .field (fw2 * (z2 : GLF)))
      (by simp [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n1" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_n0" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m12" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m02" "_v2" (by decide)),
                beq_eq_false_iff_ne.mpr (hSufNe "_m01" "_v2" (by decide))]) evV2e
    simp only [evalBinOp, Except.ok.injEq] at hopP2; subst hopP2
    simp only [evalBinOp, Except.ok.injEq] at hopN2; subst hopN2
    have hxs13 := mkxs "_n2" (x := .field (acc2 + (((fw0 + fw2) * (((z0 : GLF) - v) + (z2 : GLF)) - fw0 * ((z0 : GLF) - v) - fw2 * (z2 : GLF)) + fw1 * (z1 : GLF) + fw2 * (z2 : GLF)))) (by simp [accStepSufs]) hxs12
    have hK := karatsuba_eq_extMul fw0 fw1 fw2 ((z0 : GLF) - v) (z1 : GLF) (z2 : GLF)
    refine ⟨_, _, hext0.trans (hext1.trans hext2), ⟨?_, ?_, ?_, ?_⟩, e13⟩
    · simp only [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n2" "_n0" (by decide)),
        beq_eq_false_iff_ne.mpr (hSufNe "_n1" "_n0" (by decide)), beq_self_eq_true, extValStep, extValMul]
      congr 2; rw [hK.1]
    · simp only [List.find?, beq_eq_false_iff_ne.mpr (hSufNe "_n2" "_n1" (by decide)),
        beq_self_eq_true, extValStep, extValMul]
      congr 2; rw [hK.2.1]
    · simp only [List.find?, beq_self_eq_true, extValStep, extValMul]
      congr 2; rw [hK.2.2]
    · intro nm hnm
      exact skipAll nm env _ hxs13 hnm
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-! ### Section 3b: Tail-Recursive Loop & Wrapper Operational Contracts -/

/-- Assemble the Aiur layout strings corresponding to the typed `ShapeCert` indices. -/
def roFoldAiurLayoutOf
    (dUList idxUNil idxUCons : Nat) (kUNil kUCons : CtorKey) (laneIsPtr : Bool)
    (dByte idxByte : Nat) (kByte : CtorKey)
    (dEList idxENil idxECons : Nat) (kENil kECons : CtorKey)
    (dExt idxExt : Nat) (kExt : CtorKey)
    (indBool : Src.CId) (idxFalse idxTrue : Nat) (kFalse kTrue : CtorKey)
    (dOut idxOut : Nat) (kOut : CtorKey) : RoFoldAiurLayout :=
  { u64ListEnum := dataName dUList
    u64ListNil  := ctorNameOf idxUNil kUNil
    u64ListCons := ctorNameOf idxUCons kUCons
    laneIsPtr   := laneIsPtr
    byteEnum    := dataName dByte
    byteCtor    := ctorNameOf idxByte kByte
    extListEnum := dataName dEList
    extListNil  := ctorNameOf idxENil kENil
    extListCons := ctorNameOf idxECons kECons
    extEnum     := dataName dExt
    extCtor     := ctorNameOf idxExt kExt
    boolEnum    := enumName indBool
    boolFalse   := ctorNameOf idxFalse kFalse
    boolTrue    := ctorNameOf idxTrue kTrue
    outEnum     := dataName dOut
    outCtor     := ctorNameOf idxOut kOut }

private theorem ne_append_of_nth {s pfx suf : String} (i : Nat)
    (hi : i < pfx.toList.length) (h : s.toList[i]? ≠ pfx.toList[i]?) :
    s ≠ pfx ++ suf := by
  intro heq; subst heq
  rw [String.toList_append, List.getElem?_append_left hi] at h
  exact h rfl

private theorem p0_fresh :
    ∀ nm ∈ ["_rf_v", "_rf_w0", "_rf_w1", "_rf_w2", "_rf_w01", "_rf_w02", "_rf_w12",
            "_rf_a00", "_rf_a01", "_rf_a02"],
      ∀ suf ∈ accStepSufs, nm ≠ "_rf_p0" ++ suf := by
  intro nm hnm suf _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ne_append_of_nth 4 (by simp) (by simp)

private theorem p1_fresh :
    ∀ nm ∈ ["_rf_v", "_rf_w0", "_rf_w1", "_rf_w2", "_rf_w01", "_rf_w02", "_rf_w12",
            "_rf_a10", "_rf_a11", "_rf_a12"],
      ∀ suf ∈ accStepSufs, nm ≠ "_rf_p1" ++ suf := by
  intro nm hnm suf _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ne_append_of_nth 4 (by simp) (by simp)

private theorem p2_fresh :
    ∀ nm ∈ ["_rf_v", "_rf_w0", "_rf_w1", "_rf_w2", "_rf_w01", "_rf_w02", "_rf_w12",
            "_rf_a20", "_rf_a21", "_rf_a22"],
      ∀ suf ∈ accStepSufs, nm ≠ "_rf_p2" ++ suf := by
  intro nm hnm suf _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ne_append_of_nth 4 (by simp) (by simp)

private theorem ne_p_nth4 {s pfx : String}
    (hi : 4 < pfx.toList.length) (h : s.toList[4]? ≠ pfx.toList[4]?) :
    ∀ suf ∈ accStepSufs, s ≠ pfx ++ suf :=
  fun _ _ => ne_append_of_nth 4 hi h

private theorem ne_p_nth5 {s pfx : String}
    (hi : 5 < pfx.toList.length) (h : s.toList[5]? ≠ pfx.toList[5]?) :
    ∀ suf ∈ accStepSufs, s ≠ pfx ++ suf :=
  fun _ _ => ne_append_of_nth 5 hi h

private theorem eval_match_u64List {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {d : Nat}
    {dUList ciUNil ciUCons idxUNil idxUCons : Nat} {kUNil kUCons : CtorKey}
    {dByte idxByte : Nat} {kByte : CtorKey} {laneIsPtr : Bool}
    (LU : U64ListLayout P cert plan dUList ciUNil ciUCons idxUNil idxUCons kUNil kUCons
      dByte idxByte kByte laneIsPtr)
    {env : Loc} {varName hVar tVar : String} {v : Val} {w r : V} {h h' : Heap GLF}
    {eNil eCons : Lower.Expr}
    (hEnv : env.find? (·.1 == varName) = some (varName, w))
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data dUList)) v w)
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF (Lower.matchE (.load (Lower.vE varName))
        [(.construct (.named (dataName dUList) []) (ctorNameOf idxUNil kUNil) [], eNil),
         (.construct (.named (dataName dUList) []) (ctorNameOf idxUCons kUCons)
            [.bind hVar, .bind tVar], eCons)])) h r h') :
    (∃ cu : CtorInfo, cu.key = kUNil ∧ v = .ctor cu [] ∧
      EvalExprN world d [] env (qualifyExprF GLF eNil) h r h') ∨
    (∃ (cu cB : CtorInfo) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (vT : Val) (wLane wT : V),
      cu.key = kUCons ∧ cB.key = kByte ∧
      v = .ctor cu [.ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                              .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)], vT] ∧
      (if laneIsPtr then
         ∃ lAddr, wLane = .ptr (.enum (dataQName dByte)) lAddr ∧
           h[lAddr]? = some (.construct (dataQName dByte) (ctorNameOf idxByte kByte) [
             .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
             .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)])
       else
         wLane = .construct (dataQName dByte) (ctorNameOf idxByte kByte) [
           .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
           .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)]) ∧
      BTVR P cert plan (bigFast P cert) h (.base (.data dUList)) vT wT ∧
      EvalExprN world d [] ((hVar, wLane) :: (tVar, wT) :: env)
        (qualifyExprF GLF eCons) h r h') := by
  have hqual :
      qualifyExprF GLF (Lower.matchE (.load (Lower.vE varName))
        [(.construct (.named (dataName dUList) []) (ctorNameOf idxUNil kUNil) [], eNil),
         (.construct (.named (dataName dUList) []) (ctorNameOf idxUCons kUCons)
            [.bind hVar, .bind tVar], eCons)]) =
      (Generic.Expr.load (.var varName)).matchValue
        [(.construct (.named (dataQName dUList) []) (ctorNameOf idxUNil kUNil) [],
            qualifyExprF GLF eNil),
         (.construct (.named (dataQName dUList) []) (ctorNameOf idxUCons kUCons)
            [.bind hVar, .bind tVar], qualifyExprF GLF eCons)] := by
    simp only [Lower.matchE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
      Lower.qualifyTy, TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map_cons, List.map_nil]
  rw [hqual] at ev
  obtain ⟨vscr, hscr, bs, arm, evScr, hsel, evArm⟩ := evalExprN_match_inv ev
  obtain ⟨vptr, evPtr, hld⟩ := evalExprN_load_inv evScr
  obtain ⟨rfl, rfl⟩ := readVarN hEnv evPtr
  have hctorU : constructorName [] (.named (dataQName dUList) []) = dataQName dUList := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, Instance.symbol]
  cases LU.btvr_inv hr with
  | nil addr cu hk hv hw hat =>
    subst hv; subst hw
    simp [loadValue, hat] at hld; subst hld
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hnom, _⟩
    · simp [World.matchPattern, matchPatternWith, hctorU, matchListWith,
        bind, Except.bind, pure, Except.pure] at hm1
      subst hm1
      exact Or.inl ⟨cu, hk, rfl, evArm⟩
    · simp [World.matchPattern, matchPatternWith, hctorU, matchListWith,
        bind, Except.bind, pure, Except.pure] at hnom
  | cons addr cu cB b0 b1 b2 b3 b4 b5 b6 b7 vT wLane wT hk hkB hv hw hat hLane hTail =>
    subst hv; subst hw
    simp [loadValue, hat] at hld; subst hld
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctorU] at hm1
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hnom2, _⟩
      · simp [World.matchPattern, matchPatternWith, hctorU, matchListWith,
          bind, Except.bind, pure, Except.pure] at hm2
        subst hm2
        exact Or.inr ⟨cu, cB, b0, b1, b2, b3, b4, b5, b6, b7, vT, wLane, wT,
          hk, hkB, rfl, hLane, hTail, evArm⟩
      · simp [World.matchPattern, matchPatternWith, hctorU, matchListWith,
          bind, Except.bind, pure, Except.pure] at hnom2

private theorem eval_match_extList {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {d : Nat}
    {dEList ciENil ciECons idxENil idxECons : Nat} {kENil kECons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    (LE : ExtListLayout P cert plan dEList ciENil ciECons idxENil idxECons kENil kECons
      dExt idxExt kExt)
    {env : Loc} {varName hVar tVar : String} {v : Val} {w r : V} {h h' : Heap GLF}
    {eNil eCons : Lower.Expr}
    (hEnv : env.find? (·.1 == varName) = some (varName, w))
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) v w)
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF (Lower.matchE (.load (Lower.vE varName))
        [(.construct (.named (dataName dEList) []) (ctorNameOf idxENil kENil) [], eNil),
         (.construct (.named (dataName dEList) []) (ctorNameOf idxECons kECons)
            [.bind hVar, .bind tVar], eCons)])) h r h') :
    (∃ c : CtorInfo, c.key = kENil ∧ v = .ctor c [] ∧
      EvalExprN world d [] env (qualifyExprF GLF eNil) h r h') ∨
    (∃ (c cE : CtorInfo) (a0 a1 a2 : Nat) (p0 p1 p2 : V) (vT : Val) (wT : V),
      c.key = kECons ∧ cE.key = kExt ∧
      v = .ctor c [.ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)], vT] ∧
      RepLimbs h a0 p0 ∧ RepLimbs h a1 p1 ∧ RepLimbs h a2 p2 ∧
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vT wT ∧
      EvalExprN world d []
        ((hVar, .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p0, p1, p2]) ::
         (tVar, wT) :: env)
        (qualifyExprF GLF eCons) h r h') := by
  have hqual :
      qualifyExprF GLF (Lower.matchE (.load (Lower.vE varName))
        [(.construct (.named (dataName dEList) []) (ctorNameOf idxENil kENil) [], eNil),
         (.construct (.named (dataName dEList) []) (ctorNameOf idxECons kECons)
            [.bind hVar, .bind tVar], eCons)]) =
      (Generic.Expr.load (.var varName)).matchValue
        [(.construct (.named (dataQName dEList) []) (ctorNameOf idxENil kENil) [],
            qualifyExprF GLF eNil),
         (.construct (.named (dataQName dEList) []) (ctorNameOf idxECons kECons)
            [.bind hVar, .bind tVar], qualifyExprF GLF eCons)] := by
    simp only [Lower.matchE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
      Lower.qualifyTy, TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map_cons, List.map_nil]
  rw [hqual] at ev
  obtain ⟨vscr, hscr, bs, arm, evScr, hsel, evArm⟩ := evalExprN_match_inv ev
  obtain ⟨vptr, evPtr, hld⟩ := evalExprN_load_inv evScr
  obtain ⟨rfl, rfl⟩ := readVarN hEnv evPtr
  have hctorE : constructorName [] (.named (dataQName dEList) []) = dataQName dEList := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, Instance.symbol]
  cases LE.btvr_inv hr with
  | nil addr c hk hv hw hat =>
    subst hv; subst hw
    simp [loadValue, hat] at hld; subst hld
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hnom, _⟩
    · simp [World.matchPattern, matchPatternWith, hctorE, matchListWith,
        bind, Except.bind, pure, Except.pure] at hm1
      subst hm1
      exact Or.inl ⟨c, hk, rfl, evArm⟩
    · simp [World.matchPattern, matchPatternWith, hctorE, matchListWith,
        bind, Except.bind, pure, Except.pure] at hnom
  | cons addr c cE a0 a1 a2 p0 p1 p2 vT wT hk hkE hv hw hat r0 r1 r2 hTail =>
    subst hv; subst hw
    simp [loadValue, hat] at hld; subst hld
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctorE] at hm1
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hnom2, _⟩
      · simp [World.matchPattern, matchPatternWith, hctorE, matchListWith,
          bind, Except.bind, pure, Except.pure] at hm2
        subst hm2
        exact Or.inr ⟨c, cE, a0, a1, a2, p0, p1, p2, vT, wT,
          hk, hkE, rfl, r0, r1, r2, hTail, evArm⟩
      · simp [World.matchPattern, matchPatternWith, hctorE, matchListWith,
          bind, Except.bind, pure, Except.pure] at hnom2

private theorem eval_fail2 {world : World GLF} {d : Nat}
    (kw : KernelPrimWorld world)
    {dExt idxExt dOut idxOut : Nat} {kExt kOut : CtorKey}
    {indBool : Src.CId} {idxFalse : Nat} {kFalse : CtorKey}
    {env : Loc} {h h' : Heap GLF} {r : V}
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF
        (Lower.letE "_rf_z" (Lower.callE "KernelPrim::klimbs_nil" []) <|
         Lower.letE "_rf_ez" (.construct (dataName dExt) (some []) (ctorNameOf idxExt kExt)
           [Lower.vE "_rf_z", Lower.vE "_rf_z", Lower.vE "_rf_z"]) <|
         .construct (dataName dOut) (some []) (ctorNameOf idxOut kOut)
           [.construct (enumName indBool) (some []) (ctorNameOf idxFalse kFalse) [],
            Lower.vE "_rf_ez", Lower.vE "_rf_ez"])) h r h') :
    ∃ z : V, Heap.Extends h h' ∧ RepLimbsC h' 0 z ∧
      r = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
            [.construct (enumQName indBool) (ctorNameOf idxFalse kFalse) [],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z]] := by
  simp only [Lower.letE, Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, qualifyName_klimbsNil, TypedBackward.qualifyName_dataName,
    TypedBackward.qualifyName_enumName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some] at ev
  obtain ⟨vz, hz, evZ, ev1⟩ := evalExprN_let_bind_inv ev
  obtain ⟨_, _, _, _, hargsZ, hcalZ⟩ := evalExprN_call_inv evZ
  cases hargsZ
  obtain ⟨hext, hnil⟩ := KernelPrimSpec.eval_klimbs_nil kw hcalZ.toEvalFn
  have hrc0 : RepLimbsC hz 0 vz := ⟨[], hnil, rfl, by simp [KernelPrimSpec.CanonLimbs]⟩
  obtain ⟨vez, hez, evEZ, ev2⟩ := evalExprN_let_bind_inv ev1
  obtain ⟨_, hargsEZ, rfl⟩ := evalExprN_construct_inv evEZ
  cases hargsEZ with | cons ea0 ta0 =>
  cases ta0 with | cons ea1 ta1 =>
  cases ta1 with | cons ea2 ta2 =>
  cases ta2
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea0
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea1
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea2
  obtain ⟨_, hargsOut, rfl⟩ := evalExprN_construct_inv ev2
  cases hargsOut with | cons eb tb =>
  cases tb with | cons eo0 to0 =>
  cases to0 with | cons eo1 to1 =>
  cases to1
  obtain ⟨_, hargsB, rfl⟩ := evalExprN_construct_inv eb
  cases hargsB
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) eo0
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) eo1
  exact ⟨_, hext, hrc0, rfl⟩

private theorem eval_fail3 {world : World GLF} {d : Nat}
    (kw : KernelPrimWorld world)
    {dExt idxExt dOut idxOut : Nat} {kExt kOut : CtorKey}
    {indBool : Src.CId} {idxFalse : Nat} {kFalse : CtorKey}
    {env : Loc} {h h' : Heap GLF} {r : V}
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF
        (Lower.letE "_rf_z" (Lower.callE "KernelPrim::klimbs_nil" []) <|
         Lower.letE "_rf_ez" (.construct (dataName dExt) (some []) (ctorNameOf idxExt kExt)
           [Lower.vE "_rf_z", Lower.vE "_rf_z", Lower.vE "_rf_z"]) <|
         .construct (dataName dOut) (some []) (ctorNameOf idxOut kOut)
           [.construct (enumName indBool) (some []) (ctorNameOf idxFalse kFalse) [],
            Lower.vE "_rf_ez", Lower.vE "_rf_ez", Lower.vE "_rf_ez"])) h r h') :
    ∃ z : V, Heap.Extends h h' ∧ RepLimbsC h' 0 z ∧
      r = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
            [.construct (enumQName indBool) (ctorNameOf idxFalse kFalse) [],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z]] := by
  simp only [Lower.letE, Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, qualifyName_klimbsNil, TypedBackward.qualifyName_dataName,
    TypedBackward.qualifyName_enumName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some] at ev
  obtain ⟨vz, hz, evZ, ev1⟩ := evalExprN_let_bind_inv ev
  obtain ⟨_, _, _, _, hargsZ, hcalZ⟩ := evalExprN_call_inv evZ
  cases hargsZ
  obtain ⟨hext, hnil⟩ := KernelPrimSpec.eval_klimbs_nil kw hcalZ.toEvalFn
  have hrc0 : RepLimbsC hz 0 vz := ⟨[], hnil, rfl, by simp [KernelPrimSpec.CanonLimbs]⟩
  obtain ⟨vez, hez, evEZ, ev2⟩ := evalExprN_let_bind_inv ev1
  obtain ⟨_, hargsEZ, rfl⟩ := evalExprN_construct_inv evEZ
  cases hargsEZ with | cons ea0 ta0 =>
  cases ta0 with | cons ea1 ta1 =>
  cases ta1 with | cons ea2 ta2 =>
  cases ta2
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea0
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea1
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea2
  obtain ⟨_, hargsOut, rfl⟩ := evalExprN_construct_inv ev2
  cases hargsOut with | cons eb tb =>
  cases tb with | cons eo0 to0 =>
  cases to0 with | cons eo1 to1 =>
  cases to1 with | cons eo2 to2 =>
  cases to2
  obtain ⟨_, hargsB, rfl⟩ := evalExprN_construct_inv eb
  cases hargsB
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) eo0
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) eo1
  obtain ⟨rfl, rfl⟩ := readVarN (by rfl) eo2
  exact ⟨_, hext, hrc0, rfl⟩

private theorem eval_call3VarsN {world : World GLF} {d : Nat} {env : Loc}
    {fnName n0 n1 n2 : String} {v0 v1 v2 r : V} {h h' : Heap GLF}
    (l0 : env.find? (·.1 == n0) = some (n0, v0))
    (l1 : env.find? (·.1 == n1) = some (n1, v1))
    (l2 : env.find? (·.1 == n2) = some (n2, v2))
    (ev : EvalExprN world d [] env (.call fnName (some []) [.var n0, .var n1, .var n2]) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' fnName [v0, v1, v2] h r h' := by
  obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons e0 t0 =>
  cases t0 with | cons e1 t1 =>
  cases t1 with | cons e2 t2 =>
  cases t2
  obtain ⟨rfl, rfl⟩ := readVarN l0 e0
  obtain ⟨rfl, rfl⟩ := readVarN l1 e1
  obtain ⟨rfl, rfl⟩ := readVarN l2 e2
  exact ⟨d', hlt, hcal⟩

private theorem eval_ok2 {world : World GLF} {d : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    {dExt idxExt dOut idxOut : Nat} {kExt kOut : CtorKey}
    {indBool : Src.CId} {idxTrue : Nat} {kTrue : CtorKey}
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    {env : Loc} {a00 a01 a02 a10 a11 a12 : GLF} {h h' : Heap GLF} {r : V}
    (la00 : env.find? (·.1 == "_rf_a00") = some ("_rf_a00", .field a00))
    (la01 : env.find? (·.1 == "_rf_a01") = some ("_rf_a01", .field a01))
    (la02 : env.find? (·.1 == "_rf_a02") = some ("_rf_a02", .field a02))
    (la10 : env.find? (·.1 == "_rf_a10") = some ("_rf_a10", .field a10))
    (la11 : env.find? (·.1 == "_rf_a11") = some ("_rf_a11", .field a11))
    (la12 : env.find? (·.1 == "_rf_a12") = some ("_rf_a12", .field a12))
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF
        (.construct (dataName dOut) (some []) (ctorNameOf idxOut kOut)
          [.construct (enumName indBool) (some []) (ctorNameOf idxTrue kTrue) [],
           Lower.callE encodeExtName [Lower.vE "_rf_a00", Lower.vE "_rf_a01", Lower.vE "_rf_a02"],
           Lower.callE encodeExtName [Lower.vE "_rf_a10", Lower.vE "_rf_a11", Lower.vE "_rf_a12"]]))
      h r h') :
    ∃ (p00 p01 p02 p10 p11 p12 : V), Heap.Extends h h' ∧
      r = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
            [.construct (enumQName indBool) (ctorNameOf idxTrue kTrue) [],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p00, p01, p02],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p10, p11, p12]] ∧
      RepLimbsC h' a00.val p00 ∧ RepLimbsC h' a01.val p01 ∧ RepLimbsC h' a02.val p02 ∧
      RepLimbsC h' a10.val p10 ∧ RepLimbsC h' a11.val p11 ∧ RepLimbsC h' a12.val p12 := by
  simp only [Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
    qualifyName_encodeExt, TypedBackward.qualifyName_dataName, TypedBackward.qualifyName_enumName,
    Aiur.Generic.Expr.map, List.map_cons, List.map_nil, Option.map_some] at ev
  obtain ⟨_, hargs, rfl⟩ := evalExprN_construct_inv ev
  cases hargs with | cons eb tb =>
  cases tb with | cons ee0 te0 =>
  cases te0 with | cons ee1 te1 =>
  cases te1
  obtain ⟨_, hargsB, rfl⟩ := evalExprN_construct_inv eb
  cases hargsB
  obtain ⟨_, _, cal0⟩ := eval_call3VarsN la00 la01 la02 ee0
  obtain ⟨p00, p01, p02, hext0, rfl, r00, r01, r02⟩ := encodeExt_world agree kw wfEnc cal0.toEvalFn
  obtain ⟨_, _, cal1⟩ := eval_call3VarsN la10 la11 la12 ee1
  obtain ⟨p10, p11, p12, hext1, rfl, r10, r11, r12⟩ := encodeExt_world agree kw wfEnc cal1.toEvalFn
  exact ⟨p00, p01, p02, p10, p11, p12, hext0.trans hext1, rfl,
    KernelPrimSpec.repLimbsC_mono hext1 r00,
    KernelPrimSpec.repLimbsC_mono hext1 r01,
    KernelPrimSpec.repLimbsC_mono hext1 r02,
    r10, r11, r12⟩

private theorem eval_ok3 {world : World GLF} {d : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    {dExt idxExt dOut idxOut : Nat} {kExt kOut : CtorKey}
    {indBool : Src.CId} {idxTrue : Nat} {kTrue : CtorKey}
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    {env : Loc} {a00 a01 a02 a10 a11 a12 a20 a21 a22 : GLF} {h h' : Heap GLF} {r : V}
    (la00 : env.find? (·.1 == "_rf_a00") = some ("_rf_a00", .field a00))
    (la01 : env.find? (·.1 == "_rf_a01") = some ("_rf_a01", .field a01))
    (la02 : env.find? (·.1 == "_rf_a02") = some ("_rf_a02", .field a02))
    (la10 : env.find? (·.1 == "_rf_a10") = some ("_rf_a10", .field a10))
    (la11 : env.find? (·.1 == "_rf_a11") = some ("_rf_a11", .field a11))
    (la12 : env.find? (·.1 == "_rf_a12") = some ("_rf_a12", .field a12))
    (la20 : env.find? (·.1 == "_rf_a20") = some ("_rf_a20", .field a20))
    (la21 : env.find? (·.1 == "_rf_a21") = some ("_rf_a21", .field a21))
    (la22 : env.find? (·.1 == "_rf_a22") = some ("_rf_a22", .field a22))
    (ev : EvalExprN world d [] env
      (qualifyExprF GLF
        (.construct (dataName dOut) (some []) (ctorNameOf idxOut kOut)
          [.construct (enumName indBool) (some []) (ctorNameOf idxTrue kTrue) [],
           Lower.callE encodeExtName [Lower.vE "_rf_a00", Lower.vE "_rf_a01", Lower.vE "_rf_a02"],
           Lower.callE encodeExtName [Lower.vE "_rf_a10", Lower.vE "_rf_a11", Lower.vE "_rf_a12"],
           Lower.callE encodeExtName [Lower.vE "_rf_a20", Lower.vE "_rf_a21", Lower.vE "_rf_a22"]]))
      h r h') :
    ∃ (p00 p01 p02 p10 p11 p12 p20 p21 p22 : V), Heap.Extends h h' ∧
      r = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
            [.construct (enumQName indBool) (ctorNameOf idxTrue kTrue) [],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p00, p01, p02],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p10, p11, p12],
             .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p20, p21, p22]] ∧
      RepLimbsC h' a00.val p00 ∧ RepLimbsC h' a01.val p01 ∧ RepLimbsC h' a02.val p02 ∧
      RepLimbsC h' a10.val p10 ∧ RepLimbsC h' a11.val p11 ∧ RepLimbsC h' a12.val p12 ∧
      RepLimbsC h' a20.val p20 ∧ RepLimbsC h' a21.val p21 ∧ RepLimbsC h' a22.val p22 := by
  simp only [Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
    qualifyName_encodeExt, TypedBackward.qualifyName_dataName, TypedBackward.qualifyName_enumName,
    Aiur.Generic.Expr.map, List.map_cons, List.map_nil, Option.map_some] at ev
  obtain ⟨_, hargs, rfl⟩ := evalExprN_construct_inv ev
  cases hargs with | cons eb tb =>
  cases tb with | cons ee0 te0 =>
  cases te0 with | cons ee1 te1 =>
  cases te1 with | cons ee2 te2 =>
  cases te2
  obtain ⟨_, hargsB, rfl⟩ := evalExprN_construct_inv eb
  cases hargsB
  obtain ⟨_, _, cal0⟩ := eval_call3VarsN la00 la01 la02 ee0
  obtain ⟨p00, p01, p02, hext0, rfl, r00, r01, r02⟩ := encodeExt_world agree kw wfEnc cal0.toEvalFn
  obtain ⟨_, _, cal1⟩ := eval_call3VarsN la10 la11 la12 ee1
  obtain ⟨p10, p11, p12, hext1, rfl, r10, r11, r12⟩ := encodeExt_world agree kw wfEnc cal1.toEvalFn
  obtain ⟨_, _, cal2⟩ := eval_call3VarsN la20 la21 la22 ee2
  obtain ⟨p20, p21, p22, hext2, rfl, r20, r21, r22⟩ := encodeExt_world agree kw wfEnc cal2.toEvalFn
  exact ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22,
    hext0.trans (hext1.trans hext2), rfl,
    KernelPrimSpec.repLimbsC_mono (hext1.trans hext2) r00,
    KernelPrimSpec.repLimbsC_mono (hext1.trans hext2) r01,
    KernelPrimSpec.repLimbsC_mono (hext1.trans hext2) r02,
    KernelPrimSpec.repLimbsC_mono hext2 r10,
    KernelPrimSpec.repLimbsC_mono hext2 r11,
    KernelPrimSpec.repLimbsC_mono hext2 r12,
    r20, r21, r22⟩

/-- Output value predicate for 2-point row-opening fold with accumulated `ExtVal`s. -/
def RoFold2OutMatches (dExt idxExt dOut idxOut : Nat) (kExt kOut : CtorKey)
    (indBool : Src.CId) (idxFalse idxTrue : Nat) (kFalse kTrue : CtorKey)
    (h' : Heap GLF) (out : V) (ok : Bool) (r0 r1 : ExtVal) : Prop :=
  if ok then
    ∃ (p00 p01 p02 p10 p11 p12 : V),
      out = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
              [.construct (enumQName indBool) (ctorNameOf idxTrue kTrue) [],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p00, p01, p02],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p10, p11, p12]] ∧
      RepLimbsC h' r0.1.val p00 ∧ RepLimbsC h' r0.2.1.val p01 ∧ RepLimbsC h' r0.2.2.val p02 ∧
      RepLimbsC h' r1.1.val p10 ∧ RepLimbsC h' r1.2.1.val p11 ∧ RepLimbsC h' r1.2.2.val p12
  else
    ∃ z : V, RepLimbsC h' 0 z ∧
      out = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
              [.construct (enumQName indBool) (ctorNameOf idxFalse kFalse) [],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z]]

/-- Output value predicate for 3-point row-opening fold with accumulated `ExtVal`s. -/
def RoFold3OutMatches (dExt idxExt dOut idxOut : Nat) (kExt kOut : CtorKey)
    (indBool : Src.CId) (idxFalse idxTrue : Nat) (kFalse kTrue : CtorKey)
    (h' : Heap GLF) (out : V) (ok : Bool) (r0 r1 r2 : ExtVal) : Prop :=
  if ok then
    ∃ (p00 p01 p02 p10 p11 p12 p20 p21 p22 : V),
      out = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
              [.construct (enumQName indBool) (ctorNameOf idxTrue kTrue) [],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p00, p01, p02],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p10, p11, p12],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [p20, p21, p22]] ∧
      RepLimbsC h' r0.1.val p00 ∧ RepLimbsC h' r0.2.1.val p01 ∧ RepLimbsC h' r0.2.2.val p02 ∧
      RepLimbsC h' r1.1.val p10 ∧ RepLimbsC h' r1.2.1.val p11 ∧ RepLimbsC h' r1.2.2.val p12 ∧
      RepLimbsC h' r2.1.val p20 ∧ RepLimbsC h' r2.2.1.val p21 ∧ RepLimbsC h' r2.2.2.val p22
  else
    ∃ z : V, RepLimbsC h' 0 z ∧
      out = .construct (dataQName dOut) (ctorNameOf idxOut kOut)
              [.construct (enumQName indBool) (ctorNameOf idxFalse kFalse) [],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z],
               .construct (dataQName dExt) (ctorNameOf idxExt kExt) [z, z, z]]

/-- Operational soundness of `guardedRoFold2LoopFn` by induction on Aiur call depth `d`. -/
theorem guardedRoFold2Loop_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {dUList ciUNil ciUCons idxUNil idxUCons : Nat} {kUNil kUCons : CtorKey} {laneIsPtr : Bool}
    {dByte idxByte : Nat} {kByte : CtorKey}
    {dEList ciENil ciECons idxENil idxECons : Nat} {kENil kECons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    {indBool : Src.CId} {idxFalse idxTrue : Nat} {kFalse kTrue : CtorKey}
    {dOut idxOut : Nat} {kOut : CtorKey}
    (LU : U64ListLayout P cert plan dUList ciUNil ciUCons idxUNil idxUCons kUNil kUCons
      dByte idxByte kByte laneIsPtr)
    (LE : ExtListLayout P cert plan dEList ciENil ciECons idxENil idxECons kENil kECons
      dExt idxExt kExt)
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    (wfLoop : Gadgets.WorldHasFn world (qualified (roFoldLoopName (funName g)))
      ["_rf_px", "_rf_pz0", "_rf_pz1", "_rf_ws",
       "_rf_a00", "_rf_a01", "_rf_a02", "_rf_a10", "_rf_a11", "_rf_a12"]
      (qualifyExprF GLF (guardedRoFold2LoopBody
        (roFoldAiurLayoutOf dUList idxUNil idxUCons kUNil kUCons laneIsPtr
          dByte idxByte kByte dEList idxENil idxECons kENil kECons dExt idxExt kExt
          indBool idxFalse idxTrue kFalse kTrue dOut idxOut kOut)
        (roFoldLoopName (funName g))))) :
    ∀ d : Nat,
    ∀ {vpx vpz0 vpz1 vws : Val} {wpx wpz0 wpz1 wws out : V}
      {a0 a1 : ExtVal} {h h' : Heap GLF},
      BTVR P cert plan (bigFast P cert) h (.base (.data dUList)) vpx wpx →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz0 wpz0 →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz1 wpz1 →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vws wws →
      EvalFnN world d (qualified (roFoldLoopName (funName g)))
        [wpx, wpz0, wpz1, wws,
         .field a0.1, .field a0.2.1, .field a0.2.2,
         .field a1.1, .field a1.2.1, .field a1.2.2] h out h' →
      ∃ steps, steps ≤ d ∧ ∃ ok e0 e1,
        RoFold2Trace kUNil kUCons kByte kENil kECons kExt vpx vpz0 vpz1 vws steps (ok, e0, e1) ∧
        RoFold2OutMatches dExt idxExt dOut idxOut kExt kOut indBool idxFalse idxTrue kFalse kTrue
          h' out ok (extValAdd a0 e0) (extValAdd a1 e1) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vpx vpz0 vpz1 vws wpx wpz0 wpz1 wws out a0 a1 h h' rpx rpz0 rpz1 rws ev
    let LA := roFoldAiurLayoutOf dUList idxUNil idxUCons kUNil kUCons laneIsPtr
      dByte idxByte kByte dEList idxENil idxECons kENil kECons dExt idxExt kExt
      indBool idxFalse idxTrue kFalse kTrue dOut idxOut kOut
    obtain ⟨_, body⟩ := evalFnN_plain_inv wfLoop
      (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_guardedRoFold2LoopBody LA _) ev
    unfold guardedRoFold2LoopBody at body
    rcases eval_match_u64List LU (by rfl) rpx body with
      ⟨cu, hcu, rfl, ePxNil⟩ |
      ⟨cu, cB, b0, b1, b2, b3, b4, b5, b6, b7, vpxr, wLane, wpxr,
        hcu, hcB, rfl, hLane, rpxr, ePxCons⟩
    · -- px = nil
      rcases eval_match_extList LE (by rfl) rpz0 ePxNil with
        ⟨c0, hc0, rfl, eZ0Nil⟩ |
        ⟨c0, cE0, a00, a01, a02, _, _, _, vr0, _, hc0, _, rfl, _, _, _, _, eZ0Cons⟩
      · rcases eval_match_extList LE (by rfl) rpz1 eZ0Nil with
          ⟨c1, hc1, rfl, eOk⟩ |
          ⟨c1, cE1, a10, a11, a12, _, _, _, vr1, _, hc1, _, rfl, _, _, _, _, eZ1Cons⟩
        · obtain ⟨p00, p01, p02, p10, p11, p12, _, hout, r00, r01, r02, r10, r11, r12⟩ :=
            eval_ok2 agree kw wfEnc (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) eOk
          refine ⟨0, Nat.zero_le _, true, extValZero, extValZero, .nilOk hcu hc0 hc1, ?_⟩
          simp only [RoFold2OutMatches, ↓reduceIte, extVal_add_zero]
          exact ⟨p00, p01, p02, p10, p11, p12, hout, r00, r01, r02, r10, r11, r12⟩
        · obtain ⟨z, _, hrc, hout⟩ := eval_fail2 kw eZ1Cons
          refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, .nilFail1 hcu hc0 hc1, ?_⟩
          exact ⟨z, hrc, hout⟩
      · obtain ⟨z, _, hrc, hout⟩ := eval_fail2 kw eZ0Cons
        refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, .nilFail0 hcu hc0, ?_⟩
        exact ⟨z, hrc, hout⟩
    · -- px = cons
      rcases eval_match_extList LE (by rfl) rpz0 ePxCons with
        ⟨c0, hc0, rfl, eFail0⟩ |
        ⟨c0, cE0, z00, z01, z02, zp00, zp01, zp02, vr0, wr0,
          hc0, hcE0, rfl, rz00, rz01, rz02, rr0, eZ0Cons⟩
      · obtain ⟨z, _, hrc, hout⟩ := eval_fail2 kw eFail0
        refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, .consFail0 hcu hc0, ?_⟩
        exact ⟨z, hrc, hout⟩
      · rcases eval_match_extList LE (by rfl) rpz1 eZ0Cons with
          ⟨c1, hc1, rfl, eFail1⟩ |
          ⟨c1, cE1, z10, z11, z12, zp10, zp11, zp12, vr1, wr1,
            hc1, hcE1, rfl, rz10, rz11, rz12, rr1, eZ1Cons⟩
        · obtain ⟨z, _, hrc, hout⟩ := eval_fail2 kw eFail1
          refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, .consFail1 hcu hc0 hc1, ?_⟩
          exact ⟨z, hrc, hout⟩
        · rcases eval_match_extList LE (by rfl) rws eZ1Cons with
            ⟨cw, hcw, rfl, eWsNil⟩ |
            ⟨cw, cEw, w0, w1, w2, wp0, wp1, wp2, vwr, wwr,
              hcw, hcEw, rfl, rw0, rw1, rw2, rwr, eWsCons⟩
          · -- colWs = nil: tail call with unchanged accumulators
            simp only [Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
              qualifyName_roFoldLoop, Aiur.Generic.Expr.map, List.map_cons, List.map_nil,
              Option.map_some] at eWsNil
            obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv eWsNil
            cases hargs with | cons ea0 ta0 =>
            cases ta0 with | cons ea1 ta1 =>
            cases ta1 with | cons ea2 ta2 =>
            cases ta2 with | cons ea3 ta3 =>
            cases ta3 with | cons ea4 ta4 =>
            cases ta4 with | cons ea5 ta5 =>
            cases ta5 with | cons ea6 ta6 =>
            cases ta6 with | cons ea7 ta7 =>
            cases ta7 with | cons ea8 ta8 =>
            cases ta8 with | cons ea9 ta9 =>
            cases ta9
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea0
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea1
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea2
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea3
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea4
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea5
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea6
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea7
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea8
            obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea9
            obtain ⟨steps, hle, ok, e0, e1, htr, hmatch⟩ := ih d' hlt rpxr rr0 rr1 rws hcal
            exact ⟨steps + 1, by omega, ok, e0, e1, .consWsNil hcu hc0 hc1 hcw htr, hmatch⟩
          · -- colWs = cons: decode lane & w, step p0, step p1, tail call
            obtain ⟨h1, hext1, eStep0⟩ :=
              eval_roFoldDecodeLaneW agree kw gw (L := LA) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
                (by rfl) hLane (by rfl) rw0 rw1 rw2 eWsCons
            obtain ⟨h2, env2, hext2, ⟨hp00, hp01, hp02, hpres2⟩, eStep1⟩ :=
              eval_roFoldAccStep agree kw gw p0_fresh
                (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
                (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
                (KernelPrimSpec.repLimbs_mono hext1 rz00)
                (KernelPrimSpec.repLimbs_mono hext1 rz01)
                (KernelPrimSpec.repLimbs_mono hext1 rz02) eStep0
            have h12 := hext1.trans hext2
            obtain ⟨h3, env3, hext3, ⟨hp10, hp11, hp12, hpres3⟩, eCall⟩ :=
              eval_roFoldAccStep agree kw gw p1_fresh
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                (KernelPrimSpec.repLimbs_mono h12 rz10)
                (KernelPrimSpec.repLimbs_mono h12 rz11)
                (KernelPrimSpec.repLimbs_mono h12 rz12) eStep1
            have h123 := h12.trans hext3
            simp only [Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
              qualifyName_roFoldLoop, Aiur.Generic.Expr.map, List.map_cons, List.map_nil,
              Option.map_some] at eCall
            obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv eCall
            cases hargs with | cons ea0 ta0 =>
            cases ta0 with | cons ea1 ta1 =>
            cases ta1 with | cons ea2 ta2 =>
            cases ta2 with | cons ea3 ta3 =>
            cases ta3 with | cons ea4 ta4 =>
            cases ta4 with | cons ea5 ta5 =>
            cases ta5 with | cons ea6 ta6 =>
            cases ta6 with | cons ea7 ta7 =>
            cases ta7 with | cons ea8 ta8 =>
            cases ta8 with | cons ea9 ta9 =>
            cases ta9
            obtain ⟨rfl, rfl⟩ := readVarN
              (by rw [hpres3 _ (ne_p_nth5 (by simp) (by simp)), hpres2 _ (ne_p_nth5 (by simp) (by simp))]; rfl) ea0
            obtain ⟨rfl, rfl⟩ := readVarN
              (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea1
            obtain ⟨rfl, rfl⟩ := readVarN
              (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea2
            obtain ⟨rfl, rfl⟩ := readVarN
              (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea3
            obtain ⟨rfl, rfl⟩ := readVarN (by rw [hpres3 _ (ne_p_nth5 (by simp) (by simp))]; exact hp00) ea4
            obtain ⟨rfl, rfl⟩ := readVarN (by rw [hpres3 _ (ne_p_nth5 (by simp) (by simp))]; exact hp01) ea5
            obtain ⟨rfl, rfl⟩ := readVarN (by rw [hpres3 _ (ne_p_nth5 (by simp) (by simp))]; exact hp02) ea6
            obtain ⟨rfl, rfl⟩ := readVarN hp10 ea7
            obtain ⟨rfl, rfl⟩ := readVarN hp11 ea8
            obtain ⟨rfl, rfl⟩ := readVarN hp12 ea9
            let vVal : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
            let wVal : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
            let st0 := extValStep wVal ((z00 : GLF), (z01 : GLF), (z02 : GLF)) vVal
            let st1 := extValStep wVal ((z10 : GLF), (z11 : GLF), (z12 : GLF)) vVal
            obtain ⟨steps, hle, ok, e0, e1, htr, hmatch⟩ :=
              ih d' hlt (a0 := extValAdd a0 st0) (a1 := extValAdd a1 st1)
                (rpxr.extend h123) (rr0.extend h123) (rr1.extend h123) (rwr.extend h123) hcal
            cases ok
            · refine ⟨steps + 1, by omega, false, extValZero, extValZero,
                .consWsCons hcu hcB hc0 hcE0 hc1 hcE1 hcw hcEw htr, ?_⟩
              simpa [RoFold2OutMatches] using hmatch
            · refine ⟨steps + 1, by omega, true, extValAdd st0 e0, extValAdd st1 e1,
                .consWsCons hcu hcB hc0 hcE0 hc1 hcE1 hcw hcEw htr, ?_⟩
              simpa [RoFold2OutMatches, extVal_add_assoc] using hmatch

/-- Operational soundness of `guardedRoFold3LoopFn` by induction on Aiur call depth `d`. -/
theorem guardedRoFold3Loop_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {dUList ciUNil ciUCons idxUNil idxUCons : Nat} {kUNil kUCons : CtorKey} {laneIsPtr : Bool}
    {dByte idxByte : Nat} {kByte : CtorKey}
    {dEList ciENil ciECons idxENil idxECons : Nat} {kENil kECons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    {indBool : Src.CId} {idxFalse idxTrue : Nat} {kFalse kTrue : CtorKey}
    {dOut idxOut : Nat} {kOut : CtorKey}
    (LU : U64ListLayout P cert plan dUList ciUNil ciUCons idxUNil idxUCons kUNil kUCons
      dByte idxByte kByte laneIsPtr)
    (LE : ExtListLayout P cert plan dEList ciENil ciECons idxENil idxECons kENil kECons
      dExt idxExt kExt)
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    (wfLoop : Gadgets.WorldHasFn world (qualified (roFoldLoopName (funName g)))
      ["_rf_px", "_rf_pz0", "_rf_pz1", "_rf_pz2", "_rf_ws",
       "_rf_a00", "_rf_a01", "_rf_a02",
       "_rf_a10", "_rf_a11", "_rf_a12",
       "_rf_a20", "_rf_a21", "_rf_a22"]
      (qualifyExprF GLF (guardedRoFold3LoopBody
        (roFoldAiurLayoutOf dUList idxUNil idxUCons kUNil kUCons laneIsPtr
          dByte idxByte kByte dEList idxENil idxECons kENil kECons dExt idxExt kExt
          indBool idxFalse idxTrue kFalse kTrue dOut idxOut kOut)
        (roFoldLoopName (funName g))))) :
    ∀ d : Nat,
    ∀ {vpx vpz0 vpz1 vpz2 vws : Val} {wpx wpz0 wpz1 wpz2 wws out : V}
      {a0 a1 a2 : ExtVal} {h h' : Heap GLF},
      BTVR P cert plan (bigFast P cert) h (.base (.data dUList)) vpx wpx →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz0 wpz0 →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz1 wpz1 →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz2 wpz2 →
      BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vws wws →
      EvalFnN world d (qualified (roFoldLoopName (funName g)))
        [wpx, wpz0, wpz1, wpz2, wws,
         .field a0.1, .field a0.2.1, .field a0.2.2,
         .field a1.1, .field a1.2.1, .field a1.2.2,
         .field a2.1, .field a2.2.1, .field a2.2.2] h out h' →
      ∃ steps, steps ≤ d ∧ ∃ ok e0 e1 e2,
        RoFold3Trace kUNil kUCons kByte kENil kECons kExt vpx vpz0 vpz1 vpz2 vws steps (ok, e0, e1, e2) ∧
        RoFold3OutMatches dExt idxExt dOut idxOut kExt kOut indBool idxFalse idxTrue kFalse kTrue
          h' out ok (extValAdd a0 e0) (extValAdd a1 e1) (extValAdd a2 e2) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro vpx vpz0 vpz1 vpz2 vws wpx wpz0 wpz1 wpz2 wws out a0 a1 a2 h h' rpx rpz0 rpz1 rpz2 rws ev
    let LA := roFoldAiurLayoutOf dUList idxUNil idxUCons kUNil kUCons laneIsPtr
      dByte idxByte kByte dEList idxENil idxECons kENil kECons dExt idxExt kExt
      indBool idxFalse idxTrue kFalse kTrue dOut idxOut kOut
    obtain ⟨_, body⟩ := evalFnN_plain_inv wfLoop
      (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_guardedRoFold3LoopBody LA _) ev
    unfold guardedRoFold3LoopBody at body
    rcases eval_match_u64List LU (by rfl) rpx body with
      ⟨cu, hcu, rfl, ePxNil⟩ |
      ⟨cu, cB, b0, b1, b2, b3, b4, b5, b6, b7, vpxr, wLane, wpxr,
        hcu, hcB, rfl, hLane, rpxr, ePxCons⟩
    · -- px = nil
      rcases eval_match_extList LE (by rfl) rpz0 ePxNil with
        ⟨c0, hc0, rfl, eZ0Nil⟩ |
        ⟨c0, cE0, _, _, _, _, _, _, vr0, _, hc0, _, rfl, _, _, _, _, eZ0Cons⟩
      · rcases eval_match_extList LE (by rfl) rpz1 eZ0Nil with
          ⟨c1, hc1, rfl, eZ1Nil⟩ |
          ⟨c1, cE1, _, _, _, _, _, _, vr1, _, hc1, _, rfl, _, _, _, _, eZ1Cons⟩
        · rcases eval_match_extList LE (by rfl) rpz2 eZ1Nil with
            ⟨c2, hc2, rfl, eOk⟩ |
            ⟨c2, cE2, _, _, _, _, _, _, vr2, _, hc2, _, rfl, _, _, _, _, eZ2Cons⟩
          · obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22, _, hout,
              r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ :=
              eval_ok3 agree kw wfEnc (by rfl) (by rfl) (by rfl)
                (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) eOk
            refine ⟨0, Nat.zero_le _, true, extValZero, extValZero, extValZero,
              .nilOk hcu hc0 hc1 hc2, ?_⟩
            simp only [RoFold3OutMatches, ↓reduceIte, extVal_add_zero]
            exact ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22, hout,
              r00, r01, r02, r10, r11, r12, r20, r21, r22⟩
          · obtain ⟨z, _, hrc, hout⟩ := eval_fail3 kw eZ2Cons
            refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, extValZero,
              .nilFail2 hcu hc0 hc1 hc2, ?_⟩
            exact ⟨z, hrc, hout⟩
        · obtain ⟨z, _, hrc, hout⟩ := eval_fail3 kw eZ1Cons
          refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, extValZero,
            .nilFail1 hcu hc0 hc1, ?_⟩
          exact ⟨z, hrc, hout⟩
      · obtain ⟨z, _, hrc, hout⟩ := eval_fail3 kw eZ0Cons
        refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, extValZero,
          .nilFail0 hcu hc0, ?_⟩
        exact ⟨z, hrc, hout⟩
    · -- px = cons
      rcases eval_match_extList LE (by rfl) rpz0 ePxCons with
        ⟨c0, hc0, rfl, eFail0⟩ |
        ⟨c0, cE0, z00, z01, z02, zp00, zp01, zp02, vr0, wr0,
          hc0, hcE0, rfl, rz00, rz01, rz02, rr0, eZ0Cons⟩
      · obtain ⟨z, _, hrc, hout⟩ := eval_fail3 kw eFail0
        refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, extValZero,
          .consFail0 hcu hc0, ?_⟩
        exact ⟨z, hrc, hout⟩
      · rcases eval_match_extList LE (by rfl) rpz1 eZ0Cons with
          ⟨c1, hc1, rfl, eFail1⟩ |
          ⟨c1, cE1, z10, z11, z12, zp10, zp11, zp12, vr1, wr1,
            hc1, hcE1, rfl, rz10, rz11, rz12, rr1, eZ1Cons⟩
        · obtain ⟨z, _, hrc, hout⟩ := eval_fail3 kw eFail1
          refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, extValZero,
            .consFail1 hcu hc0 hc1, ?_⟩
          exact ⟨z, hrc, hout⟩
        · rcases eval_match_extList LE (by rfl) rpz2 eZ1Cons with
            ⟨c2, hc2, rfl, eFail2⟩ |
            ⟨c2, cE2, z20, z21, z22, zp20, zp21, zp22, vr2, wr2,
              hc2, hcE2, rfl, rz20, rz21, rz22, rr2, eZ2Cons⟩
          · obtain ⟨z, _, hrc, hout⟩ := eval_fail3 kw eFail2
            refine ⟨0, Nat.zero_le _, false, extValZero, extValZero, extValZero,
              .consFail2 hcu hc0 hc1 hc2, ?_⟩
            exact ⟨z, hrc, hout⟩
          · rcases eval_match_extList LE (by rfl) rws eZ2Cons with
              ⟨cw, hcw, rfl, eWsNil⟩ |
              ⟨cw, cEw, w0, w1, w2, wp0, wp1, wp2, vwr, wwr,
                hcw, hcEw, rfl, rw0, rw1, rw2, rwr, eWsCons⟩
            · -- colWs = nil
              simp only [Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
                qualifyName_roFoldLoop, Aiur.Generic.Expr.map, List.map_cons, List.map_nil,
                Option.map_some] at eWsNil
              obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv eWsNil
              cases hargs with | cons ea0 ta0 =>
              cases ta0 with | cons ea1 ta1 =>
              cases ta1 with | cons ea2 ta2 =>
              cases ta2 with | cons ea3 ta3 =>
              cases ta3 with | cons ea4 ta4 =>
              cases ta4 with | cons ea5 ta5 =>
              cases ta5 with | cons ea6 ta6 =>
              cases ta6 with | cons ea7 ta7 =>
              cases ta7 with | cons ea8 ta8 =>
              cases ta8 with | cons ea9 ta9 =>
              cases ta9 with | cons ea10 ta10 =>
              cases ta10 with | cons ea11 ta11 =>
              cases ta11 with | cons ea12 ta12 =>
              cases ta12 with | cons ea13 ta13 =>
              cases ta13
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea0
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea1
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea2
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea3
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea4
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea5
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea6
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea7
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea8
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea9
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea10
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea11
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea12
              obtain ⟨rfl, rfl⟩ := readVarN (by rfl) ea13
              obtain ⟨steps, hle, ok, e0, e1, e2, htr, hmatch⟩ :=
                ih d' hlt rpxr rr0 rr1 rr2 rws hcal
              exact ⟨steps + 1, by omega, ok, e0, e1, e2,
                .consWsNil hcu hc0 hc1 hc2 hcw htr, hmatch⟩
            · -- colWs = cons
              obtain ⟨h1, hext1, eStep0⟩ :=
                eval_roFoldDecodeLaneW agree kw gw (L := LA) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
                  (by rfl) hLane (by rfl) rw0 rw1 rw2 eWsCons
              obtain ⟨h2, env2, hext2, ⟨hp00, hp01, hp02, hpres2⟩, eStep1⟩ :=
                eval_roFoldAccStep agree kw gw p0_fresh
                  (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
                  (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
                  (KernelPrimSpec.repLimbs_mono hext1 rz00)
                  (KernelPrimSpec.repLimbs_mono hext1 rz01)
                  (KernelPrimSpec.repLimbs_mono hext1 rz02) eStep0
              have h12 := hext1.trans hext2
              obtain ⟨h3, env3, hext3, ⟨hp10, hp11, hp12, hpres3⟩, eStep2⟩ :=
                eval_roFoldAccStep agree kw gw p1_fresh
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (KernelPrimSpec.repLimbs_mono h12 rz10)
                  (KernelPrimSpec.repLimbs_mono h12 rz11)
                  (KernelPrimSpec.repLimbs_mono h12 rz12) eStep1
              have h123 := h12.trans hext3
              obtain ⟨h4, env4, hext4, ⟨hp20, hp21, hp22, hpres4⟩, eCall⟩ :=
                eval_roFoldAccStep agree kw gw p2_fresh
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (by rw [hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl)
                  (KernelPrimSpec.repLimbs_mono h123 rz20)
                  (KernelPrimSpec.repLimbs_mono h123 rz21)
                  (KernelPrimSpec.repLimbs_mono h123 rz22) eStep2
              have h1234 := h123.trans hext4
              simp only [Lower.callE, Lower.vE, Lower.qualifyExprF, Lower.qualifyExpr,
                qualifyName_roFoldLoop, Aiur.Generic.Expr.map, List.map_cons, List.map_nil,
                Option.map_some] at eCall
              obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv eCall
              cases hargs with | cons ea0 ta0 =>
              cases ta0 with | cons ea1 ta1 =>
              cases ta1 with | cons ea2 ta2 =>
              cases ta2 with | cons ea3 ta3 =>
              cases ta3 with | cons ea4 ta4 =>
              cases ta4 with | cons ea5 ta5 =>
              cases ta5 with | cons ea6 ta6 =>
              cases ta6 with | cons ea7 ta7 =>
              cases ta7 with | cons ea8 ta8 =>
              cases ta8 with | cons ea9 ta9 =>
              cases ta9 with | cons ea10 ta10 =>
              cases ta10 with | cons ea11 ta11 =>
              cases ta11 with | cons ea12 ta12 =>
              cases ta12 with | cons ea13 ta13 =>
              cases ta13
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp)), hpres3 _ (ne_p_nth5 (by simp) (by simp)), hpres2 _ (ne_p_nth5 (by simp) (by simp))]; rfl) ea0
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth4 (by simp) (by simp)), hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea1
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth4 (by simp) (by simp)), hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea2
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth4 (by simp) (by simp)), hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea3
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth4 (by simp) (by simp)), hpres3 _ (ne_p_nth4 (by simp) (by simp)), hpres2 _ (ne_p_nth4 (by simp) (by simp))]; rfl) ea4
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp)), hpres3 _ (ne_p_nth5 (by simp) (by simp))]; exact hp00) ea5
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp)), hpres3 _ (ne_p_nth5 (by simp) (by simp))]; exact hp01) ea6
              obtain ⟨rfl, rfl⟩ := readVarN
                (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp)), hpres3 _ (ne_p_nth5 (by simp) (by simp))]; exact hp02) ea7
              obtain ⟨rfl, rfl⟩ := readVarN (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp))]; exact hp10) ea8
              obtain ⟨rfl, rfl⟩ := readVarN (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp))]; exact hp11) ea9
              obtain ⟨rfl, rfl⟩ := readVarN (by rw [hpres4 _ (ne_p_nth5 (by simp) (by simp))]; exact hp12) ea10
              obtain ⟨rfl, rfl⟩ := readVarN hp20 ea11
              obtain ⟨rfl, rfl⟩ := readVarN hp21 ea12
              obtain ⟨rfl, rfl⟩ := readVarN hp22 ea13
              let vVal : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
              let wVal : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
              let st0 := extValStep wVal ((z00 : GLF), (z01 : GLF), (z02 : GLF)) vVal
              let st1 := extValStep wVal ((z10 : GLF), (z11 : GLF), (z12 : GLF)) vVal
              let st2 := extValStep wVal ((z20 : GLF), (z21 : GLF), (z22 : GLF)) vVal
              obtain ⟨steps, hle, ok, e0, e1, e2, htr, hmatch⟩ :=
                ih d' hlt (a0 := extValAdd a0 st0) (a1 := extValAdd a1 st1) (a2 := extValAdd a2 st2)
                  (rpxr.extend h1234) (rr0.extend h1234) (rr1.extend h1234) (rr2.extend h1234)
                  (rwr.extend h1234) hcal
              cases ok
              · refine ⟨steps + 1, by omega, false, extValZero, extValZero, extValZero,
                  .consWsCons hcu hcB hc0 hcE0 hc1 hcE1 hc2 hcE2 hcw hcEw htr, ?_⟩
                simpa [RoFold3OutMatches] using hmatch
              · refine ⟨steps + 1, by omega, true,
                  extValAdd st0 e0, extValAdd st1 e1, extValAdd st2 e2,
                  .consWsCons hcu hcB hc0 hcE0 hc1 hcE1 hc2 hcE2 hcw hcEw htr, ?_⟩
                simpa [RoFold3OutMatches, extVal_add_assoc] using hmatch

def roFold2ParamNamesOk (px pz0 pz1 ws : String) : Bool :=
  px != pz0 && px != pz1 && px != ws && pz0 != pz1 && pz0 != ws && pz1 != ws

def roFold3ParamNamesOk (px pz0 pz1 pz2 ws : String) : Bool :=
  roFold2ParamNamesOk px pz0 pz1 ws &&
  px != pz2 && pz0 != pz2 && pz1 != pz2 && pz2 != ws

/-- Operational soundness of the 4-argument `guardedRoFold2Body` wrapper. -/
theorem guardedRoFold2_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {d : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {dUList ciUNil ciUCons idxUNil idxUCons : Nat} {kUNil kUCons : CtorKey} {laneIsPtr : Bool}
    {dByte idxByte : Nat} {kByte : CtorKey}
    {dEList ciENil ciECons idxENil idxECons : Nat} {kENil kECons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    {indBool : Src.CId} {idxFalse idxTrue : Nat} {kFalse kTrue : CtorKey}
    {dOut idxOut : Nat} {kOut : CtorKey}
    {px pz0 pz1 ws : String}
    (hnames : roFold2ParamNamesOk px pz0 pz1 ws = true)
    (LU : U64ListLayout P cert plan dUList ciUNil ciUCons idxUNil idxUCons kUNil kUCons
      dByte idxByte kByte laneIsPtr)
    (LE : ExtListLayout P cert plan dEList ciENil ciECons idxENil idxECons kENil kECons
      dExt idxExt kExt)
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    (wfLoop : Gadgets.WorldHasFn world (qualified (roFoldLoopName (funName g)))
      ["_rf_px", "_rf_pz0", "_rf_pz1", "_rf_ws",
       "_rf_a00", "_rf_a01", "_rf_a02", "_rf_a10", "_rf_a11", "_rf_a12"]
      (qualifyExprF GLF (guardedRoFold2LoopBody
        (roFoldAiurLayoutOf dUList idxUNil idxUCons kUNil kUCons laneIsPtr
          dByte idxByte kByte dEList idxENil idxECons kENil kECons dExt idxExt kExt
          indBool idxFalse idxTrue kFalse kTrue dOut idxOut kOut)
        (roFoldLoopName (funName g)))))
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [px, pz0, pz1, ws]
      (qualifyExprF GLF (guardedRoFold2Body (funName g) px pz0 pz1 ws)))
    {vpx vpz0 vpz1 vws : Val} {wpx wpz0 wpz1 wws out : V} {h h' : Heap GLF}
    (rpx : BTVR P cert plan (bigFast P cert) h (.base (.data dUList)) vpx wpx)
    (rpz0 : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz0 wpz0)
    (rpz1 : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz1 wpz1)
    (rws : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vws wws)
    (ev : EvalFnN world d (qualified (funName g)) [wpx, wpz0, wpz1, wws] h out h') :
    ∃ steps, steps < d ∧ ∃ ok e0 e1,
      RoFold2Trace kUNil kUCons kByte kENil kECons kExt vpx vpz0 vpz1 vws steps (ok, e0, e1) ∧
      RoFold2OutMatches dExt idxExt dOut idxOut kExt kOut indBool idxFalse idxTrue kFalse kTrue
        h' out ok e0 e1 := by
  unfold roFold2ParamNamesOk at hnames
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnames
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := hnames
  obtain ⟨_, body⟩ := evalFnN_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_guardedRoFold2Body _ _ _ _ _) ev
  simp only [guardedRoFold2Body, Lower.callE, Lower.vE, Lower.litE,
    Lower.qualifyExprF, Lower.qualifyExpr, qualifyName_roFoldLoop,
    Aiur.Generic.Expr.map, List.map_cons, List.map_nil, Option.map_some, Nat.cast_zero] at body
  obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv body
  cases hargs with | cons ea0 ta0 =>
  cases ta0 with | cons ea1 ta1 =>
  cases ta1 with | cons ea2 ta2 =>
  cases ta2 with | cons ea3 ta3 =>
  cases ta3 with | cons ea4 ta4 =>
  cases ta4 with | cons ea5 ta5 =>
  cases ta5 with | cons ea6 ta6 =>
  cases ta6 with | cons ea7 ta7 =>
  cases ta7 with | cons ea8 ta8 =>
  cases ta8 with | cons ea9 ta9 =>
  cases ta9
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpx) (by simp) ea0
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpz0) (by simp [List.find?, beq_eq_false_iff_ne.mpr h01]) ea1
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpz1)
    (by simp [List.find?, beq_eq_false_iff_ne.mpr h02, beq_eq_false_iff_ne.mpr h12]) ea2
  obtain ⟨rfl, rfl⟩ := readVarN (v := wws)
    (by simp [List.find?, beq_eq_false_iff_ne.mpr h03, beq_eq_false_iff_ne.mpr h13,
              beq_eq_false_iff_ne.mpr h23]) ea3
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea4
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea5
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea6
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea7
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea8
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea9
  obtain ⟨steps, hle, ok, e0, e1, htr, hmatch⟩ :=
    guardedRoFold2Loop_world agree kw gw LU LE wfEnc wfLoop d'
      (a0 := extValZero) (a1 := extValZero) rpx rpz0 rpz1 rws hcal
  refine ⟨steps, Nat.lt_of_le_of_lt hle hlt, ok, e0, e1, htr, ?_⟩
  simpa [extVal_zero_add] using hmatch

/-- Operational soundness of the 5-argument `guardedRoFold3Body` wrapper. -/
theorem guardedRoFold3_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {d : Nat}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {dUList ciUNil ciUCons idxUNil idxUCons : Nat} {kUNil kUCons : CtorKey} {laneIsPtr : Bool}
    {dByte idxByte : Nat} {kByte : CtorKey}
    {dEList ciENil ciECons idxENil idxECons : Nat} {kENil kECons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    {indBool : Src.CId} {idxFalse idxTrue : Nat} {kFalse kTrue : CtorKey}
    {dOut idxOut : Nat} {kOut : CtorKey}
    {px pz0 pz1 pz2 ws : String}
    (hnames : roFold3ParamNamesOk px pz0 pz1 pz2 ws = true)
    (LU : U64ListLayout P cert plan dUList ciUNil ciUCons idxUNil idxUCons kUNil kUCons
      dByte idxByte kByte laneIsPtr)
    (LE : ExtListLayout P cert plan dEList ciENil ciECons idxENil idxECons kENil kECons
      dExt idxExt kExt)
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName dExt) (ctorNameOf idxExt kExt)).body))
    (wfLoop : Gadgets.WorldHasFn world (qualified (roFoldLoopName (funName g)))
      ["_rf_px", "_rf_pz0", "_rf_pz1", "_rf_pz2", "_rf_ws",
       "_rf_a00", "_rf_a01", "_rf_a02",
       "_rf_a10", "_rf_a11", "_rf_a12",
       "_rf_a20", "_rf_a21", "_rf_a22"]
      (qualifyExprF GLF (guardedRoFold3LoopBody
        (roFoldAiurLayoutOf dUList idxUNil idxUCons kUNil kUCons laneIsPtr
          dByte idxByte kByte dEList idxENil idxECons kENil kECons dExt idxExt kExt
          indBool idxFalse idxTrue kFalse kTrue dOut idxOut kOut)
        (roFoldLoopName (funName g)))))
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [px, pz0, pz1, pz2, ws]
      (qualifyExprF GLF (guardedRoFold3Body (funName g) px pz0 pz1 pz2 ws)))
    {vpx vpz0 vpz1 vpz2 vws : Val} {wpx wpz0 wpz1 wpz2 wws out : V} {h h' : Heap GLF}
    (rpx : BTVR P cert plan (bigFast P cert) h (.base (.data dUList)) vpx wpx)
    (rpz0 : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz0 wpz0)
    (rpz1 : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz1 wpz1)
    (rpz2 : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vpz2 wpz2)
    (rws : BTVR P cert plan (bigFast P cert) h (.base (.data dEList)) vws wws)
    (ev : EvalFnN world d (qualified (funName g)) [wpx, wpz0, wpz1, wpz2, wws] h out h') :
    ∃ steps, steps < d ∧ ∃ ok e0 e1 e2,
      RoFold3Trace kUNil kUCons kByte kENil kECons kExt vpx vpz0 vpz1 vpz2 vws steps (ok, e0, e1, e2) ∧
      RoFold3OutMatches dExt idxExt dOut idxOut kExt kOut indBool idxFalse idxTrue kFalse kTrue
        h' out ok e0 e1 e2 := by
  unfold roFold3ParamNamesOk roFold2ParamNamesOk at hnames
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnames
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h04⟩, h12⟩, h14⟩, h24⟩, h03⟩, h13⟩, h23⟩, h34⟩ := hnames
  obtain ⟨_, body⟩ := evalFnN_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_guardedRoFold3Body _ _ _ _ _ _) ev
  simp only [guardedRoFold3Body, Lower.callE, Lower.vE, Lower.litE,
    Lower.qualifyExprF, Lower.qualifyExpr, qualifyName_roFoldLoop,
    Aiur.Generic.Expr.map, List.map_cons, List.map_nil, Option.map_some, Nat.cast_zero] at body
  obtain ⟨d', _, _, hlt, hargs, hcal⟩ := evalExprN_call_inv body
  cases hargs with | cons ea0 ta0 =>
  cases ta0 with | cons ea1 ta1 =>
  cases ta1 with | cons ea2 ta2 =>
  cases ta2 with | cons ea3 ta3 =>
  cases ta3 with | cons ea4 ta4 =>
  cases ta4 with | cons ea5 ta5 =>
  cases ta5 with | cons ea6 ta6 =>
  cases ta6 with | cons ea7 ta7 =>
  cases ta7 with | cons ea8 ta8 =>
  cases ta8 with | cons ea9 ta9 =>
  cases ta9 with | cons ea10 ta10 =>
  cases ta10 with | cons ea11 ta11 =>
  cases ta11 with | cons ea12 ta12 =>
  cases ta12 with | cons ea13 ta13 =>
  cases ta13
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpx) (by simp) ea0
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpz0) (by simp [List.find?, beq_eq_false_iff_ne.mpr h01]) ea1
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpz1)
    (by simp [List.find?, beq_eq_false_iff_ne.mpr h02, beq_eq_false_iff_ne.mpr h12]) ea2
  obtain ⟨rfl, rfl⟩ := readVarN (v := wpz2)
    (by simp [List.find?, beq_eq_false_iff_ne.mpr h03, beq_eq_false_iff_ne.mpr h13,
              beq_eq_false_iff_ne.mpr h23]) ea3
  obtain ⟨rfl, rfl⟩ := readVarN (v := wws)
    (by simp [List.find?, beq_eq_false_iff_ne.mpr h04, beq_eq_false_iff_ne.mpr h14,
              beq_eq_false_iff_ne.mpr h24, beq_eq_false_iff_ne.mpr h34]) ea4
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea5
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea6
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea7
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea8
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea9
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea10
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea11
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea12
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ea13
  obtain ⟨steps, hle, ok, e0, e1, e2, htr, hmatch⟩ :=
    guardedRoFold3Loop_world agree kw gw LU LE wfEnc wfLoop d'
      (a0 := extValZero) (a1 := extValZero) (a2 := extValZero) rpx rpz0 rpz1 rpz2 rws hcal
  refine ⟨steps, Nat.lt_of_le_of_lt hle hlt, ok, e0, e1, e2, htr, ?_⟩
  simpa [extVal_zero_add] using hmatch

end AiurEval

/-! ## Section 4: Symbolic FIR Matchers & Relative Clock Bounds (`0, 1`) -/

section FirMatch

/-- Constructor keys characterizing the list, byte, extension, boolean, and output types of a
row-opening fold. -/
structure RoKeys where
  kUNil   : CtorKey
  kUCons  : CtorKey
  kByte   : CtorKey
  kENil   : CtorKey
  kECons  : CtorKey
  kExt    : CtorKey
  kFalse  : CtorKey
  kTrue   : CtorKey
  kOut    : CtorKey
  deriving DecidableEq

/-- Decidable callee classifiers for `glValBytes`, `glSub`, `extMul`, and `extAdd` in `P`. -/
structure RoCallees where
  isGlValBytes : FunId → Bool
  isGlSub      : FunId → Bool
  isExtMul     : FunId → Bool
  isExtAdd     : FunId → Bool

/-- Soundness assumptions on `RoCallees` for `P`. -/
structure RoCalleesSound (P : Program) (K : RoKeys) (C : RoCallees) : Prop where
  glValBytes : ∀ f, C.isGlValBytes f = true →
    ∀ (c : CtorInfo), c.key = K.kByte → ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      Fir.run P 2 f [.ctor c [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                              .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]] =
        .ok (.lit (.nat (((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF).val)))
  glSub : ∀ f, C.isGlSub f = true → ∀ a b : Nat,
    Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (((a : GLF) - (b : GLF)).val)))
  extMul : ∀ f, C.isExtMul f = true →
    ∃ cOut : CtorInfo, cOut.key = K.kExt ∧ cOut.arity = 3 ∧
      ∀ (ca cb : CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
        ca.key = K.kExt → cb.key = K.kExt →
        Fir.run P 2 f [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
                       .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
          .ok (.ctor cOut [
            .lit (.nat (extMulC0 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
            .lit (.nat (extMulC1 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
            .lit (.nat (extMulC2 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)])
  extAdd : ∀ f, C.isExtAdd f = true →
    ∃ cOut : CtorInfo, cOut.key = K.kExt ∧ cOut.arity = 3 ∧
      ∀ (ca cb : CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
        ca.key = K.kExt → cb.key = K.kExt →
        Fir.run P 2 f [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
                       .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
          .ok (.ctor cOut [
            .lit (.nat (((a0 : GLF) + (b0 : GLF)).val)),
            .lit (.nat (((a1 : GLF) + (b1 : GLF)).val)),
            .lit (.nat (((a2 : GLF) + (b2 : GLF)).val))])

/-- Output `Fir.Val` predicate for 2-point `roFold`. -/
def RoFold2FirOut (K : RoKeys) (ok : Bool) (e0 e1 : ExtVal) (v : Val) : Prop :=
  ∃ cOut cB cE0 cE1 : CtorInfo,
    cOut.key = K.kOut ∧ cB.key = (if ok then K.kTrue else K.kFalse) ∧
    cE0.key = K.kExt ∧ cE1.key = K.kExt ∧
    v = .ctor cOut [.ctor cB [],
      .ctor cE0 [.lit (.nat (if ok then e0.1.val else 0)),
                 .lit (.nat (if ok then e0.2.1.val else 0)),
                 .lit (.nat (if ok then e0.2.2.val else 0))],
      .ctor cE1 [.lit (.nat (if ok then e1.1.val else 0)),
                 .lit (.nat (if ok then e1.2.1.val else 0)),
                 .lit (.nat (if ok then e1.2.2.val else 0))]]

/-- Output `Fir.Val` predicate for 3-point `roFold`. -/
def RoFold3FirOut (K : RoKeys) (ok : Bool) (e0 e1 e2 : ExtVal) (v : Val) : Prop :=
  ∃ cOut cB cE0 cE1 cE2 : CtorInfo,
    cOut.key = K.kOut ∧ cB.key = (if ok then K.kTrue else K.kFalse) ∧
    cE0.key = K.kExt ∧ cE1.key = K.kExt ∧ cE2.key = K.kExt ∧
    v = .ctor cOut [.ctor cB [],
      .ctor cE0 [.lit (.nat (if ok then e0.1.val else 0)),
                 .lit (.nat (if ok then e0.2.1.val else 0)),
                 .lit (.nat (if ok then e0.2.2.val else 0))],
      .ctor cE1 [.lit (.nat (if ok then e1.1.val else 0)),
                 .lit (.nat (if ok then e1.2.1.val else 0)),
                 .lit (.nat (if ok then e1.2.2.val else 0))],
      .ctor cE2 [.lit (.nat (if ok then e2.1.val else 0)),
                 .lit (.nat (if ok then e2.2.1.val else 0)),
                 .lit (.nat (if ok then e2.2.2.val else 0))]]

private inductive RoSymVal where
  | px
  | pz (i : Fin 3)
  | ws
  | lane
  | pxr
  | z (i : Fin 3)
  | r (i : Fin 3)
  | w
  | wr
  | wsNil
  | recRes
  | recResWsNil
  | recOk
  | recE (i : Fin 3)
  | laneVal
  | zc (i : Fin 3) (j : Fin 3)
  | d0 (i : Fin 3)
  | dExt (i : Fin 3)
  | prod (i : Fin 3)
  | acc (i : Fin 3)
  | zeroNat
  | extZeroVal
  | boolVal (b : Bool)
  | outConst (ok : Bool)
  | outStep
  | ignored
  deriving DecidableEq

private structure RoState where
  px    : Option Bool := none
  pz0   : Option Bool := none
  pz1   : Option Bool := none
  pz2   : Option Bool := none
  ws    : Option Bool := none
  recOk : Option Bool := none
  deriving DecidableEq

private structure RoJp where
  id     : Fir.JoinId
  params : List Var
  senv   : List (Var × RoSymVal)
  body   : Code

private def roPickAlt (key : CtorKey) : List Alt → Option Code → Option Code
  | [], d => d
  | .mk key' body :: rest, d => if key' = key then some body else roPickAlt key rest d

private theorem roPickAlt_size_le {key : CtorKey} :
    ∀ {alts : List Alt} {d : Option Code} {body : Code},
      roPickAlt key alts d = some body →
      body.size ≤ Code.altsSize alts + Code.optSize d
  | [], none, _, h => by simp [roPickAlt] at h
  | [], some c, body, h => by
    simp only [roPickAlt, Option.some.injEq] at h; subst h
    simp [Code.altsSize, Code.optSize]
  | .mk key' b :: rest, d, body, h => by
    simp only [roPickAlt] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp only [Code.altsSize]; omega
    · have ih := roPickAlt_size_le h
      simp only [Code.altsSize]; omega

private theorem evalAlts_of_roPickAlt {P : Program} {k : Nat} {ρ : Fir.Env} {J : List Fir.JEntry}
    {key : CtorKey} :
    ∀ {alts : List Alt} {d : Option Code} {body : Code},
      roPickAlt key alts d = some body →
      Fir.evalAlts P k ρ J key alts d = Fir.eval P k ρ J body
  | [], none, _, h => by simp [roPickAlt] at h
  | [], some c, body, h => by
    simp only [roPickAlt, Option.some.injEq] at h; subst h
    simp [Fir.evalAlts_nil]
  | .mk key' b :: rest, d, body, h => by
    simp only [roPickAlt] at h
    rw [Fir.evalAlts_cons]
    split at h
    · next heq =>
      simp only [Option.some.injEq] at h; subst h
      simp [heq]
    · next hne =>
      simp only [hne, ↓reduceIte]
      exact evalAlts_of_roPickAlt h

private def readRoArg (senv : List (Var × RoSymVal)) : Arg → Option RoSymVal
  | .var v => (senv.find? (·.1 == v)).map Prod.snd
  | .lit (.nat 0) => some .zeroNat
  | .lit _ => some .ignored
  | .erased => some .ignored

private def bindRoAll (senv : List (Var × RoSymVal)) :
    List Var → List RoSymVal → List (Var × RoSymVal)
  | x :: xs, v :: vs => bindRoAll ((x, v) :: senv) xs vs
  | _, _ => senv

private def readRoArgs (senv : List (Var × RoSymVal)) : List Arg → Option (List RoSymVal)
  | [] => some []
  | a :: as =>
    match readRoArg senv a, readRoArgs senv as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

private def lookupRoJp (j : Fir.JoinId) : List RoJp → Option (RoJp × List RoJp)
  | [] => none
  | e :: rest => if e.id == j then some (e, rest) else lookupRoJp j rest

private def isZeroExtVal (kExt : CtorKey) : Val → Bool
  | .ctor c [.lit (.nat 0), .lit (.nat 0), .lit (.nat 0)] => c.key == kExt
  | _ => false

/-- Classify a 0-arity CAF call `Fir.run P 2 f []` into a symbolic constant. -/
private def classifyCaf (P : Program) (K : RoKeys) (arity3 : Bool) (f : FunId) : Option RoSymVal :=
  match Fir.run P 2 f [] with
  | .ok (.lit (.nat 0)) => some .zeroNat
  | .ok (.ctor c []) =>
    if c.key == K.kENil then some .wsNil
    else if c.key == K.kFalse then some (.boolVal false)
    else if c.key == K.kTrue then some (.boolVal true)
    else none
  | .ok (.ctor c [.lit (.nat 0), .lit (.nat 0), .lit (.nat 0)]) =>
    if c.key == K.kExt then some .extZeroVal else none
  | .ok (.ctor cOut [.ctor cB [], v0, v1]) =>
    if !arity3 && cOut.key == K.kOut && isZeroExtVal K.kExt v0 && isZeroExtVal K.kExt v1 then
      if cB.key == K.kFalse then some (.outConst false)
      else if cB.key == K.kTrue then some (.outConst true)
      else none
    else none
  | .ok (.ctor cOut [.ctor cB [], v0, v1, v2]) =>
    if arity3 && cOut.key == K.kOut &&
        isZeroExtVal K.kExt v0 && isZeroExtVal K.kExt v1 && isZeroExtVal K.kExt v2 then
      if cB.key == K.kFalse then some (.outConst false)
      else if cB.key == K.kTrue then some (.outConst true)
      else none
    else none
  | _ => none

private def roRetMatches (arity3 : Bool) (st : RoState) (sv : RoSymVal) : Bool :=
  match st.px with
  | some false =>
    match st.pz0, st.pz1, st.pz2 with
    | some false, some false, some false => !arity3 || sv == .outConst true
    | some false, some false, none => !arity3 && sv == .outConst true
    | some true, _, _ => sv == .outConst false
    | some false, some true, _ => sv == .outConst false
    | some false, some false, some true => arity3 && sv == .outConst false
    | _, _, _ => false
  | some true =>
    match st.pz0, st.pz1, st.pz2 with
    | some false, _, _ => sv == .outConst false
    | some true, some false, _ => sv == .outConst false
    | some true, some true, some false => arity3 && sv == .outConst false
    | some true, some true, p2 =>
      let p2ok := if arity3 then p2 == some true else true
      if !p2ok then false
      else
        match st.ws with
        | some false => sv == .recResWsNil
        | some true =>
          match st.recOk with
          | some false => sv == .outConst false || sv == .recRes
          | some true => sv == .outStep
          | none => false
        | none => false
    | _, _, _ => false
  | none => false

private def isWsNilSym : RoSymVal → Bool
  | .ws => true
  | .wsNil => true
  | _ => false

private def allConsMatched (arity3 : Bool) (st : RoState) : Bool :=
  st.px == some true && st.pz0 == some true && st.pz1 == some true &&
  (!arity3 || st.pz2 == some true) && st.ws == some true

private def stepRoProj (K : RoKeys) (arity3 : Bool) (st : RoState)
    (key : CtorKey) (i : Nat) : RoSymVal → Option RoSymVal
  | .px =>
    if key == K.kUCons && st.px == some true then
      match i with | 0 => some .lane | 1 => some .pxr | _ => none
    else none
  | .pz m =>
    let okM := match m.val with
      | 0 => st.pz0 == some true
      | 1 => st.pz1 == some true
      | _ => arity3 && st.pz2 == some true
    if key == K.kECons && okM then
      match i with | 0 => some (.z m) | 1 => some (.r m) | _ => none
    else none
  | .ws =>
    if key == K.kECons && st.ws == some true then
      match i with | 0 => some .w | 1 => some .wr | _ => none
    else none
  | .z m =>
    if key == K.kExt && allConsMatched arity3 st && (arity3 || m.val < 2) then
      if h : i < 3 then some (.zc m ⟨i, h⟩) else none
    else none
  | .recRes =>
    if key == K.kOut then
      match i with
      | 0 => some .recOk
      | 1 => some (.recE ⟨0, by decide⟩)
      | 2 => some (.recE ⟨1, by decide⟩)
      | 3 => if arity3 then some (.recE ⟨2, by decide⟩) else none
      | _ => none
    else none
  | _ => none

private def checkRoCode (P : Program) (K : RoKeys) (C : RoCallees) (g : FunId) (arity3 : Bool)
    (jpFuel : Nat) (st : RoState) (senv : List (Var × RoSymVal)) (jps : List RoJp)
    (code : Code) : Bool :=
  match code with
  | .bind x (.arg a) k =>
    match readRoArg senv a with
    | some sv => checkRoCode P K C g arity3 jpFuel st ((x, sv) :: senv) jps k
    | none => false
  | .bind x (.ctor c as) k =>
    match readRoArgs senv as with
    | none => false
    | some svs =>
      let sv? : Option RoSymVal :=
        if c.arity != svs.length then none
        else if c.key == K.kENil && svs == [] then some .wsNil
        else if c.key == K.kFalse && svs == [] then some (.boolVal false)
        else if c.key == K.kTrue && svs == [] then some (.boolVal true)
        else if c.key == K.kExt then
          match svs with
          | [.zeroNat, .zeroNat, .zeroNat] => some .extZeroVal
          | [.d0 i, .zc i1 ⟨1, _⟩, .zc i2 ⟨2, _⟩] =>
            if i == i1 && i == i2 then some (.dExt i) else none
          | _ => none
        else if c.key == K.kOut then
          if !arity3 then
            match svs with
            | [.boolVal b, .extZeroVal, .extZeroVal] => some (.outConst b)
            | [.boolVal true, .acc ⟨0, _⟩, .acc ⟨1, _⟩] => some .outStep
            | _ => none
          else
            match svs with
            | [.boolVal b, .extZeroVal, .extZeroVal, .extZeroVal] => some (.outConst b)
            | [.boolVal true, .acc ⟨0, _⟩, .acc ⟨1, _⟩, .acc ⟨2, _⟩] => some .outStep
            | _ => none
        else none
      match sv? with
      | some sv => checkRoCode P K C g arity3 jpFuel st ((x, sv) :: senv) jps k
      | none => false
  | .bind x (.proj y key i) k =>
    match (senv.find? (·.1 == y)).map Prod.snd with
    | none => false
    | some sy =>
      match stepRoProj K arity3 st key i sy with
      | some sv => checkRoCode P K C g arity3 jpFuel st ((x, sv) :: senv) jps k
      | none => false
  | .bind x (.call f as) k =>
    match readRoArgs senv as with
    | none => false
    | some svs =>
      let sv? : Option RoSymVal :=
        match svs with
        | [] => classifyCaf P K arity3 f
        | [.lane] => if C.isGlValBytes f && allConsMatched arity3 st then some .laneVal else none
        | [.zc m ⟨0, _⟩, .laneVal] => if C.isGlSub f then some (.d0 m) else none
        | [.w, .dExt m] => if C.isExtMul f then some (.prod m) else none
        | [.prod m, .recE m'] =>
          if C.isExtAdd f && m == m' then some (.acc m) else none
        | [.recE m', .prod m] =>
          if C.isExtAdd f && m == m' then some (.acc m) else none
        | [.pxr, .r ⟨0, _⟩, .r ⟨1, _⟩, sw] =>
          if !arity3 && f == g && st.px == some true && st.pz0 == some true && st.pz1 == some true then
            if st.ws == some true && sw == .wr then some .recRes
            else if st.ws == some false && isWsNilSym sw then some .recResWsNil
            else none
          else none
        | [.pxr, .r ⟨0, _⟩, .r ⟨1, _⟩, .r ⟨2, _⟩, sw] =>
          if arity3 && f == g && st.px == some true && st.pz0 == some true &&
              st.pz1 == some true && st.pz2 == some true then
            if st.ws == some true && sw == .wr then some .recRes
            else if st.ws == some false && isWsNilSym sw then some .recResWsNil
            else none
          else none
        | _ => none
      match sv? with
      | some sv => checkRoCode P K C g arity3 jpFuel st ((x, sv) :: senv) jps k
      | none => false
  | .jp j ps isRec b k =>
    if isRec then false
    else checkRoCode P K C g arity3 jpFuel st senv ({ id := j, params := ps, senv := senv, body := b } :: jps) k
  | .jmp j as =>
    match jpFuel with
    | 0 => false
    | fuel' + 1 =>
      match lookupRoJp j jps, readRoArgs senv as with
      | some (e, rest), some svs =>
        if svs.length == e.params.length then
          checkRoCode P K C g arity3 fuel' st (bindRoAll e.senv e.params svs) rest e.body
        else false
      | _, _ => false
  | .case y alts d =>
    match (senv.find? (·.1 == y)).map Prod.snd with
    | some .px =>
      if st.px.isSome then false
      else
        match _h0 : roPickAlt K.kUNil alts d, _h1 : roPickAlt K.kUCons alts d with
        | some bNil, some bCons =>
          checkRoCode P K C g arity3 jpFuel { st with px := some false } senv jps bNil &&
          checkRoCode P K C g arity3 jpFuel { st with px := some true } senv jps bCons
        | _, _ => false
    | some (.pz m) =>
      match m.val with
      | 0 =>
        if st.pz0.isSome then false
        else
          match _h0 : roPickAlt K.kENil alts d, _h1 : roPickAlt K.kECons alts d with
          | some bNil, some bCons =>
            checkRoCode P K C g arity3 jpFuel { st with pz0 := some false } senv jps bNil &&
            checkRoCode P K C g arity3 jpFuel { st with pz0 := some true } senv jps bCons
          | _, _ => false
      | 1 =>
        if st.pz1.isSome then false
        else
          match _h0 : roPickAlt K.kENil alts d, _h1 : roPickAlt K.kECons alts d with
          | some bNil, some bCons =>
            checkRoCode P K C g arity3 jpFuel { st with pz1 := some false } senv jps bNil &&
            checkRoCode P K C g arity3 jpFuel { st with pz1 := some true } senv jps bCons
          | _, _ => false
      | _ =>
        if !arity3 || st.pz2.isSome then false
        else
          match _h0 : roPickAlt K.kENil alts d, _h1 : roPickAlt K.kECons alts d with
          | some bNil, some bCons =>
            checkRoCode P K C g arity3 jpFuel { st with pz2 := some false } senv jps bNil &&
            checkRoCode P K C g arity3 jpFuel { st with pz2 := some true } senv jps bCons
          | _, _ => false
    | some .ws =>
      if st.ws.isSome then false
      else
        match _h0 : roPickAlt K.kENil alts d, _h1 : roPickAlt K.kECons alts d with
        | some bNil, some bCons =>
          checkRoCode P K C g arity3 jpFuel { st with ws := some false } senv jps bNil &&
          checkRoCode P K C g arity3 jpFuel { st with ws := some true } senv jps bCons
        | _, _ => false
    | some .recOk =>
      if st.recOk.isSome || st.ws != some true then false
      else
        match _h0 : roPickAlt K.kFalse alts d, _h1 : roPickAlt K.kTrue alts d with
        | some bF, some bT =>
          checkRoCode P K C g arity3 jpFuel { st with recOk := some false } senv jps bF &&
          checkRoCode P K C g arity3 jpFuel { st with recOk := some true } senv jps bT
        | _, _ => false
    | some (.z m) =>
      if allConsMatched arity3 st && (arity3 || m.val < 2) then
        match _h0 : roPickAlt K.kExt alts d with
        | some bE => checkRoCode P K C g arity3 jpFuel st senv jps bE
        | none => false
      else false
    | some .recRes =>
      match _h0 : roPickAlt K.kOut alts d with
      | some bO => checkRoCode P K C g arity3 jpFuel st senv jps bO
      | none => false
    | _ => false
  | .tcall f as =>
    match readRoArgs senv as with
    | some [.pxr, .r ⟨0, _⟩, .r ⟨1, _⟩, sw] =>
      !arity3 && f == g && st.px == some true && st.pz0 == some true && st.pz1 == some true &&
      st.ws == some false && isWsNilSym sw
    | some [.pxr, .r ⟨0, _⟩, .r ⟨1, _⟩, .r ⟨2, _⟩, sw] =>
      arity3 && f == g && st.px == some true && st.pz0 == some true && st.pz1 == some true &&
      st.pz2 == some true && st.ws == some false && isWsNilSym sw
    | _ => false
  | .ret a =>
    match readRoArg senv a with
    | some sv => roRetMatches arity3 st sv
    | none => false
  | _ => false
termination_by (jpFuel, code.size)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [Code.size]; omega)
    | (apply Prod.Lex.right
       first
         | (have hlt := roPickAlt_size_le _h0; simp only [Code.size]; omega)
         | (have hlt := roPickAlt_size_le _h1; simp only [Code.size]; omega))

/-- Decidable FIR matcher for 2-point `roFold2ptChecked`. -/
def matchesRoFold2 (P : Program) (K : RoKeys) (C : RoCallees) (g : FunId) (fd : Fun) : Bool :=
  match fd.params with
  | [(px, _), (pz0, _), (pz1, _), (ws, _)] =>
    px != pz0 && px != pz1 && px != ws && pz0 != pz1 && pz0 != ws && pz1 != ws &&
    checkRoCode P K C g false 4 {}
      [(ws, .ws), (pz1, .pz ⟨1, by decide⟩), (pz0, .pz ⟨0, by decide⟩), (px, .px)] [] fd.body
  | _ => false

/-- Decidable FIR matcher for 3-point `roFold3ptChecked`. -/
def matchesRoFold3 (P : Program) (K : RoKeys) (C : RoCallees) (g : FunId) (fd : Fun) : Bool :=
  match fd.params with
  | [(px, _), (pz0, _), (pz1, _), (pz2, _), (ws, _)] =>
    px != pz0 && px != pz1 && px != pz2 && px != ws &&
    pz0 != pz1 && pz0 != pz2 && pz0 != ws && pz1 != pz2 && pz1 != ws && pz2 != ws &&
    checkRoCode P K C g true 4 {}
      [(ws, .ws), (pz2, .pz ⟨2, by decide⟩), (pz1, .pz ⟨1, by decide⟩),
       (pz0, .pz ⟨0, by decide⟩), (px, .px)] [] fd.body
  | _ => false

/-! ### Soundness of `checkRoCode` -/

/-- Concrete semantic context for a single step of a 2-point or 3-point `roFold` trace. -/
private structure RoStepCtx (K : RoKeys) (arity3 : Bool) where
  vpx    : Val
  vpz0   : Val
  vpz1   : Val
  vpz2   : Val
  vws    : Val
  ok     : Bool
  e0     : ExtVal
  e1     : ExtVal
  e2     : ExtVal
  -- Optional recursive-step payloads (only needed when `st.px = some true`, etc.)
  laneV  : Option (CtorInfo × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := none
  pxrV   : Option Val := none
  zV     : Fin 3 → Option (CtorInfo × Nat × Nat × Nat) := fun _ => none
  rV     : Fin 3 → Option Val := fun _ => none
  wV     : Option (CtorInfo × Nat × Nat × Nat) := none
  wrV    : Option Val := none
  recV   : Option (Bool × ExtVal × ExtVal × ExtVal × Val) := none

private def RoOutVal (K : RoKeys) (arity3 : Bool) (ok : Bool) (e0 e1 e2 : ExtVal) (v : Val) : Prop :=
  if arity3 then RoFold3FirOut K ok e0 e1 e2 v else RoFold2FirOut K ok e0 e1 v

private theorem roOutVal_const {K : RoKeys} {arity3 : Bool} {ok : Bool} {v : Val}
    (h : RoOutVal K arity3 ok extValZero extValZero extValZero v) :
    RoOutVal K arity3 ok extValZero extValZero extValZero v := h

private def RoStateOk (K : RoKeys) (arity3 : Bool) (ctx : RoStepCtx K arity3) (st : RoState) : Prop :=
  (match st.px with
   | none => True
   | some false => ∃ cu : CtorInfo, cu.key = K.kUNil ∧ ctx.vpx = .ctor cu []
   | some true =>
     ∃ (cu : CtorInfo) (vl vt : Val), cu.key = K.kUCons ∧ ctx.vpx = .ctor cu [vl, vt] ∧
       ctx.pxrV = some vt ∧
       (match ctx.laneV with
        | some (cB, b0, b1, b2, b3, b4, b5, b6, b7) =>
          cB.key = K.kByte ∧
          vl = .ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                         .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]
        | none => True)) ∧
  (match st.pz0 with
   | none => True
   | some false => ∃ c0 : CtorInfo, c0.key = K.kENil ∧ ctx.vpz0 = .ctor c0 []
   | some true =>
     ∃ (c0 : CtorInfo) (vz vr : Val), c0.key = K.kECons ∧ ctx.vpz0 = .ctor c0 [vz, vr] ∧
       ctx.rV ⟨0, by decide⟩ = some vr ∧
       (match ctx.zV ⟨0, by decide⟩ with
        | some (cE, a0, a1, a2) =>
          cE.key = K.kExt ∧ vz = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
        | none => True)) ∧
  (match st.pz1 with
   | none => True
   | some false => ∃ c1 : CtorInfo, c1.key = K.kENil ∧ ctx.vpz1 = .ctor c1 []
   | some true =>
     ∃ (c1 : CtorInfo) (vz vr : Val), c1.key = K.kECons ∧ ctx.vpz1 = .ctor c1 [vz, vr] ∧
       ctx.rV ⟨1, by decide⟩ = some vr ∧
       (match ctx.zV ⟨1, by decide⟩ with
        | some (cE, a0, a1, a2) =>
          cE.key = K.kExt ∧ vz = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
        | none => True)) ∧
  (match st.pz2 with
   | none => True
   | some false => arity3 = true ∧ ∃ c2 : CtorInfo, c2.key = K.kENil ∧ ctx.vpz2 = .ctor c2 []
   | some true =>
     arity3 = true ∧
     ∃ (c2 : CtorInfo) (vz vr : Val), c2.key = K.kECons ∧ ctx.vpz2 = .ctor c2 [vz, vr] ∧
       ctx.rV ⟨2, by decide⟩ = some vr ∧
       (match ctx.zV ⟨2, by decide⟩ with
        | some (cE, a0, a1, a2) =>
          cE.key = K.kExt ∧ vz = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
        | none => True)) ∧
  (match st.ws with
   | none => True
   | some false => ∃ cw : CtorInfo, cw.key = K.kENil ∧ ctx.vws = .ctor cw []
   | some true =>
     ∃ (cw cEw : CtorInfo) (w0 w1 w2 : Nat) (vr : Val),
       cw.key = K.kECons ∧ cEw.key = K.kExt ∧
       ctx.vws = .ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], vr] ∧
       ctx.wV = some (cEw, w0, w1, w2) ∧ ctx.wrV = some vr) ∧
  (match st.recOk with
   | none => True
   | some b =>
     ∃ (re0 re1 re2 : ExtVal) (rv : Val),
       ctx.recV = some (b, re0, re1, re2, rv) ∧ RoOutVal K arity3 b re0 re1 re2 rv)

private def RoSymDen {K : RoKeys} {arity3 : Bool} (ctx : RoStepCtx K arity3) :
    RoSymVal → Val → Prop
  | .px, v => v = ctx.vpx
  | .pz ⟨0, _⟩, v => v = ctx.vpz0
  | .pz ⟨1, _⟩, v => v = ctx.vpz1
  | .pz ⟨2, _⟩, v => v = ctx.vpz2
  | .ws, v => v = ctx.vws
  | .lane, v =>
    match ctx.laneV with
    | some (cB, b0, b1, b2, b3, b4, b5, b6, b7) =>
      cB.key = K.kByte ∧
      v = .ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                    .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]
    | none => True
  | .pxr, v => ctx.pxrV = some v
  | .z m, v =>
    match ctx.zV m with
    | some (cE, a0, a1, a2) =>
      cE.key = K.kExt ∧ v = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
    | none => True
  | .r m, v => ctx.rV m = some v
  | .w, v =>
    ∃ cEw w0 w1 w2, ctx.wV = some (cEw, w0, w1, w2) ∧ cEw.key = K.kExt ∧
      v = .ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)]
  | .wr, v => ctx.wrV = some v
  | .wsNil, v => ∃ cw : CtorInfo, cw.key = K.kENil ∧ v = .ctor cw []
  | .recRes, v =>
    ∃ ok re0 re1 re2, ctx.recV = some (ok, re0, re1, re2, v) ∧
      RoOutVal K arity3 ok re0 re1 re2 v
  | .recResWsNil, v => RoOutVal K arity3 ctx.ok ctx.e0 ctx.e1 ctx.e2 v
  | .recOk, v =>
    ∃ ok re0 re1 re2 rv cB, ctx.recV = some (ok, re0, re1, re2, rv) ∧
      RoOutVal K arity3 ok re0 re1 re2 rv ∧
      cB.key = (if ok then K.kTrue else K.kFalse) ∧ v = .ctor cB []
  | .recE m, v =>
    ∃ ok re0 re1 re2 rv cE, ctx.recV = some (ok, re0, re1, re2, rv) ∧ cE.key = K.kExt ∧
      let ev := match m.val with | 0 => re0 | 1 => re1 | _ => re2
      v = .ctor cE [.lit (.nat (if ok then ev.1.val else 0)),
                    .lit (.nat (if ok then ev.2.1.val else 0)),
                    .lit (.nat (if ok then ev.2.2.val else 0))]
  | .laneVal, v =>
    ∃ cB b0 b1 b2 b3 b4 b5 b6 b7, ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) ∧
      v = .lit (.nat (((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF).val))
  | .zc m j, v =>
    ∃ cE a0 a1 a2, ctx.zV m = some (cE, a0, a1, a2) ∧
      v = .lit (.nat (match j.val with | 0 => a0 | 1 => a1 | _ => a2))
  | .d0 m, v =>
    ∃ cB b0 b1 b2 b3 b4 b5 b6 b7 cE a0 a1 a2,
      ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) ∧
      ctx.zV m = some (cE, a0, a1, a2) ∧
      v = .lit (.nat (((a0 : GLF) - ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)).val))
  | .dExt m, v =>
    ∃ cB b0 b1 b2 b3 b4 b5 b6 b7 cE a0 a1 a2 cD,
      ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) ∧
      ctx.zV m = some (cE, a0, a1, a2) ∧ cD.key = K.kExt ∧
      v = .ctor cD [
        .lit (.nat (((a0 : GLF) - ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)).val)),
        .lit (.nat a1), .lit (.nat a2)]
  | .prod m, v =>
    ∃ cB b0 b1 b2 b3 b4 b5 b6 b7 cE a0 a1 a2 cEw w0 w1 w2 cP,
      ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) ∧
      ctx.zV m = some (cE, a0, a1, a2) ∧ ctx.wV = some (cEw, w0, w1, w2) ∧ cP.key = K.kExt ∧
      let st := extValStep ((w0 : GLF), (w1 : GLF), (w2 : GLF)) ((a0 : GLF), (a1 : GLF), (a2 : GLF))
        ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
      v = .ctor cP [.lit (.nat st.1.val), .lit (.nat st.2.1.val), .lit (.nat st.2.2.val)]
  | .acc m, v =>
    ∃ cB b0 b1 b2 b3 b4 b5 b6 b7 cE a0 a1 a2 cEw w0 w1 w2 ok re0 re1 re2 rv cA,
      ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) ∧
      ctx.zV m = some (cE, a0, a1, a2) ∧ ctx.wV = some (cEw, w0, w1, w2) ∧
      ctx.recV = some (ok, re0, re1, re2, rv) ∧ cA.key = K.kExt ∧
      let st := extValStep ((w0 : GLF), (w1 : GLF), (w2 : GLF)) ((a0 : GLF), (a1 : GLF), (a2 : GLF))
        ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
      let re := match m.val with | 0 => re0 | 1 => re1 | _ => re2
      let tot := extValAdd st (if ok then re else extValZero)
      v = .ctor cA [.lit (.nat tot.1.val), .lit (.nat tot.2.1.val), .lit (.nat tot.2.2.val)]
  | .zeroNat, v => v = .lit (.nat 0)
  | .extZeroVal, v =>
    ∃ cE : CtorInfo, cE.key = K.kExt ∧ v = .ctor cE [.lit (.nat 0), .lit (.nat 0), .lit (.nat 0)]
  | .boolVal b, v => ∃ cB : CtorInfo, cB.key = (if b then K.kTrue else K.kFalse) ∧ v = .ctor cB []
  | .outConst b, v => RoOutVal K arity3 b extValZero extValZero extValZero v
  | .outStep, v =>
    ∃ cB b0 b1 b2 b3 b4 b5 b6 b7 cEw w0 w1 w2 ok re0 re1 re2 rv
      cE0 a00 a01 a02 cE1 a10 a11 a12,
      ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) ∧
      ctx.wV = some (cEw, w0, w1, w2) ∧
      ctx.recV = some (ok, re0, re1, re2, rv) ∧
      ctx.zV ⟨0, by decide⟩ = some (cE0, a00, a01, a02) ∧
      ctx.zV ⟨1, by decide⟩ = some (cE1, a10, a11, a12) ∧
      let vF : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
      let wF : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
      let s0 := extValAdd (extValStep wF ((a00 : GLF), (a01 : GLF), (a02 : GLF)) vF)
        (if ok then re0 else extValZero)
      let s1 := extValAdd (extValStep wF ((a10 : GLF), (a11 : GLF), (a12 : GLF)) vF)
        (if ok then re1 else extValZero)
      if arity3 then
        ∃ cE2 a20 a21 a22,
          ctx.zV ⟨2, by decide⟩ = some (cE2, a20, a21, a22) ∧
          let s2 := extValAdd (extValStep wF ((a20 : GLF), (a21 : GLF), (a22 : GLF)) vF)
            (if ok then re2 else extValZero)
          RoFold3FirOut K true s0 s1 s2 v
      else
        RoFold2FirOut K true s0 s1 v
  | .ignored, _ => True

private def RoEnvOk {K : RoKeys} {arity3 : Bool} (ctx : RoStepCtx K arity3)
    (ρ : Fir.Env) (senv : List (Var × RoSymVal)) : Prop :=
  ∀ x sv, senv.find? (·.1 == x) = some (x, sv) → ∃ v, ρ.get? x = some v ∧ RoSymDen ctx sv v

private theorem RoEnvOk.extend {K : RoKeys} {arity3 : Bool} {ctx : RoStepCtx K arity3}
    {ρ : Fir.Env} {senv : List (Var × RoSymVal)}
    (hok : RoEnvOk ctx ρ senv) (x : Var) {sv : RoSymVal} {v : Val} (hd : RoSymDen ctx sv v) :
    RoEnvOk ctx (ρ.insert x v) ((x, sv) :: senv) := by
  intro y sy hy
  simp only [List.find?] at hy
  by_cases hxy : x == y
  · have hxy' : x = y := beq_iff_eq.mp hxy
    subst hxy'
    simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hy
    subst hy
    exact ⟨v, Src.NatMap.get?_insert_self _ _ _, hd⟩
  · simp only [hxy] at hy
    have hne : x ≠ y := fun h => hxy (beq_iff_eq.mpr h)
    obtain ⟨vy, hget, hdy⟩ := hok y sy hy
    exact ⟨vy, (Src.NatMap.get?_insert_ne _ _ hne.symm).trans hget, hdy⟩

private theorem RoEnvOk.bindAll {K : RoKeys} {arity3 : Bool} {ctx : RoStepCtx K arity3}
    {ps : List Var} {svs : List RoSymVal} {vs : List Val} :
    ∀ {ρ : Fir.Env} {senv : List (Var × RoSymVal)},
      RoEnvOk ctx ρ senv → ps.length = svs.length →
      List.Forall₂ (RoSymDen ctx) svs vs →
      RoEnvOk ctx (Fir.bindAll ρ ps vs) (bindRoAll senv ps svs) := by
  induction ps generalizing svs vs with
  | nil =>
    intro ρ senv hok hlen hds
    cases hds with
    | nil => exact hok
    | cons _ _ => cases hlen
  | cons x ps ih =>
    intro ρ senv hok hlen hds
    cases hds with
    | nil => cases hlen
    | cons hd hrest =>
      exact ih (hok.extend x hd) (Nat.succ.inj hlen) hrest

private theorem evalArg_of_readRoArg {K : RoKeys} {arity3 : Bool} {ctx : RoStepCtx K arity3}
    {ρ : Fir.Env} {senv : List (Var × RoSymVal)} (hok : RoEnvOk ctx ρ senv)
    {a : Arg} {sv : RoSymVal} (h : readRoArg senv a = some sv) :
    ∃ v, a.eval ρ = some v ∧ RoSymDen ctx sv v := by
  cases a with
  | var x =>
    simp only [readRoArg] at h
    cases hf : senv.find? (·.1 == x) with
    | none => simp [hf] at h
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hp1 : p.1 = x := beq_iff_eq.mp (List.find?_some (p := fun q : Var × RoSymVal => q.1 == x) hf)
      have hfx : senv.find? (·.1 == x) = some (x, sv) := by
        rw [hf]; congr 1; exact Prod.ext hp1 h
      obtain ⟨v, hg, hd⟩ := hok x sv hfx
      exact ⟨v, hg, hd⟩
  | lit l =>
    cases l with
    | nat n =>
      cases n with
      | zero =>
        simp only [readRoArg, Option.some.injEq] at h; subst h
        exact ⟨.lit (.nat 0), rfl, rfl⟩
      | succ n =>
        simp only [readRoArg, Option.some.injEq] at h; subst h
        exact ⟨.lit (.nat (n + 1)), rfl, trivial⟩
    | str s =>
      simp only [readRoArg, Option.some.injEq] at h; subst h
      exact ⟨.lit (.str s), rfl, trivial⟩
  | erased =>
    simp only [readRoArg, Option.some.injEq] at h; subst h
    exact ⟨.erased, rfl, trivial⟩

private theorem evalArgs_of_readRoArgs {K : RoKeys} {arity3 : Bool} {ctx : RoStepCtx K arity3}
    {ρ : Fir.Env} {senv : List (Var × RoSymVal)} (hok : RoEnvOk ctx ρ senv) :
    ∀ {as : List Arg} {svs : List RoSymVal},
      readRoArgs senv as = some svs →
      ∃ vs, Fir.evalArgs ρ as = some vs ∧ List.Forall₂ (RoSymDen ctx) svs vs
  | [], _, h => by
    simp only [readRoArgs, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | a :: as, _, h => by
    simp only [readRoArgs] at h
    cases ha : readRoArg senv a with
    | none => simp [ha] at h
    | some sv =>
      cases has : readRoArgs senv as with
      | none => simp [ha, has] at h
      | some svs =>
        simp only [ha, has, Option.some.injEq] at h; subst h
        obtain ⟨v, hv, hd⟩ := evalArg_of_readRoArg hok ha
        obtain ⟨vs, hvs, hds⟩ := evalArgs_of_readRoArgs hok has
        exact ⟨v :: vs, by simp [Fir.evalArgs_cons, hv, hvs], .cons hd hds⟩

private def RoJpsOk {K : RoKeys} {arity3 : Bool} (ctx : RoStepCtx K arity3) :
    List Fir.JEntry → List RoJp → Prop
  | [], [] => True
  | e :: J, r :: jps =>
    e.id = r.id ∧ e.charged = false ∧ e.isRec = false ∧ e.params = r.params ∧ e.body = r.body ∧
    RoEnvOk ctx e.env r.senv ∧ RoJpsOk ctx J jps
  | _, _ => False

private theorem lookupRoJp_sound {K : RoKeys} {arity3 : Bool} {ctx : RoStepCtx K arity3}
    {j : Fir.JoinId} :
    ∀ {J : List Fir.JEntry} {jps : List RoJp} {r : RoJp} {rest : List RoJp},
      RoJpsOk ctx J jps → lookupRoJp j jps = some (r, rest) →
      ∃ e restJ, Fir.lookupJ j J = some (e, restJ) ∧
        e.charged = false ∧ e.isRec = false ∧ e.params = r.params ∧ e.body = r.body ∧
        RoEnvOk ctx e.env r.senv ∧ RoJpsOk ctx restJ rest
  | [], [], _, _, _, h => by simp [lookupRoJp] at h
  | _ :: _, [], _, _, hok, _ => False.elim hok
  | [], _ :: _, _, _, hok, _ => False.elim hok
  | e :: J, r :: jps, r', rest', hok, h => by
    obtain ⟨hid, hch, hrec, hps, hbd, henv, hrest⟩ := hok
    simp only [lookupRoJp] at h
    simp only [Fir.lookupJ, hid]
    by_cases heq : r.id == j
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have heq' : r.id = j := beq_iff_eq.mp heq
      simp only [heq', ↓reduceIte]
      exact ⟨e, J, rfl, hch, hrec, hps, hbd, henv, hrest⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      have hne : r.id ≠ j := fun h' => heq (beq_iff_eq.mpr h')
      simp only [hne, ↓reduceIte]
      exact lookupRoJp_sound hrest h

private theorem run_mono_ok {P : Program} {k k' : Nat} {f : FunId} {vs : List Val} {v : Val}
    (hk : k ≤ k') (h : Fir.run P k f vs = .ok v) : Fir.run P k' f vs = .ok v := by
  have hag := Fir.evalCall_agrees P hk f vs
  change Fir.evalCall P k f vs = .ok v at h
  change Fir.evalCall P k' f vs = .ok v
  rw [h] at hag
  exact hag (by simp)

private theorem isZeroExtVal_sound {kExt : CtorKey} {v : Val} (hv : isZeroExtVal kExt v = true) :
    ∃ cE : CtorInfo, cE.key = kExt ∧ v = .ctor cE [.lit (.nat 0), .lit (.nat 0), .lit (.nat 0)] := by
  unfold isZeroExtVal at hv
  split at hv
  · next cE => exact ⟨cE, beq_iff_eq.mp hv, rfl⟩
  · cases hv

private theorem classifyCaf_sound {P : Program} {K : RoKeys} {arity3 : Bool}
    {ctx : RoStepCtx K arity3} {f : FunId} {sv : RoSymVal} {k : Nat}
    (hk : 2 ≤ k) (h : classifyCaf P K arity3 f = some sv) :
    ∃ v, Fir.run P k f [] = .ok v ∧ RoSymDen ctx sv v := by
  unfold classifyCaf at h
  split at h
  · next hr =>
    simp only [Option.some.injEq] at h; subst h
    exact ⟨.lit (.nat 0), run_mono_ok hk hr, rfl⟩
  · next c hr =>
    have hrk := run_mono_ok hk hr
    split at h
    · next he =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨.ctor c [], hrk, ⟨c, beq_iff_eq.mp he, rfl⟩⟩
    · split at h
      · next hf =>
        simp only [Option.some.injEq] at h; subst h
        exact ⟨.ctor c [], hrk, ⟨c, by simp [beq_iff_eq.mp hf], rfl⟩⟩
      · split at h
        · next ht =>
          simp only [Option.some.injEq] at h; subst h
          exact ⟨.ctor c [], hrk, ⟨c, by simp [beq_iff_eq.mp ht], rfl⟩⟩
        · cases h
  · next c hr =>
    have hrk := run_mono_ok hk hr
    split at h
    · next he =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨_, hrk, ⟨c, beq_iff_eq.mp he, rfl⟩⟩
    · cases h
  · next c cB v0 v1 hr =>
    have hrk := run_mono_ok hk hr
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      obtain ⟨⟨⟨ha, hco⟩, hv0⟩, hv1⟩ := hcond
      obtain ⟨cE0, hE0, rfl⟩ := isZeroExtVal_sound hv0
      obtain ⟨cE1, hE1, rfl⟩ := isZeroExtVal_sound hv1
      split at h
      · next hf =>
        simp only [Option.some.injEq] at h; subst h
        refine ⟨_, hrk, ?_⟩
        simp only [RoSymDen, RoOutVal, ha, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut]
        exact ⟨c, cB, cE0, cE1, hco, beq_iff_eq.mp hf, hE0, hE1, rfl⟩
      · split at h
        · next ht =>
          simp only [Option.some.injEq] at h; subst h
          refine ⟨_, hrk, ?_⟩
          simp only [RoSymDen, RoOutVal, ha, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut]
          exact ⟨c, cB, cE0, cE1, hco, beq_iff_eq.mp ht, hE0, hE1, rfl⟩
        · cases h
    · cases h
  · next c cB v0 v1 v2 hr =>
    have hrk := run_mono_ok hk hr
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨ha, hco⟩, hv0⟩, hv1⟩, hv2⟩ := hcond
      obtain ⟨cE0, hE0, rfl⟩ := isZeroExtVal_sound hv0
      obtain ⟨cE1, hE1, rfl⟩ := isZeroExtVal_sound hv1
      obtain ⟨cE2, hE2, rfl⟩ := isZeroExtVal_sound hv2
      split at h
      · next hf =>
        simp only [Option.some.injEq] at h; subst h
        refine ⟨_, hrk, ?_⟩
        simp only [RoSymDen, RoOutVal, ha, ↓reduceIte, RoFold3FirOut]
        exact ⟨c, cB, cE0, cE1, cE2, hco, beq_iff_eq.mp hf, hE0, hE1, hE2, rfl⟩
      · split at h
        · next ht =>
          simp only [Option.some.injEq] at h; subst h
          refine ⟨_, hrk, ?_⟩
          simp only [RoSymDen, RoOutVal, ha, ↓reduceIte, RoFold3FirOut]
          exact ⟨c, cB, cE0, cE1, cE2, hco, beq_iff_eq.mp ht, hE0, hE1, hE2, rfl⟩
        · cases h
    · cases h
  · cases h

private theorem isWsNilSym_sound {K : RoKeys} {arity3 : Bool} {ctx : RoStepCtx K arity3}
    {sw : RoSymVal} {vwn : Val} {cw0 : CtorInfo}
    (hcw0 : cw0.key = K.kENil) (hvws0 : ctx.vws = .ctor cw0 [])
    (hwnil : isWsNilSym sw = true) (hsw : RoSymDen ctx sw vwn) :
    ∃ cw : CtorInfo, cw.key = K.kENil ∧ vwn = .ctor cw [] := by
  cases sw <;> simp [isWsNilSym] at hwnil
  · subst hsw; exact ⟨cw0, hcw0, hvws0⟩
  · exact hsw

set_option maxHeartbeats 1200000 in
/-- Core soundness of `checkRoCode` for one step of evaluation at clock `k ≥ 2`, given the
recursive-call hypotheses for the `ws = nil` and `ws = cons` sub-calls. -/
private theorem checkRoCode_sound {P : Program} {K : RoKeys} {C : RoCallees}
    {g : FunId} {arity3 : Bool}
    (hC : RoCalleesSound P K C)
    (ctx : RoStepCtx K arity3)
    {k : Nat} (hk : 2 ≤ k)
    (hRecCons : ∀ vpxr vr0 vr1 vr2 vwr,
      ctx.pxrV = some vpxr →
      ctx.rV ⟨0, by decide⟩ = some vr0 →
      ctx.rV ⟨1, by decide⟩ = some vr1 →
      (arity3 = true → ctx.rV ⟨2, by decide⟩ = some vr2) →
      ctx.wrV = some vwr →
      ∃ ok re0 re1 re2 rv,
        ctx.recV = some (ok, re0, re1, re2, rv) ∧
        RoOutVal K arity3 ok re0 re1 re2 rv ∧
        Fir.run P k g (if arity3 then [vpxr, vr0, vr1, vr2, vwr] else [vpxr, vr0, vr1, vwr]) = .ok rv)
    (hRecWsNil : ∀ vpxr vr0 vr1 vr2 vwn (cw0 cw : CtorInfo),
      ctx.pxrV = some vpxr →
      ctx.rV ⟨0, by decide⟩ = some vr0 →
      ctx.rV ⟨1, by decide⟩ = some vr1 →
      (arity3 = true → ctx.rV ⟨2, by decide⟩ = some vr2) →
      cw0.key = K.kENil → ctx.vws = .ctor cw0 [] →
      cw.key = K.kENil → vwn = .ctor cw [] →
      ∃ rv, RoOutVal K arity3 ctx.ok ctx.e0 ctx.e1 ctx.e2 rv ∧
        Fir.run P k g (if arity3 then [vpxr, vr0, vr1, vr2, vwn] else [vpxr, vr0, vr1, vwn]) = .ok rv)
    (hNilOk : (∃ cu c0 c1 : CtorInfo, cu.key = K.kUNil ∧ c0.key = K.kENil ∧ c1.key = K.kENil ∧
        ctx.vpx = .ctor cu [] ∧ ctx.vpz0 = .ctor c0 [] ∧ ctx.vpz1 = .ctor c1 [] ∧
        (arity3 = true → ∃ c2 : CtorInfo, c2.key = K.kENil ∧ ctx.vpz2 = .ctor c2 [])) →
      ctx.ok = true ∧ ctx.e0 = extValZero ∧ ctx.e1 = extValZero ∧ (arity3 = true → ctx.e2 = extValZero))
    (hFail : (∀ b, (∃ cu c0, cu.key = K.kUNil ∧ c0.key = K.kECons ∧ ctx.vpx = .ctor cu [] ∧ ∃ h t, ctx.vpz0 = .ctor c0 [h, t]) ∨
        (∃ cu c0 c1, cu.key = K.kUNil ∧ c0.key = K.kENil ∧ c1.key = K.kECons ∧ ctx.vpx = .ctor cu [] ∧ ctx.vpz0 = .ctor c0 [] ∧ ∃ h t, ctx.vpz1 = .ctor c1 [h, t]) ∨
        (arity3 = true ∧ ∃ cu c0 c1 c2, cu.key = K.kUNil ∧ c0.key = K.kENil ∧ c1.key = K.kENil ∧ c2.key = K.kECons ∧ ctx.vpx = .ctor cu [] ∧ ctx.vpz0 = .ctor c0 [] ∧ ctx.vpz1 = .ctor c1 [] ∧ ∃ h t, ctx.vpz2 = .ctor c2 [h, t]) ∨
        (∃ cu c0, cu.key = K.kUCons ∧ c0.key = K.kENil ∧ (∃ h t, ctx.vpx = .ctor cu [h, t]) ∧ ctx.vpz0 = .ctor c0 []) ∨
        (∃ cu c0 c1, cu.key = K.kUCons ∧ c0.key = K.kECons ∧ c1.key = K.kENil ∧ (∃ h t, ctx.vpx = .ctor cu [h, t]) ∧ (∃ h t, ctx.vpz0 = .ctor c0 [h, t]) ∧ ctx.vpz1 = .ctor c1 []) ∨
        (arity3 = true ∧ ∃ cu c0 c1 c2, cu.key = K.kUCons ∧ c0.key = K.kECons ∧ c1.key = K.kECons ∧ c2.key = K.kENil ∧ (∃ h t, ctx.vpx = .ctor cu [h, t]) ∧ (∃ h t, ctx.vpz0 = .ctor c0 [h, t]) ∧ (∃ h t, ctx.vpz1 = .ctor c1 [h, t]) ∧ ctx.vpz2 = .ctor c2 []) →
        b = false → ctx.ok = false))
    (hRecFalse : ∀ re0 re1 re2 rv, ctx.recV = some (false, re0, re1, re2, rv) → ctx.ok = false)
    (hRecTrue : ∀ cB b0 b1 b2 b3 b4 b5 b6 b7 cEw w0 w1 w2 re0 re1 re2 rv
      cE0 a00 a01 a02 cE1 a10 a11 a12,
      ctx.laneV = some (cB, b0, b1, b2, b3, b4, b5, b6, b7) →
      ctx.wV = some (cEw, w0, w1, w2) →
      ctx.recV = some (true, re0, re1, re2, rv) →
      ctx.zV ⟨0, by decide⟩ = some (cE0, a00, a01, a02) →
      ctx.zV ⟨1, by decide⟩ = some (cE1, a10, a11, a12) →
      let vF : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
      let wF : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
      ctx.ok = true ∧
      ctx.e0 = extValAdd (extValStep wF ((a00 : GLF), (a01 : GLF), (a02 : GLF)) vF) re0 ∧
      ctx.e1 = extValAdd (extValStep wF ((a10 : GLF), (a11 : GLF), (a12 : GLF)) vF) re1 ∧
      (∀ cE2 a20 a21 a22, arity3 = true →
        ctx.zV ⟨2, by decide⟩ = some (cE2, a20, a21, a22) →
        ctx.e2 = extValAdd (extValStep wF ((a20 : GLF), (a21 : GLF), (a22 : GLF)) vF) re2))
    (hPxCtor : (∃ cu : CtorInfo, cu.key = K.kUNil ∧ ctx.vpx = .ctor cu []) ∨
      (∃ cu vl vt, cu.key = K.kUCons ∧ ctx.vpx = .ctor cu [vl, vt] ∧ ctx.pxrV = some vt ∧
        match ctx.laneV with
        | some (cB, b0, b1, b2, b3, b4, b5, b6, b7) =>
          cB.key = K.kByte ∧
          vl = .ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                         .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]
        | none => True))
    (hPz0Ctor : (∃ c0 : CtorInfo, c0.key = K.kENil ∧ ctx.vpz0 = .ctor c0 []) ∨
      (∃ c0 vz vr, c0.key = K.kECons ∧ ctx.vpz0 = .ctor c0 [vz, vr] ∧
        ctx.rV ⟨0, by decide⟩ = some vr ∧
        match ctx.zV ⟨0, by decide⟩ with
        | some (cE, a0, a1, a2) =>
          cE.key = K.kExt ∧ vz = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
        | none => True))
    (hPz1Ctor : (∃ c1 : CtorInfo, c1.key = K.kENil ∧ ctx.vpz1 = .ctor c1 []) ∨
      (∃ c1 vz vr, c1.key = K.kECons ∧ ctx.vpz1 = .ctor c1 [vz, vr] ∧
        ctx.rV ⟨1, by decide⟩ = some vr ∧
        match ctx.zV ⟨1, by decide⟩ with
        | some (cE, a0, a1, a2) =>
          cE.key = K.kExt ∧ vz = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
        | none => True))
    (hPz2Ctor : arity3 = true →
      (∃ c2 : CtorInfo, c2.key = K.kENil ∧ ctx.vpz2 = .ctor c2 []) ∨
      (∃ c2 vz vr, c2.key = K.kECons ∧ ctx.vpz2 = .ctor c2 [vz, vr] ∧
        ctx.rV ⟨2, by decide⟩ = some vr ∧
        match ctx.zV ⟨2, by decide⟩ with
        | some (cE, a0, a1, a2) =>
          cE.key = K.kExt ∧ vz = .ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
        | none => True))
    (hWsCtor : (∃ cw : CtorInfo, cw.key = K.kENil ∧ ctx.vws = .ctor cw []) ∨
      (∃ cw cEw w0 w1 w2 vr, cw.key = K.kECons ∧ cEw.key = K.kExt ∧
        ctx.vws = .ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], vr] ∧
        ctx.wV = some (cEw, w0, w1, w2) ∧ ctx.wrV = some vr))
    (hConsPayloads :
      (∃ cu vl vt, cu.key = K.kUCons ∧ ctx.vpx = .ctor cu [vl, vt]) →
      (∃ c0 vz vr, c0.key = K.kECons ∧ ctx.vpz0 = .ctor c0 [vz, vr]) →
      (∃ c1 vz vr, c1.key = K.kECons ∧ ctx.vpz1 = .ctor c1 [vz, vr]) →
      (arity3 = true → ∃ c2 vz vr, c2.key = K.kECons ∧ ctx.vpz2 = .ctor c2 [vz, vr]) →
      (∃ cw vw vr, cw.key = K.kECons ∧ ctx.vws = .ctor cw [vw, vr]) →
      ctx.laneV.isSome = true ∧
      (∀ m : Fin 3, (arity3 = true ∨ m.val < 2) → (ctx.zV m).isSome = true)) :
    ∀ (jpFuel : Nat) (code : Code) (st : RoState) (ρ : Fir.Env) (senv : List (Var × RoSymVal))
      (J : List Fir.JEntry) (jps : List RoJp),
      RoStateOk K arity3 ctx st →
      RoEnvOk ctx ρ senv →
      RoJpsOk ctx J jps →
      checkRoCode P K C g arity3 jpFuel st senv jps code = true →
      ∃ outVal, Fir.eval P k ρ J code = .ok outVal ∧
        RoOutVal K arity3 ctx.ok ctx.e0 ctx.e1 ctx.e2 outVal := by
  intro jpFuel code
  suffices ∀ (p : Nat × Code) (st : RoState) (ρ : Fir.Env) (senv : List (Var × RoSymVal))
      (J : List Fir.JEntry) (jps : List RoJp),
      RoStateOk K arity3 ctx st →
      RoEnvOk ctx ρ senv →
      RoJpsOk ctx J jps →
      checkRoCode P K C g arity3 p.1 st senv jps p.2 = true →
      ∃ outVal, Fir.eval P k ρ J p.2 = .ok outVal ∧
        RoOutVal K arity3 ctx.ok ctx.e0 ctx.e1 ctx.e2 outVal from
    this (jpFuel, code)
  intro p
  induction p using WellFounded.induction
    (InvImage.wf (fun p : Nat × Code => (p.1, p.2.size)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf) with
  | h p ih =>
    rcases p with ⟨jpFuel, code⟩
    dsimp only
    intro st ρ senv J jps hSt hEnv hJps hchk
    match code with
    | .bind x (.arg a) k' =>
      unfold checkRoCode at hchk
      cases ha : readRoArg senv a with
      | none => simp [ha] at hchk
      | some sv =>
        simp only [ha] at hchk
        obtain ⟨v, hva, hdv⟩ := evalArg_of_readRoArg hEnv ha
        have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, k'.size) (jpFuel, (Code.bind x (.arg a) k').size) :=
          Prod.Lex.right _ (by simp [Code.size])
        obtain ⟨outVal, hev, hout⟩ :=
          ih (jpFuel, k') hlt st (ρ.insert x v) ((x, sv) :: senv) J jps hSt (hEnv.extend x hdv) hJps hchk
        refine ⟨outVal, ?_, hout⟩
        rw [Fir.eval_bind_arg, Fir.evalRhs_arg, hva]
        exact hev
    | .bind x (.ctor c as) k' =>
      unfold checkRoCode at hchk
      cases has : readRoArgs senv as with
      | none => simp [has] at hchk
      | some svs =>
        simp only [has] at hchk
        obtain ⟨vs, hvas, hds⟩ := evalArgs_of_readRoArgs hEnv has
        have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, k'.size) (jpFuel, (Code.bind x (.ctor c as) k').size) :=
          Prod.Lex.right _ (by simp [Code.size])
        have hlenVs : vs.length = svs.length := (List.Forall₂.length_eq hds).symm
        split at hchk
        · next sv hsv =>
          have hstep : c.arity = svs.length ∧ RoSymDen ctx sv (.ctor c vs) := by
            by_cases har : c.arity != svs.length
            · simp [har] at hsv
            · have harEq : c.arity = svs.length := by simpa using har
              refine ⟨harEq, ?_⟩
              simp only [har, Bool.false_eq_true, ↓reduceIte] at hsv
              split at hsv
              · next he =>
                simp only [Bool.and_eq_true, beq_iff_eq] at he
                obtain ⟨hkE, rfl⟩ := he
                cases hds; simp only [Option.some.injEq] at hsv; subst hsv
                exact ⟨c, hkE, rfl⟩
              · split at hsv
                · next hf =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hf
                  obtain ⟨hkF, rfl⟩ := hf
                  cases hds; simp only [Option.some.injEq] at hsv; subst hsv
                  exact ⟨c, hkF, rfl⟩
                · split at hsv
                  · next ht =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at ht
                    obtain ⟨hkT, rfl⟩ := ht
                    cases hds; simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨c, hkT, rfl⟩
                  · split at hsv
                    · next hkExt =>
                      have hkExt' : c.key = K.kExt := beq_iff_eq.mp hkExt
                      split at hsv
                      · rcases hds with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩⟩
                        simp only [Option.some.injEq] at hsv; subst hsv
                        simp only [RoSymDen] at h0 h1 h2; subst h0; subst h1; subst h2
                        exact ⟨c, hkExt', rfl⟩
                      · next i i1 i2 =>
                        rcases hds with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩⟩
                        split at hsv
                        · next hi =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hi
                          obtain ⟨rfl, rfl⟩ := hi
                          simp only [Option.some.injEq] at hsv; subst hsv
                          obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, hl, hz, rfl⟩ := h0
                          obtain ⟨cE', a0', a1', a2', hz1, rfl⟩ := h1
                          obtain ⟨cE'', a0'', a1'', a2'', hz2, rfl⟩ := h2
                          rw [hz] at hz1 hz2
                          simp only [Option.some.injEq, Prod.mk.injEq] at hz1 hz2
                          obtain ⟨_, _, rfl, _⟩ := hz1
                          obtain ⟨_, _, _, rfl⟩ := hz2
                          exact ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, c, hl, hz, hkExt', rfl⟩
                        · cases hsv
                      · cases hsv
                    · split at hsv
                      · next hkOut =>
                        have hkOut' : c.key = K.kOut := beq_iff_eq.mp hkOut
                        split at hsv
                        · next hA =>
                          have hAf : arity3 = false := (Bool.not_eq_true' _).mp hA
                          split at hsv
                          · rcases hds with _ | ⟨hb, _ | ⟨he0, _ | ⟨he1, _ | _⟩⟩⟩
                            simp only [Option.some.injEq] at hsv; subst hsv
                            obtain ⟨cB, hcB, rfl⟩ := hb
                            obtain ⟨cE0, hcE0, rfl⟩ := he0
                            obtain ⟨cE1, hcE1, rfl⟩ := he1
                            simp only [RoSymDen, RoOutVal, hAf, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut]
                            exact ⟨c, cB, cE0, cE1, hkOut', hcB, hcE0, hcE1, by simp [extValZero]⟩
                          · rcases hds with _ | ⟨hb, _ | ⟨ha0, _ | ⟨ha1, _ | _⟩⟩⟩
                            simp only [Option.some.injEq] at hsv; subst hsv
                            obtain ⟨cB, hcB, rfl⟩ := hb
                            obtain ⟨cB0, b0, b1, b2, b3, b4, b5, b6, b7, cE0, a00, a01, a02, cEw, w0, w1, w2,
                              ok0, re0, re1, re2, rv0, cA0, hl0, hz0, hw0, hrec0, hcA0, rfl⟩ := ha0
                            obtain ⟨cB1, b0', b1', b2', b3', b4', b5', b6', b7', cE1, a10, a11, a12, cEw', w0', w1', w2',
                              ok1, re0', re1', re2', rv1, cA1, hl1, hz1, hw1, hrec1, hcA1, rfl⟩ := ha1
                            rw [hl0] at hl1; simp only [Option.some.injEq, Prod.mk.injEq] at hl1
                            obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl1
                            rw [hw0] at hw1; simp only [Option.some.injEq, Prod.mk.injEq] at hw1
                            obtain ⟨_, rfl, rfl, rfl⟩ := hw1
                            rw [hrec0] at hrec1; simp only [Option.some.injEq, Prod.mk.injEq] at hrec1
                            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrec1
                            refine ⟨cB0, b0, b1, b2, b3, b4, b5, b6, b7, cEw, w0, w1, w2,
                              ok0, re0, re1, re2, rv0, cE0, a00, a01, a02, cE1, a10, a11, a12,
                              hl0, hw0, hrec0, hz0, hz1, ?_⟩
                            simp only [hAf, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut]
                            exact ⟨c, cB, cA0, cA1, hkOut', hcB, hcA0, hcA1, rfl⟩
                          · cases hsv
                        · next hA =>
                          have hAt : arity3 = true := Bool.eq_true_of_not_eq_false (fun hf => hA (by simp [hf]))
                          split at hsv
                          · rcases hds with _ | ⟨hb, _ | ⟨he0, _ | ⟨he1, _ | ⟨he2, _ | _⟩⟩⟩⟩
                            simp only [Option.some.injEq] at hsv; subst hsv
                            obtain ⟨cB, hcB, rfl⟩ := hb
                            obtain ⟨cE0, hcE0, rfl⟩ := he0
                            obtain ⟨cE1, hcE1, rfl⟩ := he1
                            obtain ⟨cE2, hcE2, rfl⟩ := he2
                            simp only [RoSymDen, RoOutVal, hAt, ↓reduceIte, RoFold3FirOut]
                            exact ⟨c, cB, cE0, cE1, cE2, hkOut', hcB, hcE0, hcE1, hcE2, by simp [extValZero]⟩
                          · rcases hds with _ | ⟨hb, _ | ⟨ha0, _ | ⟨ha1, _ | ⟨ha2, _ | _⟩⟩⟩⟩
                            simp only [Option.some.injEq] at hsv; subst hsv
                            obtain ⟨cB, hcB, rfl⟩ := hb
                            obtain ⟨cB0, b0, b1, b2, b3, b4, b5, b6, b7, cE0, a00, a01, a02, cEw, w0, w1, w2,
                              ok0, re0, re1, re2, rv0, cA0, hl0, hz0, hw0, hrec0, hcA0, rfl⟩ := ha0
                            obtain ⟨cB1, b0', b1', b2', b3', b4', b5', b6', b7', cE1, a10, a11, a12, cEw', w0', w1', w2',
                              ok1, re0', re1', re2', rv1, cA1, hl1, hz1, hw1, hrec1, hcA1, rfl⟩ := ha1
                            obtain ⟨cB2, b0'', b1'', b2'', b3'', b4'', b5'', b6'', b7'', cE2, a20, a21, a22, cEw'', w0'', w1'', w2'',
                              ok2, re0'', re1'', re2'', rv2, cA2, hl2, hz2, hw2, hrec2, hcA2, rfl⟩ := ha2
                            rw [hl0] at hl1 hl2; simp only [Option.some.injEq, Prod.mk.injEq] at hl1 hl2
                            obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl1
                            obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl2
                            rw [hw0] at hw1 hw2; simp only [Option.some.injEq, Prod.mk.injEq] at hw1 hw2
                            obtain ⟨_, rfl, rfl, rfl⟩ := hw1
                            obtain ⟨_, rfl, rfl, rfl⟩ := hw2
                            rw [hrec0] at hrec1 hrec2; simp only [Option.some.injEq, Prod.mk.injEq] at hrec1 hrec2
                            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrec1
                            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrec2
                            refine ⟨cB0, b0, b1, b2, b3, b4, b5, b6, b7, cEw, w0, w1, w2,
                              ok0, re0, re1, re2, rv0, cE0, a00, a01, a02, cE1, a10, a11, a12,
                              hl0, hw0, hrec0, hz0, hz1, ?_⟩
                            simp only [hAt, ↓reduceIte]
                            exact ⟨cE2, a20, a21, a22, hz2, c, cB, cA0, cA1, cA2, hkOut', hcB, hcA0, hcA1, hcA2, rfl⟩
                          · cases hsv
                      · cases hsv
          obtain ⟨outVal, hev, hout⟩ :=
            ih (jpFuel, k') hlt st (ρ.insert x (.ctor c vs)) ((x, sv) :: senv) J jps hSt
              (hEnv.extend x hstep.2) hJps hchk
          refine ⟨outVal, ?_, hout⟩
          rw [Fir.eval_bind_ctor, Fir.evalRhs_ctor, hvas]
          have hlenEq : vs.length = c.arity := hlenVs.trans hstep.1.symm
          simp only [Sem.Result.ofOption, hlenEq, ↓reduceIte, Sem.Result.bind]
          exact hev
        · cases hchk
    | .bind x (.proj y key i) k' =>
      unfold checkRoCode at hchk
      have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, k'.size) (jpFuel, (Code.bind x (.proj y key i) k').size) :=
        Prod.Lex.right _ (by simp [Code.size])
      cases hfy : senv.find? (·.1 == y) with
      | none => simp [hfy] at hchk
      | some p =>
        have hp1 : p.1 = y := beq_iff_eq.mp (List.find?_some (p := fun q : Var × RoSymVal => q.1 == y) hfy)
        have hfy' : senv.find? (·.1 == y) = some (y, p.2) := by rw [hfy]; congr 1; exact Prod.ext hp1 rfl
        obtain ⟨vy, hgy, hdy⟩ := hEnv y p.2 hfy'
        simp only [hfy, Option.map_some] at hchk
        cases hsv : stepRoProj K arity3 st key i p.2 with
        | none => simp [hsv] at hchk
        | some sv =>
          simp only [hsv] at hchk
          have hproj : ∃ vp, Fir.evalRhs P ρ (.proj y key i) = .ok vp ∧ RoSymDen ctx sv vp := by
            rcases hSt with ⟨hSpx, hSpz0, hSpz1, hSpz2, hSws, hSrec⟩
            match hp2 : p.2 with
            | .px =>
              rw [hp2] at hsv hdy; subst hdy; simp only [stepRoProj] at hsv
              split at hsv
              · next hcond =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hspx⟩ := hcond
                rw [hspx] at hSpx
                obtain ⟨cu, vl, vt, hcu, hvpx, hpxr, hlane⟩ := hSpx
                match i with
                | 0 =>
                  simp only [Option.some.injEq] at hsv; subst hsv
                  refine ⟨vl, ?_, hlane⟩
                  simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpx, Fir.Val.asCtor, hcu]
                | 1 =>
                  simp only [Option.some.injEq] at hsv; subst hsv
                  refine ⟨vt, ?_, hpxr⟩
                  simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpx, Fir.Val.asCtor, hcu]
                | _ + 2 => cases hsv
              · cases hsv
            | .pz m =>
              rw [hp2] at hsv hdy; simp only [stepRoProj] at hsv
              match hm : m with
              | ⟨0, _⟩ =>
                subst hdy; simp only at hsv
                split at hsv
                · next hcond =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨rfl, hokm⟩ := hcond
                  rw [hokm] at hSpz0
                  obtain ⟨c0, vz, vr, hc0, hvpz0, hr0, hz0⟩ := hSpz0
                  match i with
                  | 0 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨vz, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpz0, Fir.Val.asCtor, hc0], hz0⟩
                  | 1 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨vr, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpz0, Fir.Val.asCtor, hc0], hr0⟩
                  | _ + 2 => cases hsv
                · cases hsv
              | ⟨1, _⟩ =>
                subst hdy; simp only at hsv
                split at hsv
                · next hcond =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨rfl, hokm⟩ := hcond
                  rw [hokm] at hSpz1
                  obtain ⟨c1, vz, vr, hc1, hvpz1, hr1, hz1⟩ := hSpz1
                  match i with
                  | 0 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨vz, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpz1, Fir.Val.asCtor, hc1], hz1⟩
                  | 1 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨vr, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpz1, Fir.Val.asCtor, hc1], hr1⟩
                  | _ + 2 => cases hsv
                · cases hsv
              | ⟨2, _⟩ =>
                subst hdy; simp only at hsv
                split at hsv
                · next hcond =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨rfl, _, hokm⟩ := hcond
                  rw [hokm] at hSpz2
                  obtain ⟨_, c2, vz, vr, hc2, hvpz2, hr2, hz2⟩ := hSpz2
                  match i with
                  | 0 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨vz, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpz2, Fir.Val.asCtor, hc2], hz2⟩
                  | 1 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨vr, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvpz2, Fir.Val.asCtor, hc2], hr2⟩
                  | _ + 2 => cases hsv
                · cases hsv
            | .ws =>
              rw [hp2] at hsv hdy; subst hdy; simp only [stepRoProj] at hsv
              split at hsv
              · next hcond =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hsws⟩ := hcond
                rw [hsws] at hSws
                obtain ⟨cw, cEw, w0, w1, w2, vr, hcw, hcEw, hvws, hwv, hwrv⟩ := hSws
                match i with
                | 0 =>
                  simp only [Option.some.injEq] at hsv; subst hsv
                  exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvws, Fir.Val.asCtor, hcw],
                    ⟨cEw, w0, w1, w2, hwv, hcEw, rfl⟩⟩
                | 1 =>
                  simp only [Option.some.injEq] at hsv; subst hsv
                  exact ⟨vr, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, hvws, Fir.Val.asCtor, hcw], hwrv⟩
                | _ + 2 => cases hsv
              · cases hsv
            | .z m =>
              rw [hp2] at hsv hdy; simp only [stepRoProj] at hsv
              split at hsv
              · next hcond =>
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                obtain ⟨⟨rfl, hac⟩, hmok⟩ := hcond
                simp only [allConsMatched, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                  beq_iff_eq] at hac
                obtain ⟨⟨⟨⟨hpxt, hp0t⟩, hp1t⟩, hp2t⟩, hwst⟩ := hac
                rw [hpxt] at hSpx; rw [hp0t] at hSpz0; rw [hp1t] at hSpz1; rw [hwst] at hSws
                obtain ⟨cu, vl, vt, hcu, hvpx, _, _⟩ := hSpx
                obtain ⟨c0, vz0, vr0, hc0, hvpz0, _, _⟩ := hSpz0
                obtain ⟨c1, vz1, vr1, hc1, hvpz1, _, _⟩ := hSpz1
                obtain ⟨cw, cEw, w0, w1, w2, vrw, hcw, _, hvws, _, _⟩ := hSws
                have hp2c : arity3 = true → ∃ c2 vz vr, c2.key = K.kECons ∧ ctx.vpz2 = .ctor c2 [vz, vr] := by
                  intro hA
                  rcases hp2t with hF | hp2eq
                  · rw [hA] at hF; cases hF
                  · rw [hp2eq] at hSpz2
                    obtain ⟨_, c2, vz2, vr2, hc2, hvpz2, _, _⟩ := hSpz2
                    exact ⟨c2, vz2, vr2, hc2, hvpz2⟩
                have hzSome := (hConsPayloads ⟨cu, vl, vt, hcu, hvpx⟩ ⟨c0, vz0, vr0, hc0, hvpz0⟩
                  ⟨c1, vz1, vr1, hc1, hvpz1⟩ hp2c ⟨cw, _, vrw, hcw, hvws⟩).2 m hmok
                split at hsv
                · next hi =>
                  simp only [Option.some.injEq] at hsv; subst hsv
                  cases hzm : ctx.zV m with
                  | none => simp [hzm] at hzSome
                  | some t =>
                    rcases t with ⟨cE, a0, a1, a2⟩
                    simp only [RoSymDen, hzm] at hdy
                    obtain ⟨hcE, rfl⟩ := hdy
                    match i, hi with
                    | 0, _ => exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcE], ⟨cE, a0, a1, a2, hzm, rfl⟩⟩
                    | 1, _ => exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcE], ⟨cE, a0, a1, a2, hzm, rfl⟩⟩
                    | 2, _ => exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcE], ⟨cE, a0, a1, a2, hzm, rfl⟩⟩
                · cases hsv
              · cases hsv
            | .recRes =>
              rw [hp2] at hsv hdy; simp only [stepRoProj] at hsv
              split at hsv
              · next hkO =>
                have hkO' : key = K.kOut := beq_iff_eq.mp hkO
                subst hkO'
                obtain ⟨ok, re0, re1, re2, hrv, houtR⟩ := hdy
                by_cases hA : arity3 = true
                · simp only [RoOutVal, hA, ↓reduceIte, RoFold3FirOut] at houtR
                  obtain ⟨cOut, cB, cE0, cE1, cE2, hcOut, hcB, hcE0, hcE1, hcE2, rfl⟩ := houtR
                  match i with
                  | 0 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cB, hrv, by simp only [RoOutVal, hA, ↓reduceIte, RoFold3FirOut]; exact ⟨cOut, cB, cE0, cE1, cE2, hcOut, hcB, hcE0, hcE1, hcE2, rfl⟩, hcB, rfl⟩⟩
                  | 1 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cE0, hrv, hcE0, rfl⟩⟩
                  | 2 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cE1, hrv, hcE1, rfl⟩⟩
                  | 3 =>
                    simp only [hA, ↓reduceIte, Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cE2, hrv, hcE2, rfl⟩⟩
                  | _ + 4 => cases hsv
                · have hAf : arity3 = false := Bool.eq_false_iff.mpr hA
                  simp only [RoOutVal, hAf, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut] at houtR
                  obtain ⟨cOut, cB, cE0, cE1, hcOut, hcB, hcE0, hcE1, rfl⟩ := houtR
                  match i with
                  | 0 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cB, hrv, by simp only [RoOutVal, hAf, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut]; exact ⟨cOut, cB, cE0, cE1, hcOut, hcB, hcE0, hcE1, rfl⟩, hcB, rfl⟩⟩
                  | 1 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cE0, hrv, hcE0, rfl⟩⟩
                  | 2 =>
                    simp only [Option.some.injEq] at hsv; subst hsv
                    exact ⟨_, by simp [Fir.evalRhs, Sem.Result.ofOption, hgy, Fir.Val.asCtor, hcOut],
                      ⟨ok, re0, re1, re2, _, cE1, hrv, hcE1, rfl⟩⟩
                  | 3 => simp [hAf] at hsv
                  | _ + 4 => cases hsv
              · cases hsv
            | .lane | .pxr | .r _ | .w | .wr | .wsNil | .recResWsNil | .recOk | .recE _
            | .laneVal | .zc _ _ | .d0 _ | .dExt _ | .prod _ | .acc _ | .zeroNat | .extZeroVal
            | .boolVal _ | .outConst _ | .outStep | .ignored =>
              rw [hp2] at hsv; simp only [stepRoProj] at hsv; cases hsv
          obtain ⟨vp, hvp, hdvp⟩ := hproj
          obtain ⟨outVal, hev, hout⟩ :=
            ih (jpFuel, k') hlt st (ρ.insert x vp) ((x, sv) :: senv) J jps hSt
              (hEnv.extend x hdvp) hJps hchk
          refine ⟨outVal, ?_, hout⟩
          rw [Fir.eval_bind_proj, hvp]
          exact hev
    | .bind x (.call f as) k' =>
      unfold checkRoCode at hchk
      cases has : readRoArgs senv as with
      | none => simp [has] at hchk
      | some svs =>
        simp only [has] at hchk
        obtain ⟨vs, hvas, hds⟩ := evalArgs_of_readRoArgs hEnv has
        have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, k'.size) (jpFuel, (Code.bind x (.call f as) k').size) :=
          Prod.Lex.right _ (by simp [Code.size])
        split at hchk
        · next sv hsv =>
          have hcall : ∃ vr, Fir.run P k f vs = .ok vr ∧ RoSymDen ctx sv vr := by
            split at hsv
            · cases hds; exact classifyCaf_sound hk hsv
            · rcases hds with _ | ⟨hl, _ | _⟩
              split at hsv
              · next hgv =>
                simp only [Bool.and_eq_true] at hgv
                obtain ⟨hgv, hac⟩ := hgv
                simp only [Option.some.injEq] at hsv; subst hsv
                simp only [allConsMatched, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                  beq_iff_eq] at hac
                obtain ⟨⟨⟨⟨hpxt, hp0t⟩, hp1t⟩, hp2t⟩, hwst⟩ := hac
                rcases hSt with ⟨hSpx, hSpz0, hSpz1, hSpz2, hSws, _⟩
                rw [hpxt] at hSpx; rw [hp0t] at hSpz0; rw [hp1t] at hSpz1; rw [hwst] at hSws
                obtain ⟨cu, vl, vt, hcu, hvpx, _, _⟩ := hSpx
                obtain ⟨c0, vz0, vr0, hc0, hvpz0, _, _⟩ := hSpz0
                obtain ⟨c1, vz1, vr1, hc1, hvpz1, _, _⟩ := hSpz1
                obtain ⟨cw, cEw, w0, w1, w2, vrw, hcw, _, hvws, _, _⟩ := hSws
                have hp2c : arity3 = true → ∃ c2 vz vr, c2.key = K.kECons ∧ ctx.vpz2 = .ctor c2 [vz, vr] := by
                  intro hA
                  rcases hp2t with hF | hp2eq
                  · rw [hA] at hF; cases hF
                  · rw [hp2eq] at hSpz2
                    obtain ⟨_, c2, vz2, vr2, hc2, hvpz2, _, _⟩ := hSpz2
                    exact ⟨c2, vz2, vr2, hc2, hvpz2⟩
                have hlSome := (hConsPayloads ⟨cu, vl, vt, hcu, hvpx⟩ ⟨c0, vz0, vr0, hc0, hvpz0⟩
                  ⟨c1, vz1, vr1, hc1, hvpz1⟩ hp2c ⟨cw, _, vrw, hcw, hvws⟩).1
                cases hlv : ctx.laneV with
                | none => simp [hlv] at hlSome
                | some t =>
                  rcases t with ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7⟩
                  simp only [RoSymDen, hlv] at hl
                  obtain ⟨hcB, rfl⟩ := hl
                  have hrun := run_mono_ok hk (hC.glValBytes f hgv cB hcB b0 b1 b2 b3 b4 b5 b6 b7)
                  exact ⟨_, hrun, ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, hlv, rfl⟩⟩
              · cases hsv
            · next m =>
              rcases hds with _ | ⟨hz0, _ | ⟨hlv, _ | _⟩⟩
              split at hsv
              · next hsub =>
                simp only [Option.some.injEq] at hsv; subst hsv
                obtain ⟨cE, a0, a1, a2, hzm, rfl⟩ := hz0
                obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, hl, rfl⟩ := hlv
                have hrun := run_mono_ok (by omega : 1 ≤ k)
                  (hC.glSub f hsub a0 ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : GLF).val))
                refine ⟨_, hrun, ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, hl, hzm, ?_⟩⟩
                simp only [ZMod.natCast_zmod_val]
              · cases hsv
            · next m =>
              rcases hds with _ | ⟨hw, _ | ⟨hd, _ | _⟩⟩
              split at hsv
              · next hmul =>
                simp only [Option.some.injEq] at hsv; subst hsv
                obtain ⟨cEw, w0, w1, w2, hwv, hcEw, rfl⟩ := hw
                obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, cD, hl, hz, hcD, rfl⟩ := hd
                obtain ⟨cOut, hcOut, _, hrun⟩ := hC.extMul f hmul
                refine ⟨_, run_mono_ok hk (hrun cEw cD w0 w1 w2 _ a1 a2 hcEw hcD),
                  ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, cEw, w0, w1, w2, cOut,
                  hl, hz, hwv, hcOut, ?_⟩⟩
                simp only [ZMod.natCast_zmod_val, extValStep, extValMul]
              · cases hsv
            · next m m' =>
              rcases hds with _ | ⟨hp, _ | ⟨hre, _ | _⟩⟩
              split at hsv
              · next hadd =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hadd
                obtain ⟨hadd, rfl⟩ := hadd
                simp only [Option.some.injEq] at hsv; subst hsv
                obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, cEw, w0, w1, w2, cP,
                  hl, hz, hwv, hcP, rfl⟩ := hp
                obtain ⟨ok, re0, re1, re2, rv, cEr, hrv, hcEr, rfl⟩ := hre
                obtain ⟨cOut, hcOut, _, hrun⟩ := hC.extAdd f hadd
                refine ⟨_, run_mono_ok hk (hrun cP cEr _ _ _ _ _ _ hcP hcEr),
                  ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, cEw, w0, w1, w2,
                  ok, re0, re1, re2, rv, cOut, hl, hz, hwv, hrv, hcOut, ?_⟩⟩
                cases ok <;> simp [extValAdd, extValZero]
              · cases hsv
            · next m' m =>
              rcases hds with _ | ⟨hre, _ | ⟨hp, _ | _⟩⟩
              split at hsv
              · next hadd =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hadd
                obtain ⟨hadd, rfl⟩ := hadd
                simp only [Option.some.injEq] at hsv; subst hsv
                obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, cEw, w0, w1, w2, cP,
                  hl, hz, hwv, hcP, rfl⟩ := hp
                obtain ⟨ok, re0, re1, re2, rv, cEr, hrv, hcEr, rfl⟩ := hre
                obtain ⟨cOut, hcOut, _, hrun⟩ := hC.extAdd f hadd
                refine ⟨_, run_mono_ok hk (hrun cEr cP _ _ _ _ _ _ hcEr hcP),
                  ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cE, a0, a1, a2, cEw, w0, w1, w2,
                  ok, re0, re1, re2, rv, cOut, hl, hz, hwv, hrv, hcOut, ?_⟩⟩
                cases ok <;> simp [extValAdd, extValZero, add_comm]
              · cases hsv
            · next sw =>
              rcases hds with _ | ⟨hpxr, _ | ⟨hr0, _ | ⟨hr1, _ | ⟨hsw, _ | _⟩⟩⟩⟩
              split at hsv
              · next hcond =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                obtain ⟨⟨⟨⟨hA, rfl⟩, _⟩, _⟩, _⟩ := hcond
                split at hsv
                · next hc1 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                  obtain ⟨_, rfl⟩ := hc1
                  simp only [Option.some.injEq] at hsv; subst hsv
                  obtain ⟨ok, re0, re1, re2, rv, hrv, hout, hrun⟩ :=
                    hRecCons _ _ _ .erased _ hpxr hr0 hr1 (by simp [hA]) hsw
                  simp only [hA, Bool.false_eq_true, ↓reduceIte] at hrun
                  exact ⟨rv, hrun, ⟨ok, re0, re1, re2, hrv, hout⟩⟩
                · split at hsv
                  · next hc2 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                    obtain ⟨hsws, hwnil⟩ := hc2
                    simp only [Option.some.injEq] at hsv; subst hsv
                    have ⟨cw0, hcw0, hvws0⟩ : ∃ cw0 : CtorInfo, cw0.key = K.kENil ∧ ctx.vws = .ctor cw0 [] := by
                      rcases hSt with ⟨_, _, _, _, hSws, _⟩; rw [hsws] at hSws; exact hSws
                    obtain ⟨cw, hcw, hveq⟩ := isWsNilSym_sound hcw0 hvws0 hwnil hsw
                    obtain ⟨rv, hout, hrun⟩ :=
                      hRecWsNil _ _ _ .erased _ cw0 cw hpxr hr0 hr1 (by simp [hA]) hcw0 hvws0 hcw hveq
                    simp only [hA, Bool.false_eq_true, ↓reduceIte] at hrun
                    exact ⟨rv, hrun, hout⟩
                  · cases hsv
              · cases hsv
            · next sw =>
              rcases hds with _ | ⟨hpxr, _ | ⟨hr0, _ | ⟨hr1, _ | ⟨hr2, _ | ⟨hsw, _ | _⟩⟩⟩⟩⟩
              split at hsv
              · next hcond =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨⟨⟨⟨⟨hA, rfl⟩, _⟩, _⟩, _⟩, _⟩ := hcond
                split at hsv
                · next hc1 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                  obtain ⟨_, rfl⟩ := hc1
                  simp only [Option.some.injEq] at hsv; subst hsv
                  obtain ⟨ok, re0, re1, re2, rv, hrv, hout, hrun⟩ :=
                    hRecCons _ _ _ _ _ hpxr hr0 hr1 (fun _ => hr2) hsw
                  simp only [hA, ↓reduceIte] at hrun
                  exact ⟨rv, hrun, ⟨ok, re0, re1, re2, hrv, hout⟩⟩
                · split at hsv
                  · next hc2 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                    obtain ⟨hsws, hwnil⟩ := hc2
                    simp only [Option.some.injEq] at hsv; subst hsv
                    have ⟨cw0, hcw0, hvws0⟩ : ∃ cw0 : CtorInfo, cw0.key = K.kENil ∧ ctx.vws = .ctor cw0 [] := by
                      rcases hSt with ⟨_, _, _, _, hSws, _⟩; rw [hsws] at hSws; exact hSws
                    obtain ⟨cw, hcw, hveq⟩ := isWsNilSym_sound hcw0 hvws0 hwnil hsw
                    obtain ⟨rv, hout, hrun⟩ :=
                      hRecWsNil _ _ _ _ _ cw0 cw hpxr hr0 hr1 (fun _ => hr2) hcw0 hvws0 hcw hveq
                    simp only [hA, ↓reduceIte] at hrun
                    exact ⟨rv, hrun, hout⟩
                  · cases hsv
              · cases hsv
            · cases hsv
          obtain ⟨vr, hrun, hdvr⟩ := hcall
          obtain ⟨outVal, hev, hout⟩ :=
            ih (jpFuel, k') hlt st (ρ.insert x vr) ((x, sv) :: senv) J jps hSt
              (hEnv.extend x hdvr) hJps hchk
          refine ⟨outVal, ?_, hout⟩
          rw [Fir.eval_bindCall, hvas]
          change ((Fir.run P k f vs).bind fun v => Fir.eval P k (ρ.insert x v) J k') = .ok outVal
          rw [hrun]
          exact hev
        · cases hchk
    | .jp j ps isRec b k' =>
      unfold checkRoCode at hchk
      cases isRec with
      | true => simp at hchk
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, k'.size) (jpFuel, (Code.jp j ps false b k').size) :=
          Prod.Lex.right _ (by simp [Code.size])
        let eJ : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := false }
        have hJps' : RoJpsOk ctx (eJ :: J) ({ id := j, params := ps, senv := senv, body := b } :: jps) :=
          ⟨rfl, rfl, rfl, rfl, rfl, hEnv, hJps⟩
        obtain ⟨outVal, hev, hout⟩ :=
          ih (jpFuel, k') hlt st ρ senv (eJ :: J) _ hSt hEnv hJps' hchk
        refine ⟨outVal, ?_, hout⟩
        rw [Fir.eval_jp]
        exact hev
    | .jmp j as =>
      unfold checkRoCode at hchk
      cases jpFuel with
      | zero => simp at hchk
      | succ fuel' =>
        simp only at hchk
        cases hlu : lookupRoJp j jps with
        | none => simp [hlu] at hchk
        | some pr =>
          rcases pr with ⟨r, rest⟩
          cases has : readRoArgs senv as with
          | none => simp [hlu, has] at hchk
          | some svs =>
            simp only [hlu, has] at hchk
            split at hchk
            · next hlen =>
              have hlen' : svs.length = r.params.length := beq_iff_eq.mp hlen
              obtain ⟨vs, hvas, hds⟩ := evalArgs_of_readRoArgs hEnv has
              obtain ⟨e, restJ, hluJ, hch, hrec, hps, hbd, henvJ, hrestJ⟩ := lookupRoJp_sound hJps hlu
              have hlenVs : vs.length = e.params.length := by
                rw [hps, ← hlen', ← List.Forall₂.length_eq hds]
              have hlt : Prod.Lex (· < ·) (· < ·) (fuel', r.body.size)
                  (fuel' + 1, (Code.jmp j as).size) :=
                Prod.Lex.left _ _ (Nat.lt_succ_self fuel')
              have henvB := henvJ.bindAll hlen'.symm hds
              obtain ⟨outVal, hev, hout⟩ :=
                ih (fuel', r.body) hlt st (Fir.bindAll e.env r.params vs)
                  (bindRoAll r.senv r.params svs) restJ rest hSt henvB hrestJ hchk
              refine ⟨outVal, ?_, hout⟩
              rw [Fir.eval_jmp, hluJ, hvas]
              simp only [Sem.Result.ofOption, Sem.Result.bind, Fir.jumpTo, hlenVs, ↓reduceIte,
                hch, Bool.false_eq_true, Fir.JEntry.after, hrec, hps, hbd]
              exact hev
            · cases hchk
    | .case y alts d =>
      unfold checkRoCode at hchk
      cases hfy : senv.find? (·.1 == y) with
      | none => simp [hfy] at hchk
      | some p =>
        have hp1 : p.1 = y := beq_iff_eq.mp (List.find?_some (p := fun q : Var × RoSymVal => q.1 == y) hfy)
        have hfy' : senv.find? (·.1 == y) = some (y, p.2) := by rw [hfy]; congr 1; exact Prod.ext hp1 rfl
        obtain ⟨vy, hgy, hdy⟩ := hEnv y p.2 hfy'
        rcases p with ⟨p1, p2⟩
        simp only [hfy, Option.map_some] at hchk
        cases p2 with
        | px =>
          dsimp only at hchk hdy; subst hdy
          cases hguard : st.px.isSome
          · rw [hguard] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            split at hchk
            · next bNil bCons h0 h1 =>
              simp only [Bool.and_eq_true] at hchk
              rcases hPxCtor with ⟨cu, hcu, hvpx⟩ | ⟨cu, vl, vt, hcu, hvpx, hpxr, hlane⟩
              · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bNil.size)
                    (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                have hSt' : RoStateOk K arity3 ctx { st with px := some false } :=
                  ⟨⟨cu, hcu, hvpx⟩, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                obtain ⟨outVal, hev, hout⟩ :=
                  ih (jpFuel, bNil) hlt _ ρ senv J jps hSt' hEnv hJps hchk.1
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, hvpx, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcu, evalAlts_of_roPickAlt h0]
                exact hev
              · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bCons.size)
                    (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h1; simp only [Code.size]; omega)
                have hSt' : RoStateOk K arity3 ctx { st with px := some true } :=
                  ⟨⟨cu, vl, vt, hcu, hvpx, hpxr, hlane⟩, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                obtain ⟨outVal, hev, hout⟩ :=
                  ih (jpFuel, bCons) hlt _ ρ senv J jps hSt' hEnv hJps hchk.2
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, hvpx, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcu, evalAlts_of_roPickAlt h1]
                exact hev
            · cases hchk
          · rw [hguard] at hchk; simp at hchk
        | pz m =>
          match hm : m with
          | ⟨0, _⟩ =>
            dsimp only at hchk hdy; subst hdy
            cases hguard : st.pz0.isSome
            · rw [hguard] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
              split at hchk
              · next bNil bCons h0 h1 =>
                simp only [Bool.and_eq_true] at hchk
                rcases hPz0Ctor with ⟨c0, hc0, hvp⟩ | ⟨c0, vz, vr, hc0, hvp, hr0, hz0⟩
                · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bNil.size) (jpFuel, (Code.case y alts d).size) :=
                    Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                  have hSt' : RoStateOk K arity3 ctx { st with pz0 := some false } :=
                    ⟨hSt.1, ⟨c0, hc0, hvp⟩, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                  obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bNil) hlt _ ρ senv J jps hSt' hEnv hJps hchk.1
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.eval_case]; simp only [hgy, hvp, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hc0, evalAlts_of_roPickAlt h0]; exact hev
                · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bCons.size) (jpFuel, (Code.case y alts d).size) :=
                    Prod.Lex.right _ (by have := roPickAlt_size_le h1; simp only [Code.size]; omega)
                  have hSt' : RoStateOk K arity3 ctx { st with pz0 := some true } :=
                    ⟨hSt.1, ⟨c0, vz, vr, hc0, hvp, hr0, hz0⟩, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                  obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bCons) hlt _ ρ senv J jps hSt' hEnv hJps hchk.2
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.eval_case]; simp only [hgy, hvp, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hc0, evalAlts_of_roPickAlt h1]; exact hev
              · cases hchk
            · rw [hguard] at hchk; simp at hchk
          | ⟨1, _⟩ =>
            dsimp only at hchk hdy; subst hdy
            cases hguard : st.pz1.isSome
            · rw [hguard] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
              split at hchk
              · next bNil bCons h0 h1 =>
                simp only [Bool.and_eq_true] at hchk
                rcases hPz1Ctor with ⟨c1, hc1, hvp⟩ | ⟨c1, vz, vr, hc1, hvp, hr1, hz1⟩
                · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bNil.size) (jpFuel, (Code.case y alts d).size) :=
                    Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                  have hSt' : RoStateOk K arity3 ctx { st with pz1 := some false } :=
                    ⟨hSt.1, hSt.2.1, ⟨c1, hc1, hvp⟩, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                  obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bNil) hlt _ ρ senv J jps hSt' hEnv hJps hchk.1
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.eval_case]; simp only [hgy, hvp, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hc1, evalAlts_of_roPickAlt h0]; exact hev
                · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bCons.size) (jpFuel, (Code.case y alts d).size) :=
                    Prod.Lex.right _ (by have := roPickAlt_size_le h1; simp only [Code.size]; omega)
                  have hSt' : RoStateOk K arity3 ctx { st with pz1 := some true } :=
                    ⟨hSt.1, hSt.2.1, ⟨c1, vz, vr, hc1, hvp, hr1, hz1⟩, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                  obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bCons) hlt _ ρ senv J jps hSt' hEnv hJps hchk.2
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.eval_case]; simp only [hgy, hvp, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hc1, evalAlts_of_roPickAlt h1]; exact hev
              · cases hchk
            · rw [hguard] at hchk; simp at hchk
          | ⟨2, _⟩ =>
            dsimp only at hchk hdy; subst hdy
            cases hguard : (!arity3 || st.pz2.isSome)
            · rw [hguard] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
              have hA : arity3 = true := Bool.eq_true_of_not_eq_false (fun hf => by simp [hf] at hguard)
              split at hchk
              · next bNil bCons h0 h1 =>
                simp only [Bool.and_eq_true] at hchk
                rcases hPz2Ctor hA with ⟨c2, hc2, hvp⟩ | ⟨c2, vz, vr, hc2, hvp, hr2, hz2⟩
                · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bNil.size) (jpFuel, (Code.case y alts d).size) :=
                    Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                  have hSt' : RoStateOk K arity3 ctx { st with pz2 := some false } :=
                    ⟨hSt.1, hSt.2.1, hSt.2.2.1, ⟨hA, c2, hc2, hvp⟩, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                  obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bNil) hlt _ ρ senv J jps hSt' hEnv hJps hchk.1
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.eval_case]; simp only [hgy, hvp, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hc2, evalAlts_of_roPickAlt h0]; exact hev
                · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bCons.size) (jpFuel, (Code.case y alts d).size) :=
                    Prod.Lex.right _ (by have := roPickAlt_size_le h1; simp only [Code.size]; omega)
                  have hSt' : RoStateOk K arity3 ctx { st with pz2 := some true } :=
                    ⟨hSt.1, hSt.2.1, hSt.2.2.1, ⟨hA, c2, vz, vr, hc2, hvp, hr2, hz2⟩, hSt.2.2.2.2.1, hSt.2.2.2.2.2⟩
                  obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bCons) hlt _ ρ senv J jps hSt' hEnv hJps hchk.2
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.eval_case]; simp only [hgy, hvp, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hc2, evalAlts_of_roPickAlt h1]; exact hev
              · cases hchk
            · rw [hguard] at hchk; simp at hchk
        | ws =>
          dsimp only at hchk hdy; subst hdy
          cases hguard : st.ws.isSome
          · rw [hguard] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            split at hchk
            · next bNil bCons h0 h1 =>
              simp only [Bool.and_eq_true] at hchk
              rcases hWsCtor with ⟨cw, hcw, hvw⟩ | ⟨cw, cEw, w0, w1, w2, vr, hcw, hcEw, hvw, hwv, hwrv⟩
              · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bNil.size) (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                have hSt' : RoStateOk K arity3 ctx { st with ws := some false } :=
                  ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, ⟨cw, hcw, hvw⟩, hSt.2.2.2.2.2⟩
                obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bNil) hlt _ ρ senv J jps hSt' hEnv hJps hchk.1
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, hvw, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcw, evalAlts_of_roPickAlt h0]; exact hev
              · have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bCons.size) (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h1; simp only [Code.size]; omega)
                have hSt' : RoStateOk K arity3 ctx { st with ws := some true } :=
                  ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, ⟨cw, cEw, w0, w1, w2, vr, hcw, hcEw, hvw, hwv, hwrv⟩, hSt.2.2.2.2.2⟩
                obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bCons) hlt _ ρ senv J jps hSt' hEnv hJps hchk.2
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, hvw, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcw, evalAlts_of_roPickAlt h1]; exact hev
            · cases hchk
          · rw [hguard] at hchk; simp at hchk
        | recOk =>
          dsimp only at hchk hdy
          cases hguard : (st.recOk.isSome || st.ws != some true)
          · rw [hguard] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            split at hchk
            · next bF bT h0 h1 =>
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨ok, re0, re1, re2, rv, cB, hrv, houtR, hcB, rfl⟩ := hdy
              cases ok
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcB
                have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bF.size) (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                have hSt' : RoStateOk K arity3 ctx { st with recOk := some false } :=
                  ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, ⟨re0, re1, re2, rv, hrv, houtR⟩⟩
                obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bF) hlt _ ρ senv J jps hSt' hEnv hJps hchk.1
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcB, evalAlts_of_roPickAlt h0]; exact hev
              · simp only [↓reduceIte] at hcB
                have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bT.size) (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h1; simp only [Code.size]; omega)
                have hSt' : RoStateOk K arity3 ctx { st with recOk := some true } :=
                  ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, ⟨re0, re1, re2, rv, hrv, houtR⟩⟩
                obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bT) hlt _ ρ senv J jps hSt' hEnv hJps hchk.2
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcB, evalAlts_of_roPickAlt h1]; exact hev
            · cases hchk
          · rw [hguard] at hchk; simp at hchk
        | z m =>
          dsimp only at hchk hdy
          cases hcond : (allConsMatched arity3 st && (arity3 || decide (m.val < 2)))
          · rw [hcond] at hchk; simp at hchk
          · rw [hcond] at hchk; simp only [↓reduceIte] at hchk
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hac, hmok⟩ := hcond
            simp only [allConsMatched, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              beq_iff_eq] at hac
            obtain ⟨⟨⟨⟨hpxt, hp0t⟩, hp1t⟩, hp2t⟩, hwst⟩ := hac
            rcases hSt with ⟨hSpx, hSpz0, hSpz1, hSpz2, hSws, hSrec⟩
            rw [hpxt] at hSpx; rw [hp0t] at hSpz0; rw [hp1t] at hSpz1; rw [hwst] at hSws
            obtain ⟨cu, vl, vt, hcu, hvpx, _, _⟩ := hSpx
            obtain ⟨c0, vz0, vr0, hc0, hvpz0, _, _⟩ := hSpz0
            obtain ⟨c1, vz1, vr1, hc1, hvpz1, _, _⟩ := hSpz1
            obtain ⟨cw, cEw, w0, w1, w2, vrw, hcw, _, hvws, _, _⟩ := hSws
            have hp2c : arity3 = true → ∃ c2 vz vr, c2.key = K.kECons ∧ ctx.vpz2 = .ctor c2 [vz, vr] := by
              intro hA
              rcases hp2t with hF | hp2eq
              · rw [hA] at hF; cases hF
              · rw [hp2eq] at hSpz2
                obtain ⟨_, c2, vz2, vr2, hc2, hvpz2, _, _⟩ := hSpz2
                exact ⟨c2, vz2, vr2, hc2, hvpz2⟩
            have hzSome := (hConsPayloads ⟨cu, vl, vt, hcu, hvpx⟩ ⟨c0, vz0, vr0, hc0, hvpz0⟩
              ⟨c1, vz1, vr1, hc1, hvpz1⟩ hp2c ⟨cw, _, vrw, hcw, hvws⟩).2 m hmok
            cases hzm : ctx.zV m with
            | none => simp [hzm] at hzSome
            | some t =>
              rcases t with ⟨cE, a0, a1, a2⟩
              simp only [RoSymDen, hzm] at hdy
              obtain ⟨hcE, rfl⟩ := hdy
              split at hchk
              · next bE h0 =>
                have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bE.size) (jpFuel, (Code.case y alts d).size) :=
                  Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
                obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bE) hlt st ρ senv J jps
                  ⟨by rw [hpxt]; exact ⟨cu, vl, vt, hcu, hvpx, ‹_›, ‹_›⟩,
                   by rw [hp0t]; exact ⟨c0, vz0, vr0, hc0, hvpz0, ‹_›, ‹_›⟩,
                   by rw [hp1t]; exact ⟨c1, vz1, vr1, hc1, hvpz1, ‹_›, ‹_›⟩,
                   hSpz2,
                   by rw [hwst]; exact ⟨cw, cEw, w0, w1, w2, vrw, hcw, ‹_›, hvws, ‹_›, ‹_›⟩,
                   hSrec⟩ hEnv hJps hchk
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.eval_case]; simp only [hgy, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hcE, evalAlts_of_roPickAlt h0]; exact hev
              · cases hchk
        | recRes =>
          dsimp only at hchk hdy
          split at hchk
          · next bO h0 =>
            obtain ⟨ok, re0, re1, re2, _, houtR⟩ := hdy
            have hcOut : ∃ cOut fs, vy = .ctor cOut fs ∧ cOut.key = K.kOut := by
              by_cases hA : arity3 = true
              · simp only [RoOutVal, hA, ↓reduceIte, RoFold3FirOut] at houtR
                obtain ⟨cOut, _, _, _, _, hkO, _, _, _, _, rfl⟩ := houtR
                exact ⟨cOut, _, rfl, hkO⟩
              · have hAf : arity3 = false := Bool.eq_false_iff.mpr hA
                simp only [RoOutVal, hAf, Bool.false_eq_true, ↓reduceIte, RoFold2FirOut] at houtR
                obtain ⟨cOut, _, _, _, hkO, _, _, _, rfl⟩ := houtR
                exact ⟨cOut, _, rfl, hkO⟩
            obtain ⟨cOut, fs, rfl, hkO⟩ := hcOut
            have hlt : Prod.Lex (· < ·) (· < ·) (jpFuel, bO.size) (jpFuel, (Code.case y alts d).size) :=
              Prod.Lex.right _ (by have := roPickAlt_size_le h0; simp only [Code.size]; omega)
            obtain ⟨outVal, hev, hout⟩ := ih (jpFuel, bO) hlt st ρ senv J jps hSt hEnv hJps hchk
            refine ⟨outVal, ?_, hout⟩
            rw [Fir.eval_case]; simp only [hgy, Sem.Result.ofOption, Sem.Result.bind, Fir.Val.asCtor, hkO, evalAlts_of_roPickAlt h0]; exact hev
          · cases hchk
        | lane | pxr | r _ | w | wr | wsNil | recResWsNil | recE _
        | laneVal | zc _ _ | d0 _ | dExt _ | prod _ | acc _ | zeroNat | extZeroVal
        | boolVal _ | outConst _ | outStep | ignored =>
          simp at hchk
    | .tcall f as =>
      unfold checkRoCode at hchk
      cases has : readRoArgs senv as with
      | none => simp [has] at hchk
      | some svs =>
        simp only [has] at hchk
        obtain ⟨vs, hvas, hds⟩ := evalArgs_of_readRoArgs hEnv has
        match svs, hds, hchk with
        | [.pxr, .r ⟨0, _⟩, .r ⟨1, _⟩, sw], .cons hpxr (.cons hr0 (.cons hr1 (.cons hsw .nil))), hchk =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
          obtain ⟨⟨⟨⟨⟨⟨hA, rfl⟩, _⟩, _⟩, _⟩, hsws⟩, hwnil⟩ := hchk
          have ⟨cw0, hcw0, hvws0⟩ : ∃ cw0 : CtorInfo, cw0.key = K.kENil ∧ ctx.vws = .ctor cw0 [] := by
            rcases hSt with ⟨_, _, _, _, hSws, _⟩; rw [hsws] at hSws; exact hSws
          obtain ⟨cw, hcw, hveq⟩ := isWsNilSym_sound hcw0 hvws0 hwnil hsw
          obtain ⟨rv, hout, hrun⟩ :=
            hRecWsNil _ _ _ .erased _ cw0 cw hpxr hr0 hr1 (by simp [hA]) hcw0 hvws0 hcw hveq
          simp only [hA, Bool.false_eq_true, ↓reduceIte] at hrun
          refine ⟨rv, ?_, hout⟩
          rw [Fir.eval_tcall, hvas]; exact hrun
        | [.pxr, .r ⟨0, _⟩, .r ⟨1, _⟩, .r ⟨2, _⟩, sw],
          .cons hpxr (.cons hr0 (.cons hr1 (.cons hr2 (.cons hsw .nil)))), hchk =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨⟨⟨⟨⟨hA, rfl⟩, _⟩, _⟩, _⟩, _⟩, hsws⟩, hwnil⟩ := hchk
          have ⟨cw0, hcw0, hvws0⟩ : ∃ cw0 : CtorInfo, cw0.key = K.kENil ∧ ctx.vws = .ctor cw0 [] := by
            rcases hSt with ⟨_, _, _, _, hSws, _⟩; rw [hsws] at hSws; exact hSws
          obtain ⟨cw, hcw, hveq⟩ := isWsNilSym_sound hcw0 hvws0 hwnil hsw
          obtain ⟨rv, hout, hrun⟩ :=
            hRecWsNil _ _ _ _ _ cw0 cw hpxr hr0 hr1 (fun _ => hr2) hcw0 hvws0 hcw hveq
          simp only [hA, ↓reduceIte] at hrun
          refine ⟨rv, ?_, hout⟩
          rw [Fir.eval_tcall, hvas]; exact hrun
    | .ret a =>
      unfold checkRoCode at hchk
      cases ha : readRoArg senv a with
      | none => simp [ha] at hchk
      | some sv =>
        simp only [ha] at hchk
        obtain ⟨v, hva, hdv⟩ := evalArg_of_readRoArg hEnv ha
        refine ⟨v, by rw [Fir.eval_ret, hva]; rfl, ?_⟩
        have hOutFalse : ∀ {x0 x1 x2 : ExtVal} {v' : Val},
            RoOutVal K arity3 false x0 x1 x2 v' →
            RoOutVal K arity3 false ctx.e0 ctx.e1 ctx.e2 v' := by
          intro _ _ _ _ hv'
          cases arity3 <;> simpa [RoOutVal, RoFold2FirOut, RoFold3FirOut] using hv'
        unfold roRetMatches at hchk
        rcases hSt with ⟨hSpx, hSpz0, hSpz1, hSpz2, hSws, hSrec⟩
        cases hpx : st.px with
        | none => simp [hpx] at hchk
        | some pxb =>
          rw [hpx] at hchk hSpx
          cases pxb with
          | false =>
            obtain ⟨cu, hcu, hvpx⟩ := hSpx
            cases hp0 : st.pz0 with
            | none => simp [hp0] at hchk
            | some p0b =>
              rw [hp0] at hchk hSpz0
              cases p0b with
              | true =>
                obtain ⟨c0, vz0, vr0, hc0, hvpz0, _, _⟩ := hSpz0
                simp only [beq_iff_eq] at hchk; subst hchk
                have hokF := hFail false (Or.inl ⟨cu, c0, hcu, hc0, hvpx, vz0, vr0, hvpz0⟩) rfl
                rw [hokF]; exact hOutFalse hdv
              | false =>
                obtain ⟨c0, hc0, hvpz0⟩ := hSpz0
                cases hp1 : st.pz1 with
                | none => simp [hp1] at hchk
                | some p1b =>
                  rw [hp1] at hchk hSpz1
                  cases p1b with
                  | true =>
                    obtain ⟨c1, vz1, vr1, hc1, hvpz1, _, _⟩ := hSpz1
                    simp only [beq_iff_eq] at hchk; subst hchk
                    have hokF := hFail false (Or.inr (Or.inl ⟨cu, c0, c1, hcu, hc0, hc1, hvpx, hvpz0, vz1, vr1, hvpz1⟩)) rfl
                    rw [hokF]; exact hOutFalse hdv
                  | false =>
                    obtain ⟨c1, hc1, hvpz1⟩ := hSpz1
                    cases hp2 : st.pz2 with
                    | none =>
                      simp only [hp2, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
                      obtain ⟨hA, rfl⟩ := hchk
                      obtain ⟨hokT, he0, he1, _⟩ := hNilOk ⟨cu, c0, c1, hcu, hc0, hc1, hvpx, hvpz0, hvpz1, by simp [hA]⟩
                      rw [hokT, he0, he1]
                      simpa [RoSymDen, RoOutVal, hA] using hdv
                    | some p2b =>
                      rw [hp2] at hchk hSpz2
                      cases p2b with
                      | false =>
                        obtain ⟨hA, c2, hc2, hvpz2⟩ := hSpz2
                        simp only [hA, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk; subst hchk
                        obtain ⟨hokT, he0, he1, he2⟩ :=
                          hNilOk ⟨cu, c0, c1, hcu, hc0, hc1, hvpx, hvpz0, hvpz1, fun _ => ⟨c2, hc2, hvpz2⟩⟩
                        rw [hokT, he0, he1, he2 hA]; exact hdv
                      | true =>
                        obtain ⟨hA, c2, vz2, vr2, hc2, hvpz2, _, _⟩ := hSpz2
                        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                        obtain ⟨_, rfl⟩ := hchk
                        have hokF := hFail false
                          (Or.inr (Or.inr (Or.inl ⟨hA, cu, c0, c1, c2, hcu, hc0, hc1, hc2, hvpx, hvpz0, hvpz1, vz2, vr2, hvpz2⟩))) rfl
                        rw [hokF]; exact hOutFalse hdv
          | true =>
            obtain ⟨cu, vl, vt, hcu, hvpx, _, _⟩ := hSpx
            cases hp0 : st.pz0 with
            | none => simp [hp0] at hchk
            | some p0b =>
              rw [hp0] at hchk hSpz0
              cases p0b with
              | false =>
                obtain ⟨c0, hc0, hvpz0⟩ := hSpz0
                simp only [beq_iff_eq] at hchk; subst hchk
                have hokF := hFail false
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨cu, c0, hcu, hc0, ⟨vl, vt, hvpx⟩, hvpz0⟩)))) rfl
                rw [hokF]; exact hOutFalse hdv
              | true =>
                obtain ⟨c0, vz0, vr0, hc0, hvpz0, _, _⟩ := hSpz0
                cases hp1 : st.pz1 with
                | none => simp [hp1] at hchk
                | some p1b =>
                  rw [hp1] at hchk hSpz1
                  cases p1b with
                  | false =>
                    obtain ⟨c1, hc1, hvpz1⟩ := hSpz1
                    simp only [beq_iff_eq] at hchk; subst hchk
                    have hokF := hFail false
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cu, c0, c1, hcu, hc0, hc1, ⟨vl, vt, hvpx⟩, ⟨vz0, vr0, hvpz0⟩, hvpz1⟩))))) rfl
                    rw [hokF]; exact hOutFalse hdv
                  | true =>
                    obtain ⟨c1, vz1, vr1, hc1, hvpz1, _, _⟩ := hSpz1
                    have hStepCase : (if (if arity3 = true then st.pz2 == some true else true) = false then false
                        else match st.ws with
                          | some false => sv == .recResWsNil
                          | some true =>
                            match st.recOk with
                            | some false => sv == .outConst false || sv == .recRes
                            | some true => sv == .outStep
                            | none => false
                          | none => false) = true →
                        RoOutVal K arity3 ctx.ok ctx.e0 ctx.e1 ctx.e2 v := by
                      intro hsc
                      cases hguard : (if arity3 = true then st.pz2 == some true else true)
                      · rw [hguard] at hsc; simp at hsc
                      · rw [hguard] at hsc; simp only [Bool.true_eq_false, ↓reduceIte] at hsc
                        cases hws : st.ws with
                        | none => simp [hws] at hsc
                        | some wsb =>
                          rw [hws] at hsc
                          cases wsb with
                          | false =>
                            simp only [beq_iff_eq] at hsc; subst hsc
                            exact hdv
                          | true =>
                            cases hro : st.recOk with
                            | none => simp [hro] at hsc
                            | some rob =>
                              rw [hro] at hsc hSrec
                              cases rob with
                              | false =>
                                obtain ⟨re0, re1, re2, rv, hrv, houtR⟩ := hSrec
                                have hokF := hRecFalse re0 re1 re2 rv hrv
                                rcases (Bool.or_eq_true _ _).mp hsc with h1 | h2
                                · have : sv = .outConst false := beq_iff_eq.mp h1; subst this
                                  rw [hokF]; exact hOutFalse hdv
                                · have : sv = .recRes := beq_iff_eq.mp h2; subst this
                                  obtain ⟨ok', re0', re1', re2', hrv', houtR'⟩ := hdv
                                  rw [hrv] at hrv'; simp only [Option.some.injEq, Prod.mk.injEq] at hrv'
                                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrv'
                                  rw [hokF]; exact hOutFalse houtR'
                              | true =>
                                obtain ⟨re0, re1, re2, rv, hrv, _⟩ := hSrec
                                simp only [beq_iff_eq] at hsc; subst hsc
                                obtain ⟨cB, b0, b1, b2, b3, b4, b5, b6, b7, cEw, w0, w1, w2,
                                  ok', re0', re1', re2', rv', cE0, a00, a01, a02, cE1, a10, a11, a12,
                                  hl, hw, hrv', hz0, hz1, houtS⟩ := hdv
                                rw [hrv] at hrv'; simp only [Option.some.injEq, Prod.mk.injEq] at hrv'
                                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrv'
                                obtain ⟨hokT, he0, he1, he2⟩ :=
                                  hRecTrue cB b0 b1 b2 b3 b4 b5 b6 b7 cEw w0 w1 w2 re0 re1 re2 rv
                                    cE0 a00 a01 a02 cE1 a10 a11 a12 hl hw hrv hz0 hz1
                                by_cases hA : arity3 = true
                                · simp only [hA, ↓reduceIte] at houtS
                                  obtain ⟨cE2, a20, a21, a22, hz2, houtS3⟩ := houtS
                                  simp only [RoOutVal, hA, ↓reduceIte, hokT, he0, he1, he2 cE2 a20 a21 a22 hA hz2]
                                  exact houtS3
                                · have hAf : arity3 = false := Bool.eq_false_iff.mpr hA
                                  simp only [hAf, Bool.false_eq_true, ↓reduceIte] at houtS
                                  simp only [RoOutVal, hAf, Bool.false_eq_true, ↓reduceIte, hokT, he0, he1]
                                  exact houtS
                    cases hp2 : st.pz2 with
                    | none =>
                      rw [hp2] at hchk; exact hStepCase (by simpa [hp2] using hchk)
                    | some p2b =>
                      cases p2b with
                      | false =>
                        rw [hp2] at hchk hSpz2
                        obtain ⟨hA, c2, hc2, hvpz2⟩ := hSpz2
                        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                        obtain ⟨_, rfl⟩ := hchk
                        have hokF := hFail false
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, cu, c0, c1, c2, hcu, hc0, hc1, hc2, ⟨vl, vt, hvpx⟩, ⟨vz0, vr0, hvpz0⟩, ⟨vz1, vr1, hvpz1⟩, hvpz2⟩))))) rfl
                        rw [hokF]; exact hOutFalse hdv
                      | true =>
                        rw [hp2] at hchk; exact hStepCase (by simpa [hp2] using hchk)
    | .bind _ (.prim _ _) _ => unfold checkRoCode at hchk; cases hchk
    | .trap => unfold checkRoCode at hchk; cases hchk

/-- Well-formedness of a `Fir.Val` representing an `ExtGlList`. -/
inductive IsExtList (kENil kECons kExt : CtorKey) : Val → Prop where
  | nil {c : CtorInfo} : c.key = kENil → IsExtList kENil kECons kExt (.ctor c [])
  | cons {c cE : CtorInfo} {a0 a1 a2 : Nat} {t : Val} :
      c.key = kECons → cE.key = kExt → IsExtList kENil kECons kExt t →
      IsExtList kENil kECons kExt
        (.ctor c [.ctor cE [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)], t])

private def valSize : Val → Nat
  | .lit _ => 1
  | .erased => 1
  | .ctor _ fs => 1 + valListSize fs
where
  valListSize : List Val → Nat
    | [] => 0
    | v :: vs => valSize v + valListSize vs

theorem ExtListLayout.isExtList_of_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dList ciNil ciCons idxNil idxCons : Nat} {kNil kCons : CtorKey}
    {dExt idxExt : Nat} {kExt : CtorKey}
    (L : ExtListLayout P cert plan dList ciNil ciCons idxNil idxCons kNil kCons dExt idxExt kExt)
    {h : Heap GLF} {v : Val} {w : V}
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data dList)) v w) :
    IsExtList kNil kCons kExt v := by
  suffices ∀ n (v : Val) (w : V), valSize v ≤ n →
      BTVR P cert plan (bigFast P cert) h (.base (.data dList)) v w →
      IsExtList kNil kCons kExt v from this (valSize v) v w (Nat.le_refl _) hr
  intro n
  induction n with
  | zero =>
    intro v _ hsz
    cases v <;> simp [valSize] at hsz
  | succ n ih =>
    intro v w hsz hr'
    cases L.btvr_inv hr' with
    | nil _ c hk hv _ _ =>
      subst hv
      exact .nil hk
    | cons _ c cE a0 a1 a2 _ _ _ vT wT hk hkE hv _ _ _ _ _ hTail =>
      subst hv
      have hlt : valSize vT ≤ n := by
        simp only [valSize, valSize.valListSize] at hsz
        omega
      exact .cons hk hkE (ih vT wT hlt hTail)

private theorem RoFold2Trace.wsNil_irrel {kUNil kUCons kByte kENil kECons kExt : CtorKey}
    {vpx vpz0 vpz1 : Val} {cw cw' : CtorInfo} {steps : Nat} {res : Bool × ExtVal × ExtVal}
    (hcw' : cw'.key = kENil)
    (htr : RoFold2Trace kUNil kUCons kByte kENil kECons kExt vpx vpz0 vpz1 (.ctor cw []) steps res) :
    RoFold2Trace kUNil kUCons kByte kENil kECons kExt vpx vpz0 vpz1 (.ctor cw' []) steps res := by
  generalize hvw : Val.ctor cw [] = vw at htr
  induction htr generalizing cw cw' with
  | nilOk hcu hc0 hc1 => exact .nilOk hcu hc0 hc1
  | nilFail0 hcu hc0 => exact .nilFail0 hcu hc0
  | nilFail1 hcu hc0 hc1 => exact .nilFail1 hcu hc0 hc1
  | consFail0 hcu hc0 => exact .consFail0 hcu hc0
  | consFail1 hcu hc0 hc1 => exact .consFail1 hcu hc0 hc1
  | consWsNil hcu hc0 hc1 _ _ ih =>
    cases hvw
    exact .consWsNil hcu hc0 hc1 hcw' (ih hcw' rfl)
  | consWsCons => cases hvw

private theorem RoFold3Trace.wsNil_irrel {kUNil kUCons kByte kENil kECons kExt : CtorKey}
    {vpx vpz0 vpz1 vpz2 : Val} {cw cw' : CtorInfo} {steps : Nat}
    {res : Bool × ExtVal × ExtVal × ExtVal}
    (hcw' : cw'.key = kENil)
    (htr : RoFold3Trace kUNil kUCons kByte kENil kECons kExt
      vpx vpz0 vpz1 vpz2 (.ctor cw []) steps res) :
    RoFold3Trace kUNil kUCons kByte kENil kECons kExt
      vpx vpz0 vpz1 vpz2 (.ctor cw' []) steps res := by
  generalize hvw : Val.ctor cw [] = vw at htr
  induction htr generalizing cw cw' with
  | nilOk hcu hc0 hc1 hc2 => exact .nilOk hcu hc0 hc1 hc2
  | nilFail0 hcu hc0 => exact .nilFail0 hcu hc0
  | nilFail1 hcu hc0 hc1 => exact .nilFail1 hcu hc0 hc1
  | nilFail2 hcu hc0 hc1 hc2 => exact .nilFail2 hcu hc0 hc1 hc2
  | consFail0 hcu hc0 => exact .consFail0 hcu hc0
  | consFail1 hcu hc0 hc1 => exact .consFail1 hcu hc0 hc1
  | consFail2 hcu hc0 hc1 hc2 => exact .consFail2 hcu hc0 hc1 hc2
  | consWsNil hcu hc0 hc1 hc2 _ _ ih =>
    cases hvw
    exact .consWsNil hcu hc0 hc1 hc2 hcw' (ih hcw' rfl)
  | consWsCons => cases hvw

/-- Soundness of `matchesRoFold2` for any lockstep `RoFold2Trace`. -/
theorem matchesRoFold2_sound {P : Program} {K : RoKeys} {C : RoCallees} {g : FunId} {fd : Fun}
    (hfun : P.fun? g = some fd)
    (hC : RoCalleesSound P K C)
    (hmatch : matchesRoFold2 P K C g fd = true) :
    ∀ {steps : Nat} {vpx vpz0 vpz1 vws : Val} {ok : Bool} {e0 e1 : ExtVal},
      RoFold2Trace K.kUNil K.kUCons K.kByte K.kENil K.kECons K.kExt
        vpx vpz0 vpz1 vws steps (ok, e0, e1) →
      IsExtList K.kENil K.kECons K.kExt vpz1 →
      IsExtList K.kENil K.kECons K.kExt vws →
      ∃ outVal, Fir.run P (steps + 3) g [vpx, vpz0, vpz1, vws] = .ok outVal ∧
        RoFold2FirOut K ok e0 e1 outVal := by
  unfold matchesRoFold2 at hmatch
  cases hp : fd.params with
  | nil => simp [hp] at hmatch
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [hp] at hmatch
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [hp] at hmatch
      | cons p2 r2 =>
        cases r2 with
        | nil => simp [hp] at hmatch
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => simp [hp] at hmatch
          | nil =>
            rcases p0 with ⟨px, _⟩; rcases p1 with ⟨pz0, _⟩
            rcases p2 with ⟨pz1, _⟩; rcases p3 with ⟨ws, _⟩
            simp only [hp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmatch
            obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hchk⟩ := hmatch
            have hEnvInit : ∀ (ctx : RoStepCtx K false),
                RoEnvOk ctx
                  (Fir.bindAll .leaf [px, pz0, pz1, ws] [ctx.vpx, ctx.vpz0, ctx.vpz1, ctx.vws])
                  [(ws, .ws), (pz1, .pz ⟨1, by decide⟩), (pz0, .pz ⟨0, by decide⟩), (px, .px)] := by
              intro ctx
              have h0 : RoEnvOk ctx .leaf [] := fun _ _ h => by cases h
              have h1 := h0.extend px (sv := .px) (v := ctx.vpx) rfl
              have h2 := h1.extend pz0 (sv := .pz ⟨0, by decide⟩) (v := ctx.vpz0) rfl
              have h3 := h2.extend pz1 (sv := .pz ⟨1, by decide⟩) (v := ctx.vpz1) rfl
              have h4 := h3.extend ws (sv := .ws) (v := ctx.vws) rfl
              simpa [Fir.bindAll] using h4
            intro steps
            induction steps with
            | zero =>
              intro vpx vpz0 vpz1 vws ok e0 e1 htr hz1L hwsL
              cases htr with
              | @nilOk cu c0 c1 _ hcu hc0 hc1 =>
                cases hwsL with
                | @nil cw hcw =>
                  let ctx : RoStepCtx K false :=
                    { vpx := .ctor cu [], vpz0 := .ctor c0 [], vpz1 := .ctor c1 [], vpz2 := .erased, vws := .ctor cw [],
                      ok := true, e0 := extValZero, e1 := extValZero, e2 := extValZero }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                    (fun _ => ⟨rfl, rfl, rfl, by simp⟩)
                    (by intro _ hor _; rcases hor with ⟨_,_,_,_,_,h0,t0,heq⟩ | ⟨_,_,_,_,_,_,_,_,h1,t1,heq⟩ | ⟨hF,_⟩ | ⟨_,_,_,_,⟨_,_,heq⟩,_⟩ | ⟨_,_,_,_,_,_,⟨_,_,heq⟩,_,_⟩ | ⟨hF,_⟩ <;> first | cases heq | cases hF)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inl ⟨_, hcu, rfl⟩) (Or.inl ⟨_, hc0, rfl⟩) (Or.inl ⟨_, hc1, rfl⟩) (by simp)
                    (Or.inl ⟨_, hcw, rfl⟩) (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @cons cw cEw w0 w1 w2 tw hcw hcEw _ =>
                  let ctx : RoStepCtx K false :=
                    { vpx := .ctor cu [], vpz0 := .ctor c0 [], vpz1 := .ctor c1 [], vpz2 := .erased,
                      vws := .ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], tw],
                      ok := true, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      wV := some (cEw, w0, w1, w2), wrV := some tw }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                    (fun _ => ⟨rfl, rfl, rfl, by simp⟩)
                    (by intro _ hor _; rcases hor with ⟨_,_,_,_,_,h0,t0,heq⟩ | ⟨_,_,_,_,_,_,_,_,h1,t1,heq⟩ | ⟨hF,_⟩ | ⟨_,_,_,_,⟨_,_,heq⟩,_⟩ | ⟨_,_,_,_,_,_,⟨_,_,heq⟩,_,_⟩ | ⟨hF,_⟩ <;> first | cases heq | cases hF)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inl ⟨_, hcu, rfl⟩) (Or.inl ⟨_, hc0, rfl⟩) (Or.inl ⟨_, hc1, rfl⟩) (by simp)
                    (Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
              | @nilFail0 cu c0 _ _ h0 t0 hcu hc0 =>
                let ctx : RoStepCtx K false :=
                  { vpx := .ctor cu [], vpz0 := .ctor c0 [h0, t0], vpz1 := vpz1, vpz2 := .erased, vws := vws,
                    ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                    rV := fun m => match m.val with
                      | 0 => some t0
                      | 1 => match vpz1 with | .ctor _ [_, t] => some t | _ => none
                      | _ => none,
                    wV := match vws with
                      | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                        some (cEw, w0, w1, w2)
                      | _ => none,
                    wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                  (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                  (fun ⟨_,_,_,_,_,_,_,heq,_⟩ => by cases heq)
                  (fun _ _ _ => rfl)
                  (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                  (Or.inl ⟨_, hcu, rfl⟩) (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                  (by cases hz1L with
                      | nil hc1 => exact Or.inl ⟨_, hc1, rfl⟩
                      | cons hc1 _ _ => exact Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                  (by simp)
                  (by cases hwsL with
                      | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩
                      | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                  (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                  4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                  (hEnvInit ctx) trivial hchk
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                  List.map_cons, List.map_nil, Sem.later]; exact hev
              | @nilFail1 cu c0 c1 _ h1 t1 hcu hc0 hc1 =>
                let ctx : RoStepCtx K false :=
                  { vpx := .ctor cu [], vpz0 := .ctor c0 [], vpz1 := .ctor c1 [h1, t1], vpz2 := .erased, vws := vws,
                    ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                    rV := fun m => if m.val == 1 then some t1 else none,
                    wV := match vws with
                      | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                        some (cEw, w0, w1, w2)
                      | _ => none,
                    wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                  (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                  (fun ⟨_,_,_,_,_,_,_,_,heq,_⟩ => by cases heq)
                  (fun _ _ _ => rfl)
                  (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                  (Or.inl ⟨_, hcu, rfl⟩) (Or.inl ⟨_, hc0, rfl⟩)
                  (Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩) (by simp)
                  (by cases hwsL with
                      | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩
                      | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                  (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                  4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                  (hEnvInit ctx) trivial hchk
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                  List.map_cons, List.map_nil, Sem.later]; exact hev
              | @consFail0 cu c0 vl vt _ _ hcu hc0 =>
                let ctx : RoStepCtx K false :=
                  { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [], vpz1 := vpz1, vpz2 := .erased, vws := vws,
                    ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                    pxrV := some vt,
                    rV := fun m => match m.val with
                      | 1 => match vpz1 with | .ctor _ [_, t] => some t | _ => none
                      | _ => none,
                    wV := match vws with
                      | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                        some (cEw, w0, w1, w2)
                      | _ => none,
                    wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                  (fun _ _ _ _ _ _ hr0 => by cases hr0) (fun _ _ _ _ _ _ _ _ hr0 => by cases hr0)
                  (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq)
                  (fun _ _ _ => rfl)
                  (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                  (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩) (Or.inl ⟨_, hc0, rfl⟩)
                  (by cases hz1L with
                      | nil hc1 => exact Or.inl ⟨_, hc1, rfl⟩
                      | cons hc1 _ _ => exact Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                  (by simp)
                  (by cases hwsL with
                      | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩
                      | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                  (fun _ ⟨_,_,_,_,heq⟩ => by cases heq)
                  4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                  (hEnvInit ctx) trivial hchk
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                  List.map_cons, List.map_nil, Sem.later]; exact hev
              | @consFail1 cu c0 c1 vl vt z0 tr0 _ hcu hc0 hc1 =>
                let ctx : RoStepCtx K false :=
                  { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [z0, tr0], vpz1 := .ctor c1 [], vpz2 := .erased, vws := vws,
                    ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                    pxrV := some vt,
                    rV := fun m => if m.val == 0 then some tr0 else none,
                    wV := match vws with
                      | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                        some (cEw, w0, w1, w2)
                      | _ => none,
                    wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                  (fun _ _ _ _ _ _ _ hr1 => by cases hr1) (fun _ _ _ _ _ _ _ _ _ hr1 => by cases hr1)
                  (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq)
                  (fun _ _ _ => rfl)
                  (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                  (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩)
                  (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                  (Or.inl ⟨_, hc1, rfl⟩) (by simp)
                  (by cases hwsL with
                      | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩
                      | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                  (fun _ _ ⟨_,_,_,_,heq⟩ => by cases heq)
                  4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                  (hEnvInit ctx) trivial hchk
                refine ⟨outVal, ?_, hout⟩
                rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                  List.map_cons, List.map_nil, Sem.later]; exact hev
            | succ steps' ih =>
              intro vpx vpz0 vpz1 vws ok e0 e1 htr hz1L hwsL
              generalize hres : (ok, e0, e1) = res at htr
              cases htr with
              | @consWsNil cu c0 c1 cw vl vt z0 tr0 z1 tr1 _ ok0 e00 e10 hcu hc0 hc1 hcw hsub =>
                simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl, rfl⟩ := hres
                cases hz1L with
                | @cons _ cE1 b10 b11 b12 _ _ _ htr1L =>
                  let ctx : RoStepCtx K false :=
                    { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [z0, tr0],
                      vpz1 := .ctor c1 [.ctor cE1 [.lit (.nat b10), .lit (.nat b11), .lit (.nat b12)], tr1],
                      vpz2 := .erased, vws := .ctor cw [],
                      ok := ok, e0 := e0, e1 := e1, e2 := extValZero,
                      pxrV := some vt,
                      rV := fun m => match m.val with | 0 => some tr0 | 1 => some tr1 | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := steps' + 3) (by omega)
                    (fun _ _ _ _ _ _ _ _ _ hwr => by cases hwr)
                    (by
                      intro vpxr vr0 vr1 _ vwn _ cw' hpxr hr0 hr1 _ _ _ hcw' hvwn
                      simp only [ctx, Option.some.injEq] at hpxr hr0 hr1
                      subst hpxr; subst hr0; subst hr1; subst hvwn
                      obtain ⟨rv, hrunSub, houtSub⟩ := ih (hsub.wsNil_irrel hcw') htr1L (.nil hcw')
                      exact ⟨rv, houtSub, hrunSub⟩)
                    (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq)
                    (by intro _ hor _; rcases hor with ⟨_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,_,heq,_⟩ | ⟨hF,_⟩ | ⟨_,_,_,_,_,heq⟩ | ⟨_,_,_,_,_,_,_,_,heq⟩ | ⟨hF,_⟩ <;> first | cases heq | cases hF)
                    (fun _ _ _ _ h => by cases h)
                    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩)
                    (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                    (Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                    (by simp)
                    (Or.inl ⟨_, hcw, rfl⟩)
                    (fun _ _ _ _ ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]
                  exact hev
              | @consWsCons cu cB c0 cE0 c1 cE1 cw cEw b0 b1 b2 b3 b4 b5 b6 b7
                  a00 a01 a02 a10 a11 a12 w0 w1 w2 vt tr0 tr1 wr _ ok' e0' e1'
                  hcu hcB hc0 hcE0 hc1 hcE1 hcw hcEw hsub =>
                cases hz1L with
                | cons _ _ htr1L =>
                  cases hwsL with
                  | cons _ _ hwrL =>
                    obtain ⟨rv, hrunSub, houtSub⟩ := ih hsub htr1L hwrL
                    let vF : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
                    let wF : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
                    let res0 := if ok' then extValAdd (extValStep wF ((a00 : GLF), (a01 : GLF), (a02 : GLF)) vF) e0' else extValZero
                    let res1 := if ok' then extValAdd (extValStep wF ((a10 : GLF), (a11 : GLF), (a12 : GLF)) vF) e1' else extValZero
                    have hresEq : ok = ok' ∧ e0 = res0 ∧ e1 = res1 := by
                      cases ok' <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, res0, res1, vF, wF] at hres ⊢ <;> exact hres
                    obtain ⟨rfl, rfl, rfl⟩ := hresEq
                    let ctx : RoStepCtx K false :=
                      { vpx := .ctor cu [.ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                                                   .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)], vt],
                        vpz0 := .ctor c0 [.ctor cE0 [.lit (.nat a00), .lit (.nat a01), .lit (.nat a02)], tr0],
                        vpz1 := .ctor c1 [.ctor cE1 [.lit (.nat a10), .lit (.nat a11), .lit (.nat a12)], tr1],
                        vpz2 := .erased,
                        vws := .ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], wr],
                        ok := ok, e0 := res0, e1 := res1, e2 := extValZero,
                        laneV := some (cB, b0, b1, b2, b3, b4, b5, b6, b7),
                        pxrV := some vt,
                        zV := fun m => match m.val with
                          | 0 => some (cE0, a00, a01, a02)
                          | 1 => some (cE1, a10, a11, a12)
                          | _ => none,
                        rV := fun m => match m.val with | 0 => some tr0 | 1 => some tr1 | _ => none,
                        wV := some (cEw, w0, w1, w2), wrV := some wr,
                        recV := some (ok, e0', e1', extValZero, rv) }
                    obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := steps' + 3) (by omega)
                      (by
                        intro vpxr vr0 vr1 _ vwr hpxr hr0 hr1 _ hwr
                        simp only [ctx, Option.some.injEq] at hpxr hr0 hr1 hwr
                        subst hpxr; subst hr0; subst hr1; subst hwr
                        exact ⟨ok, e0', e1', extValZero, rv, rfl, houtSub, hrunSub⟩)
                      (fun _ _ _ _ _ _ _ _ _ _ _ _ hvws0 _ _ => by cases hvws0)
                      (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq)
                      (by intro _ hor _; rcases hor with ⟨_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,_,heq,_⟩ | ⟨hF,_⟩ | ⟨_,_,_,_,_,heq⟩ | ⟨_,_,_,_,_,_,_,_,heq⟩ | ⟨hF,_⟩ <;> first | cases heq | cases hF)
                      (by intro _ _ _ _ h; simp only [ctx, Option.some.injEq, Prod.mk.injEq] at h; exact h.1)
                      (by
                        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hw hr hz0 hz1
                        simp only [ctx, Option.some.injEq, Prod.mk.injEq] at hl hw hr hz0 hz1
                        obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
                        obtain ⟨_, rfl, rfl, rfl⟩ := hw
                        obtain ⟨rfl, rfl, rfl, _, _⟩ := hr
                        obtain ⟨_, rfl, rfl, rfl⟩ := hz0
                        obtain ⟨_, rfl, rfl, rfl⟩ := hz1
                        exact ⟨rfl, rfl, rfl, by simp⟩)
                      (Or.inr ⟨_, _, _, hcu, rfl, rfl, ⟨hcB, rfl⟩⟩)
                      (Or.inr ⟨_, _, _, hc0, rfl, rfl, ⟨hcE0, rfl⟩⟩)
                      (Or.inr ⟨_, _, _, hc1, rfl, rfl, ⟨hcE1, rfl⟩⟩)
                      (by simp)
                      (Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                      (by
                        intro _ _ _ _ _
                        refine ⟨rfl, ?_⟩
                        intro m hm
                        rcases hm with hF | hlt
                        · cases hF
                        · match m, hlt with
                          | ⟨0, _⟩, _ => rfl
                          | ⟨1, _⟩, _ => rfl)
                      4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                      (hEnvInit ctx) trivial hchk
                    refine ⟨outVal, ?_, ?_⟩
                    · rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                      simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                        List.map_cons, List.map_nil, Sem.later]
                      exact hev
                    · cases ok <;> simpa [ctx, res0, res1, RoOutVal] using hout

/-- Soundness of `matchesRoFold3` for any lockstep `RoFold3Trace`. -/
theorem matchesRoFold3_sound {P : Program} {K : RoKeys} {C : RoCallees} {g : FunId} {fd : Fun}
    (hfun : P.fun? g = some fd)
    (hC : RoCalleesSound P K C)
    (hmatch : matchesRoFold3 P K C g fd = true) :
    ∀ {steps : Nat} {vpx vpz0 vpz1 vpz2 vws : Val} {ok : Bool} {e0 e1 e2 : ExtVal},
      RoFold3Trace K.kUNil K.kUCons K.kByte K.kENil K.kECons K.kExt
        vpx vpz0 vpz1 vpz2 vws steps (ok, e0, e1, e2) →
      IsExtList K.kENil K.kECons K.kExt vpz1 →
      IsExtList K.kENil K.kECons K.kExt vpz2 →
      IsExtList K.kENil K.kECons K.kExt vws →
      ∃ outVal, Fir.run P (steps + 3) g [vpx, vpz0, vpz1, vpz2, vws] = .ok outVal ∧
        RoFold3FirOut K ok e0 e1 e2 outVal := by
  unfold matchesRoFold3 at hmatch
  cases hp : fd.params with
  | nil => simp [hp] at hmatch
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [hp] at hmatch
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [hp] at hmatch
      | cons p2 r2 =>
        cases r2 with
        | nil => simp [hp] at hmatch
        | cons p3 r3 =>
          cases r3 with
          | nil => simp [hp] at hmatch
          | cons p4 r4 =>
            cases r4 with
            | cons _ _ => simp [hp] at hmatch
            | nil =>
              rcases p0 with ⟨px, _⟩; rcases p1 with ⟨pz0, _⟩
              rcases p2 with ⟨pz1, _⟩; rcases p3 with ⟨pz2, _⟩; rcases p4 with ⟨ws, _⟩
              simp only [hp, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmatch
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hchk⟩ := hmatch
              have hEnvInit : ∀ (ctx : RoStepCtx K true),
                  RoEnvOk ctx
                    (Fir.bindAll .leaf [px, pz0, pz1, pz2, ws]
                      [ctx.vpx, ctx.vpz0, ctx.vpz1, ctx.vpz2, ctx.vws])
                    [(ws, .ws), (pz2, .pz ⟨2, by decide⟩), (pz1, .pz ⟨1, by decide⟩),
                     (pz0, .pz ⟨0, by decide⟩), (px, .px)] := by
                intro ctx
                have h0 : RoEnvOk ctx .leaf [] := fun _ _ h => by cases h
                have h1 := h0.extend px (sv := .px) (v := ctx.vpx) rfl
                have h2 := h1.extend pz0 (sv := .pz ⟨0, by decide⟩) (v := ctx.vpz0) rfl
                have h3 := h2.extend pz1 (sv := .pz ⟨1, by decide⟩) (v := ctx.vpz1) rfl
                have h4 := h3.extend pz2 (sv := .pz ⟨2, by decide⟩) (v := ctx.vpz2) rfl
                have h5 := h4.extend ws (sv := .ws) (v := ctx.vws) rfl
                simpa [Fir.bindAll] using h5
              intro steps
              induction steps with
              | zero =>
                intro vpx vpz0 vpz1 vpz2 vws ok e0 e1 e2 htr hz1L hz2L hwsL
                cases htr with
                | @nilOk cu c0 c1 c2 _ hcu hc0 hc1 hc2 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [], vpz0 := .ctor c0 [], vpz1 := .ctor c1 [], vpz2 := .ctor c2 [], vws := vws,
                      ok := true, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                    (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩)
                    (by intro _ hor _; rcases hor with ⟨_,_,_,_,_,h0,t0,heq⟩ | ⟨_,_,_,_,_,_,_,_,h1,t1,heq⟩ | ⟨_,cu',c0',c1',c2',_,_,_,_,_,_,_,h2,t2,heq⟩ | ⟨_,_,_,_,⟨_,_,heq⟩,_⟩ | ⟨_,_,_,_,_,_,⟨_,_,heq⟩,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,⟨_,_,heq⟩,_,_,_⟩ <;> cases heq)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inl ⟨_, hcu, rfl⟩) (Or.inl ⟨_, hc0, rfl⟩) (Or.inl ⟨_, hc1, rfl⟩)
                    (fun _ => Or.inl ⟨_, hc2, rfl⟩)
                    (by cases hwsL with
                        | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩
                        | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @nilFail0 cu c0 _ _ _ h0 t0 hcu hc0 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [], vpz0 := .ctor c0 [h0, t0], vpz1 := vpz1, vpz2 := vpz2, vws := vws,
                      ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      rV := fun m => match m.val with
                        | 0 => some t0
                        | 1 => match vpz1 with | .ctor _ [_, t] => some t | _ => none
                        | _ => match vpz2 with | .ctor _ [_, t] => some t | _ => none,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                    (fun ⟨_,_,_,_,_,_,_,heq,_⟩ => by cases heq) (fun _ _ _ => rfl)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inl ⟨_, hcu, rfl⟩) (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                    (by cases hz1L with | nil hc1 => exact Or.inl ⟨_, hc1, rfl⟩ | cons hc1 _ _ => exact Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                    (fun _ => by cases hz2L with | nil hc2 => exact Or.inl ⟨_, hc2, rfl⟩ | cons hc2 _ _ => exact Or.inr ⟨_, _, _, hc2, rfl, rfl, trivial⟩)
                    (by cases hwsL with | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩ | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @nilFail1 cu c0 c1 _ _ h1 t1 hcu hc0 hc1 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [], vpz0 := .ctor c0 [], vpz1 := .ctor c1 [h1, t1], vpz2 := vpz2, vws := vws,
                      ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      rV := fun m => match m.val with
                        | 1 => some t1
                        | 2 => match vpz2 with | .ctor _ [_, t] => some t | _ => none
                        | _ => none,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                    (fun ⟨_,_,_,_,_,_,_,_,heq,_⟩ => by cases heq) (fun _ _ _ => rfl)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inl ⟨_, hcu, rfl⟩) (Or.inl ⟨_, hc0, rfl⟩) (Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                    (fun _ => by cases hz2L with | nil hc2 => exact Or.inl ⟨_, hc2, rfl⟩ | cons hc2 _ _ => exact Or.inr ⟨_, _, _, hc2, rfl, rfl, trivial⟩)
                    (by cases hwsL with | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩ | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @nilFail2 cu c0 c1 c2 _ h2 t2 hcu hc0 hc1 hc2 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [], vpz0 := .ctor c0 [], vpz1 := .ctor c1 [], vpz2 := .ctor c2 [h2, t2], vws := vws,
                      ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      rV := fun m => if m.val == 2 then some t2 else none,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
                    (fun ⟨_,_,_,_,_,_,_,_,_,h2⟩ => by obtain ⟨_,_,heq⟩ := h2 rfl; cases heq)
                    (fun _ _ _ => rfl)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inl ⟨_, hcu, rfl⟩) (Or.inl ⟨_, hc0, rfl⟩) (Or.inl ⟨_, hc1, rfl⟩)
                    (fun _ => Or.inr ⟨_, _, _, hc2, rfl, rfl, trivial⟩)
                    (by cases hwsL with | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩ | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @consFail0 cu c0 vl vt _ _ _ hcu hc0 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [], vpz1 := vpz1, vpz2 := vpz2, vws := vws,
                      ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      pxrV := some vt,
                      rV := fun m => match m.val with
                        | 1 => match vpz1 with | .ctor _ [_, t] => some t | _ => none
                        | 2 => match vpz2 with | .ctor _ [_, t] => some t | _ => none
                        | _ => none,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ _ hr0 => by cases hr0) (fun _ _ _ _ _ _ _ _ hr0 => by cases hr0)
                    (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq) (fun _ _ _ => rfl)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩) (Or.inl ⟨_, hc0, rfl⟩)
                    (by cases hz1L with | nil hc1 => exact Or.inl ⟨_, hc1, rfl⟩ | cons hc1 _ _ => exact Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                    (fun _ => by cases hz2L with | nil hc2 => exact Or.inl ⟨_, hc2, rfl⟩ | cons hc2 _ _ => exact Or.inr ⟨_, _, _, hc2, rfl, rfl, trivial⟩)
                    (by cases hwsL with | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩ | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun _ ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @consFail1 cu c0 c1 vl vt z0 tr0 _ _ hcu hc0 hc1 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [z0, tr0], vpz1 := .ctor c1 [], vpz2 := vpz2, vws := vws,
                      ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      pxrV := some vt,
                      rV := fun m => match m.val with
                        | 0 => some tr0
                        | 2 => match vpz2 with | .ctor _ [_, t] => some t | _ => none
                        | _ => none,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ _ _ hr1 => by cases hr1) (fun _ _ _ _ _ _ _ _ _ hr1 => by cases hr1)
                    (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq) (fun _ _ _ => rfl)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩) (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                    (Or.inl ⟨_, hc1, rfl⟩)
                    (fun _ => by cases hz2L with | nil hc2 => exact Or.inl ⟨_, hc2, rfl⟩ | cons hc2 _ _ => exact Or.inr ⟨_, _, _, hc2, rfl, rfl, trivial⟩)
                    (by cases hwsL with | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩ | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun _ _ ⟨_,_,_,_,heq⟩ => by cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
                | @consFail2 cu c0 c1 c2 vl vt z0 tr0 z1 tr1 _ hcu hc0 hc1 hc2 =>
                  let ctx : RoStepCtx K true :=
                    { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [z0, tr0], vpz1 := .ctor c1 [z1, tr1], vpz2 := .ctor c2 [], vws := vws,
                      ok := false, e0 := extValZero, e1 := extValZero, e2 := extValZero,
                      pxrV := some vt,
                      rV := fun m => match m.val with | 0 => some tr0 | 1 => some tr1 | _ => none,
                      wV := match vws with
                        | .ctor _ [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], _] =>
                          some (cEw, w0, w1, w2)
                        | _ => none,
                      wrV := match vws with | .ctor _ [_, t] => some t | _ => none }
                  obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := 2) (Nat.le_refl 2)
                    (fun _ _ _ _ _ _ _ _ hr2 => by have := hr2 rfl; cases this)
                    (fun _ _ _ _ _ _ _ _ _ _ hr2 => by have := hr2 rfl; cases this)
                    (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq) (fun _ _ _ => rfl)
                    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                    (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩) (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                    (Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩) (fun _ => Or.inl ⟨_, hc2, rfl⟩)
                    (by cases hwsL with | nil hcw => exact Or.inl ⟨_, hcw, rfl⟩ | cons hcw hcEw _ => exact Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                    (fun _ _ _ h2 => by obtain ⟨_,_,_,_,heq⟩ := h2 rfl; cases heq)
                    4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                    (hEnvInit ctx) trivial hchk
                  refine ⟨outVal, ?_, hout⟩
                  rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                  simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                    List.map_cons, List.map_nil, Sem.later]; exact hev
              | succ steps' ih =>
                intro vpx vpz0 vpz1 vpz2 vws ok e0 e1 e2 htr hz1L hz2L hwsL
                generalize hres : (ok, e0, e1, e2) = res at htr
                cases htr with
                | @consWsNil cu c0 c1 c2 cw vl vt z0 tr0 z1 tr1 z2 tr2 _ ok0 e00 e10 e20 hcu hc0 hc1 hc2 hcw hsub =>
                  simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
                  cases hz1L with
                  | @cons _ cE1 b10 b11 b12 _ _ _ htr1L =>
                    cases hz2L with
                    | @cons _ cE2 b20 b21 b22 _ _ _ htr2L =>
                      let ctx : RoStepCtx K true :=
                        { vpx := .ctor cu [vl, vt], vpz0 := .ctor c0 [z0, tr0],
                          vpz1 := .ctor c1 [.ctor cE1 [.lit (.nat b10), .lit (.nat b11), .lit (.nat b12)], tr1],
                          vpz2 := .ctor c2 [.ctor cE2 [.lit (.nat b20), .lit (.nat b21), .lit (.nat b22)], tr2],
                          vws := .ctor cw [],
                          ok := ok, e0 := e0, e1 := e1, e2 := e2,
                          pxrV := some vt,
                          rV := fun m => match m.val with
                            | 0 => some tr0 | 1 => some tr1 | _ => some tr2 }
                      obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := steps' + 3) (by omega)
                        (fun _ _ _ _ _ _ _ _ _ hwr => by cases hwr)
                        (by
                          intro vpxr vr0 vr1 vr2 vwn _ cw' hpxr hr0 hr1 hr2 _ _ hcw' hvwn
                          have hr2' := hr2 rfl
                          simp only [ctx, Option.some.injEq] at hpxr hr0 hr1 hr2'
                          subst hpxr; subst hr0; subst hr1; subst hr2'; subst hvwn
                          obtain ⟨rv, hrunSub, houtSub⟩ := ih (hsub.wsNil_irrel hcw') htr1L htr2L (.nil hcw')
                          exact ⟨rv, houtSub, hrunSub⟩)
                        (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq)
                        (by intro _ hor _; rcases hor with ⟨_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,heq⟩ | ⟨_,_,_,_,_,_,_,_,heq⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,heq⟩ <;> cases heq)
                        (fun _ _ _ _ h => by cases h)
                        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
                        (Or.inr ⟨_, _, _, hcu, rfl, rfl, trivial⟩)
                        (Or.inr ⟨_, _, _, hc0, rfl, rfl, trivial⟩)
                        (Or.inr ⟨_, _, _, hc1, rfl, rfl, trivial⟩)
                        (fun _ => Or.inr ⟨_, _, _, hc2, rfl, rfl, trivial⟩)
                        (Or.inl ⟨_, hcw, rfl⟩)
                        (fun _ _ _ _ ⟨_,_,_,_,heq⟩ => by cases heq)
                        4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                        (hEnvInit ctx) trivial hchk
                      refine ⟨outVal, ?_, hout⟩
                      rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                      simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                        List.map_cons, List.map_nil, Sem.later]
                      exact hev
                | @consWsCons cu cB c0 cE0 c1 cE1 c2 cE2 cw cEw b0 b1 b2 b3 b4 b5 b6 b7
                    a00 a01 a02 a10 a11 a12 a20 a21 a22 w0 w1 w2 vt tr0 tr1 tr2 wr _ ok' e0' e1' e2'
                    hcu hcB hc0 hcE0 hc1 hcE1 hc2 hcE2 hcw hcEw hsub =>
                  cases hz1L with
                  | cons _ _ htr1L =>
                    cases hz2L with
                    | cons _ _ htr2L =>
                      cases hwsL with
                      | cons _ _ hwrL =>
                        obtain ⟨rv, hrunSub, houtSub⟩ := ih hsub htr1L htr2L hwrL
                        let vF : GLF := ((glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GLF)
                        let wF : ExtVal := ((w0 : GLF), (w1 : GLF), (w2 : GLF))
                        let res0 := if ok' then extValAdd (extValStep wF ((a00 : GLF), (a01 : GLF), (a02 : GLF)) vF) e0' else extValZero
                        let res1 := if ok' then extValAdd (extValStep wF ((a10 : GLF), (a11 : GLF), (a12 : GLF)) vF) e1' else extValZero
                        let res2 := if ok' then extValAdd (extValStep wF ((a20 : GLF), (a21 : GLF), (a22 : GLF)) vF) e2' else extValZero
                        have hresEq : ok = ok' ∧ e0 = res0 ∧ e1 = res1 ∧ e2 = res2 := by
                          cases ok' <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, res0, res1, res2, vF, wF] at hres ⊢ <;> exact hres
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := hresEq
                        let ctx : RoStepCtx K true :=
                          { vpx := .ctor cu [.ctor cB [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                                                       .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)], vt],
                            vpz0 := .ctor c0 [.ctor cE0 [.lit (.nat a00), .lit (.nat a01), .lit (.nat a02)], tr0],
                            vpz1 := .ctor c1 [.ctor cE1 [.lit (.nat a10), .lit (.nat a11), .lit (.nat a12)], tr1],
                            vpz2 := .ctor c2 [.ctor cE2 [.lit (.nat a20), .lit (.nat a21), .lit (.nat a22)], tr2],
                            vws := .ctor cw [.ctor cEw [.lit (.nat w0), .lit (.nat w1), .lit (.nat w2)], wr],
                            ok := ok, e0 := res0, e1 := res1, e2 := res2,
                            laneV := some (cB, b0, b1, b2, b3, b4, b5, b6, b7),
                            pxrV := some vt,
                            zV := fun m => match m.val with
                              | 0 => some (cE0, a00, a01, a02)
                              | 1 => some (cE1, a10, a11, a12)
                              | _ => some (cE2, a20, a21, a22),
                            rV := fun m => match m.val with
                              | 0 => some tr0 | 1 => some tr1 | _ => some tr2,
                            wV := some (cEw, w0, w1, w2), wrV := some wr,
                            recV := some (ok, e0', e1', e2', rv) }
                        obtain ⟨outVal, hev, hout⟩ := checkRoCode_sound hC ctx (k := steps' + 3) (by omega)
                          (by
                            intro vpxr vr0 vr1 vr2 vwr hpxr hr0 hr1 hr2 hwr
                            have hr2' := hr2 rfl
                            simp only [ctx, Option.some.injEq] at hpxr hr0 hr1 hr2' hwr
                            subst hpxr; subst hr0; subst hr1; subst hr2'; subst hwr
                            exact ⟨ok, e0', e1', e2', rv, rfl, houtSub, hrunSub⟩)
                          (fun _ _ _ _ _ _ _ _ _ _ _ _ hvws0 _ _ => by cases hvws0)
                          (fun ⟨_,_,_,_,_,_,heq,_⟩ => by cases heq)
                          (by intro _ hor _; rcases hor with ⟨_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,_,_,_,_,heq,_⟩ | ⟨_,_,_,_,_,heq⟩ | ⟨_,_,_,_,_,_,_,_,heq⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,heq⟩ <;> cases heq)
                          (by intro _ _ _ _ h; simp only [ctx, Option.some.injEq, Prod.mk.injEq] at h; exact h.1)
                          (by
                            intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hw hr hz0 hz1
                            simp only [ctx, Option.some.injEq, Prod.mk.injEq] at hl hw hr hz0 hz1
                            obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
                            obtain ⟨_, rfl, rfl, rfl⟩ := hw
                            obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hr
                            obtain ⟨_, rfl, rfl, rfl⟩ := hz0
                            obtain ⟨_, rfl, rfl, rfl⟩ := hz1
                            refine ⟨rfl, rfl, rfl, ?_⟩
                            intro _ _ _ _ _ hz2
                            simp only [ctx, Option.some.injEq, Prod.mk.injEq] at hz2
                            obtain ⟨_, rfl, rfl, rfl⟩ := hz2
                            rfl)
                          (Or.inr ⟨_, _, _, hcu, rfl, rfl, ⟨hcB, rfl⟩⟩)
                          (Or.inr ⟨_, _, _, hc0, rfl, rfl, ⟨hcE0, rfl⟩⟩)
                          (Or.inr ⟨_, _, _, hc1, rfl, rfl, ⟨hcE1, rfl⟩⟩)
                          (fun _ => Or.inr ⟨_, _, _, hc2, rfl, rfl, ⟨hcE2, rfl⟩⟩)
                          (Or.inr ⟨_, _, _, _, _, _, hcw, hcEw, rfl, rfl, rfl⟩)
                          (by
                            intro _ _ _ _ _
                            refine ⟨rfl, fun m _ => ?_⟩
                            match m with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl)
                          4 fd.body {} _ _ [] [] ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
                          (hEnvInit ctx) trivial hchk
                        refine ⟨outVal, ?_, ?_⟩
                        · rw [Fir.run_eq, Fir.evalCall_of P _ hfun]
                          simp only [hp, List.length_cons, List.length_nil, ↓reduceIte, Fir.callFun,
                            List.map_cons, List.map_nil, Sem.later]
                          exact hev
                        · cases ok <;> simpa [ctx, res0, res1, res2, RoOutVal] using hout

end FirMatch

/-! ## Section 5: Relative Clock Bounds (`0, 1`) & Decidable Checkers -/

/-- Typed `ShapeCert` and constructor-table indices characterizing a `roFold{2,3}ptChecked` binding. -/
structure RoFoldIds where
  dUList    : Nat
  ciUNil    : Nat
  ciUCons   : Nat
  idxUNil   : Nat
  idxUCons  : Nat
  kUNil     : CtorKey
  kUCons    : CtorKey
  laneIsPtr : Bool
  dByte     : Nat
  idxByte   : Nat
  kByte     : CtorKey
  dEList    : Nat
  ciENil    : Nat
  ciECons   : Nat
  idxENil   : Nat
  idxECons  : Nat
  kENil     : CtorKey
  kECons    : CtorKey
  dExt      : Nat
  idxExt    : Nat
  kExt      : CtorKey
  indBool   : Src.CId
  idxFalse  : Nat
  idxTrue   : Nat
  kFalse    : CtorKey
  kTrue     : CtorKey
  dOut      : Nat
  idxOut    : Nat
  kOut      : CtorKey

def RoFoldIds.toKeys (I : RoFoldIds) : RoKeys :=
  { kUNil := I.kUNil, kUCons := I.kUCons, kByte := I.kByte,
    kENil := I.kENil, kECons := I.kECons, kExt := I.kExt,
    kFalse := I.kFalse, kTrue := I.kTrue, kOut := I.kOut }

def RoFoldIds.toAiurLayout (I : RoFoldIds) : RoFoldAiurLayout :=
  roFoldAiurLayoutOf I.dUList I.idxUNil I.idxUCons I.kUNil I.kUCons I.laneIsPtr
    I.dByte I.idxByte I.kByte I.dEList I.idxENil I.idxECons I.kENil I.kECons
    I.dExt I.idxExt I.kExt I.indBool I.idxFalse I.idxTrue I.kFalse I.kTrue
    I.dOut I.idxOut I.kOut

private def findCtorIdx? (ctors : List IxCC.Lam.CtorInfo) (k : CtorKey) : Option Nat :=
  go 0 ctors
where
  go (i : Nat) : List IxCC.Lam.CtorInfo → Option Nat
    | [] => none
    | e :: rest => if decide (e.key = k) then some i else go (i + 1) rest

/-- Extract all typed layout indices for a 2-point (`arity3 = false`) or 3-point (`arity3 = true`)
`roFold` function from `(P, cert, plan, g)`. -/
def findRoFoldIds? (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (arity3 : Bool) : Option RoFoldIds := do
  let fd ← P.fun? g
  let fast := bigFast P cert
  let (dUList, dEList) ←
    if arity3 then
      match paramBigReps cert plan fast g fd with
      | [.base (.data du), .base (.data de0), .base (.data de1), .base (.data de2), .base (.data de3)] =>
        if de0 == de1 && de0 == de2 && de0 == de3 then some (du, de0) else none
      | _ => none
    else
      match paramBigReps cert plan fast g fd with
      | [.base (.data du), .base (.data de0), .base (.data de1), .base (.data de2)] =>
        if de0 == de1 && de0 == de2 then some (du, de0) else none
      | _ => none
  let dOut ← match retBigRep cert plan fast g with | .base (.data d) => some d | _ => none
  let dU ← cert.data? dUList
  let (ciUNil, kUNil, ciUCons, kUCons, shUH) ←
    match dU.ctors with
    | [(k0, []), (k1, [shH, _])] => some (0, k0, 1, k1, shH)
    | [(k0, [shH, _]), (k1, [])] => some (1, k1, 0, k0, shH)
    | _ => none
  let dByte ← match bigDataFieldRep plan fast dUList ciUCons 0 shUH with
    | .base (.data db) => some db | _ => none
  let laneIsPtr := bigDataFieldNeedsPtr fast dUList (.base (.data dByte))
  let dB ← cert.data? dByte
  let kByte ← match dB.ctors with | [(k, _)] => some k | _ => none
  let dE ← cert.data? dEList
  let (ciENil, kENil, ciECons, kECons, shEH) ←
    match dE.ctors with
    | [(k0, []), (k1, [shH, _])] => some (0, k0, 1, k1, shH)
    | [(k0, [shH, _]), (k1, [])] => some (1, k1, 0, k0, shH)
    | _ => none
  let dExt ← match bigDataFieldRep plan fast dEList ciECons 0 shEH with
    | .base (.data de) => some de | _ => none
  let dX ← cert.data? dExt
  let kExt ← match dX.ctors with | [(k, _)] => some k | _ => none
  let dO ← cert.data? dOut
  let (kOut, shB) ←
    if arity3 then
      match dO.ctors with | [(k, [shB, _, _, _])] => some (k, shB) | _ => none
    else
      match dO.ctors with | [(k, [shB, _, _])] => some (k, shB) | _ => none
  let indBool ← match bigDataFieldRep plan fast dOut 0 0 shB with
    | .base (.enum ind) => some ind | _ => none
  let kFalse ← P.known.boolFalse
  let kTrue ← P.known.boolTrue
  let idxUNil ← findCtorIdx? P.ctors kUNil
  let idxUCons ← findCtorIdx? P.ctors kUCons
  let idxByte ← findCtorIdx? P.ctors kByte
  let idxENil ← findCtorIdx? P.ctors kENil
  let idxECons ← findCtorIdx? P.ctors kECons
  let idxExt ← findCtorIdx? P.ctors kExt
  let idxFalse ← findCtorIdx? P.ctors kFalse
  let idxTrue ← findCtorIdx? P.ctors kTrue
  let idxOut ← findCtorIdx? P.ctors kOut
  return { dUList, ciUNil, ciUCons, idxUNil, idxUCons, kUNil, kUCons, laneIsPtr,
           dByte, idxByte, kByte, dEList, ciENil, ciECons, idxENil, idxECons, kENil, kECons,
           dExt, idxExt, kExt, indBool, idxFalse, idxTrue, kFalse, kTrue, dOut, idxOut, kOut }

/-- Build standard decidable `RoCallees` for `P` from the certified base-field and `ExtGl`
matchers. -/
def roCalleesOf (P : Program) (K : RoKeys) : RoCallees :=
  let isAdd := BigNatU64BytesProof.isAddFn P
  let isMul := BigNatU64BytesProof.isMulFn P
  let isSub : FunId → Bool := fun f =>
    match P.fun? f with | some fd => BigNatGlSubProof.matchesSub fd | none => false
  { isGlValBytes := fun f =>
      match P.fun? f with
      | some fd => BigNatU64BytesProof.matchesGlValBytes isAdd isMul K.kByte fd
      | none => false
    isGlSub := isSub
    isExtMul := fun f =>
      match P.fun? f with
      | some fd => BigNatExtGlProof.matchesExtMul isAdd isSub isMul K.kExt fd
      | none => false
    isExtAdd := fun f =>
      match P.fun? f with
      | some fd => BigNatExtGlProof.matchesExtAdd isAdd K.kExt fd
      | none => false }

theorem roCalleesSound_of (P : Program) (K : RoKeys) :
    RoCalleesSound P K (roCalleesOf P K) := by
  have hAdd : ∀ f a b, BigNatU64BytesProof.isAddFn P f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))) := by
    intro f a b hf
    rw [BigNatU64BytesProof.isAddFn_sound hf a b]
    change Sem.Result.ok (Val.lit (.nat ((a + b) % StarkWire.glPrime))) = _
    rw [← Nat.cast_add, ZMod.val_natCast]; rfl
  have hMul : ∀ f a b, BigNatU64BytesProof.isMulFn P f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))) := by
    intro f a b hf
    rw [BigNatU64BytesProof.isMulFn_sound hf a b]
    change Sem.Result.ok (Val.lit (.nat ((a * b) % StarkWire.glPrime))) = _
    rw [← Nat.cast_mul, ZMod.val_natCast]; rfl
  have hSub : ∀ f a b, (match P.fun? f with | some fd => BigNatGlSubProof.matchesSub fd | none => false) = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))) := by
    intro f a b hf
    cases hfd : P.fun? f with
    | none => simp [hfd] at hf
    | some fd => simp only [hfd] at hf; exact BigNatGlSubProof.matchesSub_sound hfd hf a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf c hc b0 b1 b2 b3 b4 b5 b6 b7
    dsimp only [roCalleesOf] at hf
    cases hfd : P.fun? f with
    | none => simp [hfd] at hf
    | some fd =>
      simp only [hfd] at hf
      have hrun := BigNatU64BytesProof.matchesGlValBytes_sound hfd hf
        (fun _ hg a b => BigNatU64BytesProof.isAddFn_sound hg a b)
        (fun _ hg a b => BigNatU64BytesProof.isMulFn_sound hg a b)
        hc b0 b1 b2 b3 b4 b5 b6 b7
      simpa only [glValBytesNat, ZMod.natCast_zmod_val] using hrun
  · intro f hf a b
    exact hSub f a b hf
  · intro f hf
    dsimp only [roCalleesOf] at hf
    cases hfd : P.fun? f with
    | none => simp [hfd] at hf
    | some fd =>
      simp only [hfd] at hf
      exact BigNatExtGlProof.matchesExtMul_sound hfd hAdd hSub hMul hf
  · intro f hf
    dsimp only [roCalleesOf] at hf
    cases hfd : P.fun? f with
    | none => simp [hfd] at hf
    | some fd =>
      simp only [hfd] at hf
      exact BigNatExtGlProof.matchesExtAdd_sound hfd hAdd hf

/-- Relative FIR clock bound (`slope = 0`, `slack = 1`) for 2-point `roFold2ptChecked` in an
arbitrary `World GLF`. -/
theorem guardedRoFold2Relative_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {fd : Fun} {I : RoFoldIds}
    {px pz0 pz1 ws : String}
    (hfun : P.fun? g = some fd)
    (hmatch : matchesRoFold2 P I.toKeys (roCalleesOf P I.toKeys) g fd = true)
    (hargs : paramBigReps cert plan (bigFast P cert) g fd =
      [.base (.data I.dUList), .base (.data I.dEList), .base (.data I.dEList), .base (.data I.dEList)])
    (hret : retBigRep cert plan (bigFast P cert) g = .base (.data I.dOut))
    (hnames : roFold2ParamNamesOk px pz0 pz1 ws = true)
    (LU : U64ListLayout P cert plan I.dUList I.ciUNil I.ciUCons I.idxUNil I.idxUCons
      I.kUNil I.kUCons I.dByte I.idxByte I.kByte I.laneIsPtr)
    (LE : ExtListLayout P cert plan I.dEList I.ciENil I.ciECons I.idxENil I.idxECons
      I.kENil I.kECons I.dExt I.idxExt I.kExt)
    (LB : BoolEnumLayout P cert I.indBool I.kFalse I.kTrue I.idxFalse I.idxTrue)
    (LO : RoFold2OutLayout P cert plan I.dOut I.idxOut I.kOut I.indBool I.dExt)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName I.dExt) (ctorNameOf I.idxExt I.kExt)).body))
    (wfLoop : Gadgets.WorldHasFn world (qualified (roFoldLoopName (funName g)))
      ["_rf_px", "_rf_pz0", "_rf_pz1", "_rf_ws",
       "_rf_a00", "_rf_a01", "_rf_a02", "_rf_a10", "_rf_a11", "_rf_a12"]
      (qualifyExprF GLF (guardedRoFold2LoopBody I.toAiurLayout (roFoldLoopName (funName g)))))
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [px, pz0, pz1, ws]
      (qualifyExprF GLF (guardedRoFold2Body (funName g) px pz0 pz1 ws))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  have chipN : BigChipSpecN P cert plan world g (qualified (funName g))
      (fun d vs outVal =>
        ∃ steps, steps < d ∧ ∃ vpx vpz0 vpz1 vws ok e0 e1,
          vs = [vpx, vpz0, vpz1, vws] ∧
          RoFold2Trace I.kUNil I.kUCons I.kByte I.kENil I.kECons I.kExt
            vpx vpz0 vpz1 vws steps (ok, e0, e1) ∧
          IsExtList I.kENil I.kECons I.kExt vpz1 ∧
          IsExtList I.kENil I.kECons I.kExt vws ∧
          Fir.run P (steps + 3) g vs = .ok outVal) := by
    constructor
    intro fd' fdAt d vs wsV h out h' inputs _ call
    rw [hfun] at fdAt; cases fdAt
    rw [hargs] at inputs
    cases inputs with | cons rpx t0 =>
    cases t0 with | cons rpz0 t1 =>
    cases t1 with | cons rpz1 t2 =>
    cases t2 with | cons rws t3 =>
    cases t3
    obtain ⟨steps, hlt, ok, e0, e1, htr, houtM⟩ :=
      guardedRoFold2_world agree kw gw hnames LU LE wfEnc wfLoop wfWrap rpx rpz0 rpz1 rws call
    have hz1L := LE.isExtList_of_btvr rpz1
    have hwsL := LE.isExtList_of_btvr rws
    obtain ⟨outVal, hrun, hfirOut⟩ :=
      matchesRoFold2_sound hfun (roCalleesSound_of P I.toKeys) hmatch htr hz1L hwsL
    refine ⟨outVal, ⟨steps, hlt, _, _, _, _, ok, e0, e1, rfl, htr, hz1L, hwsL, hrun⟩, ?_⟩
    rw [hret]
    obtain ⟨cOut, cB, cE0, cE1, hcOut, hcB, hcE0, hcE1, rfl⟩ := hfirOut
    cases ok
    · simp only [RoFold2OutMatches, Bool.false_eq_true, ↓reduceIte] at houtM
      obtain ⟨z, hrc, rfl⟩ := houtM
      exact LO.btvr_mk hcOut (LB.btvr_mk_false hcB)
        (LE.extLay.btvr_mk hcE0 hrc hrc hrc) (LE.extLay.btvr_mk hcE1 hrc hrc hrc)
    · simp only [RoFold2OutMatches, ↓reduceIte] at houtM
      obtain ⟨p00, p01, p02, p10, p11, p12, rfl, r00, r01, r02, r10, r11, r12⟩ := houtM
      exact LO.btvr_mk hcOut (LB.btvr_mk_true hcB)
        (LE.extLay.btvr_mk hcE0 r00 r01 r02) (LE.extLay.btvr_mk hcE1 r10 r11 r12)
  apply BigBoundSoundRelative.ofChipAndBody chipN
  · intro d' vs v spec
    obtain ⟨steps, hlt, _, _, _, _, _, _, _, _, _, _, _, hrun⟩ := spec
    exact ⟨steps + 3, by omega, hrun⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Relative FIR clock bound (`slope = 0`, `slack = 1`) for 3-point `roFold3ptChecked` in an
arbitrary `World GLF`. -/
theorem guardedRoFold3Relative_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {fd : Fun} {I : RoFoldIds}
    {px pz0 pz1 pz2 ws : String}
    (hfun : P.fun? g = some fd)
    (hmatch : matchesRoFold3 P I.toKeys (roCalleesOf P I.toKeys) g fd = true)
    (hargs : paramBigReps cert plan (bigFast P cert) g fd =
      [.base (.data I.dUList), .base (.data I.dEList), .base (.data I.dEList),
       .base (.data I.dEList), .base (.data I.dEList)])
    (hret : retBigRep cert plan (bigFast P cert) g = .base (.data I.dOut))
    (hnames : roFold3ParamNamesOk px pz0 pz1 pz2 ws = true)
    (LU : U64ListLayout P cert plan I.dUList I.ciUNil I.ciUCons I.idxUNil I.idxUCons
      I.kUNil I.kUCons I.dByte I.idxByte I.kByte I.laneIsPtr)
    (LE : ExtListLayout P cert plan I.dEList I.ciENil I.ciECons I.idxENil I.idxECons
      I.kENil I.kECons I.dExt I.idxExt I.kExt)
    (LB : BoolEnumLayout P cert I.indBool I.kFalse I.kTrue I.idxFalse I.idxTrue)
    (LO : RoFold3OutLayout P cert plan I.dOut I.idxOut I.kOut I.indBool I.dExt)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (wfEnc : Gadgets.WorldHasFn world (qualified encodeExtName) ["c0", "c1", "c2"]
      (qualifyExprF GLF (encodeExtFn (dataName I.dExt) (ctorNameOf I.idxExt I.kExt)).body))
    (wfLoop : Gadgets.WorldHasFn world (qualified (roFoldLoopName (funName g)))
      ["_rf_px", "_rf_pz0", "_rf_pz1", "_rf_pz2", "_rf_ws",
       "_rf_a00", "_rf_a01", "_rf_a02",
       "_rf_a10", "_rf_a11", "_rf_a12",
       "_rf_a20", "_rf_a21", "_rf_a22"]
      (qualifyExprF GLF (guardedRoFold3LoopBody I.toAiurLayout (roFoldLoopName (funName g)))))
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [px, pz0, pz1, pz2, ws]
      (qualifyExprF GLF (guardedRoFold3Body (funName g) px pz0 pz1 pz2 ws))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  have chipN : BigChipSpecN P cert plan world g (qualified (funName g))
      (fun d vs outVal =>
        ∃ steps, steps < d ∧ ∃ vpx vpz0 vpz1 vpz2 vws ok e0 e1 e2,
          vs = [vpx, vpz0, vpz1, vpz2, vws] ∧
          RoFold3Trace I.kUNil I.kUCons I.kByte I.kENil I.kECons I.kExt
            vpx vpz0 vpz1 vpz2 vws steps (ok, e0, e1, e2) ∧
          IsExtList I.kENil I.kECons I.kExt vpz1 ∧
          IsExtList I.kENil I.kECons I.kExt vpz2 ∧
          IsExtList I.kENil I.kECons I.kExt vws ∧
          Fir.run P (steps + 3) g vs = .ok outVal) := by
    constructor
    intro fd' fdAt d vs wsV h out h' inputs _ call
    rw [hfun] at fdAt; cases fdAt
    rw [hargs] at inputs
    cases inputs with | cons rpx t0 =>
    cases t0 with | cons rpz0 t1 =>
    cases t1 with | cons rpz1 t2 =>
    cases t2 with | cons rpz2 t3 =>
    cases t3 with | cons rws t4 =>
    cases t4
    obtain ⟨steps, hlt, ok, e0, e1, e2, htr, houtM⟩ :=
      guardedRoFold3_world agree kw gw hnames LU LE wfEnc wfLoop wfWrap rpx rpz0 rpz1 rpz2 rws call
    have hz1L := LE.isExtList_of_btvr rpz1
    have hz2L := LE.isExtList_of_btvr rpz2
    have hwsL := LE.isExtList_of_btvr rws
    obtain ⟨outVal, hrun, hfirOut⟩ :=
      matchesRoFold3_sound hfun (roCalleesSound_of P I.toKeys) hmatch htr hz1L hz2L hwsL
    refine ⟨outVal, ⟨steps, hlt, _, _, _, _, _, ok, e0, e1, e2, rfl, htr, hz1L, hz2L, hwsL, hrun⟩, ?_⟩
    rw [hret]
    obtain ⟨cOut, cB, cE0, cE1, cE2, hcOut, hcB, hcE0, hcE1, hcE2, rfl⟩ := hfirOut
    cases ok
    · simp only [RoFold3OutMatches, Bool.false_eq_true, ↓reduceIte] at houtM
      obtain ⟨z, hrc, rfl⟩ := houtM
      exact LO.btvr_mk hcOut (LB.btvr_mk_false hcB)
        (LE.extLay.btvr_mk hcE0 hrc hrc hrc)
        (LE.extLay.btvr_mk hcE1 hrc hrc hrc)
        (LE.extLay.btvr_mk hcE2 hrc hrc hrc)
    · simp only [RoFold3OutMatches, ↓reduceIte] at houtM
      obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22, rfl,
        r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ := houtM
      exact LO.btvr_mk hcOut (LB.btvr_mk_true hcB)
        (LE.extLay.btvr_mk hcE0 r00 r01 r02)
        (LE.extLay.btvr_mk hcE1 r10 r11 r12)
        (LE.extLay.btvr_mk hcE2 r20 r21 r22)
  apply BigBoundSoundRelative.ofChipAndBody chipN
  · intro d' vs v spec
    obtain ⟨steps, hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrun⟩ := spec
    exact ⟨steps + 3, by omega, hrun⟩
  · intro _ _ _ _ _ ev
    exact ev

/-! ### Decidable `On` checkers for `unfusedWorldExcept` / `fnsRun` -/

def checkRoFold2WrapperFn (g : FunId) (I : RoFoldIds) (lfn : Lower.Fn) : Bool :=
  match lfn.params with
  | [(px, tyU), (pz0, tyE0), (pz1, tyE1), (ws, tyE2)] =>
    lfn.name == funName g &&
    lfn.typeParams.isEmpty &&
    roFold2ParamNamesOk px pz0 pz1 ws &&
    tyU == .ptr (.named (dataName I.dUList) []) &&
    tyE0 == .ptr (.named (dataName I.dEList) []) &&
    tyE1 == .ptr (.named (dataName I.dEList) []) &&
    tyE2 == .ptr (.named (dataName I.dEList) []) &&
    lfn.result == .named (dataName I.dOut) [] &&
    lfn.body == guardedRoFold2Body (funName g) px pz0 pz1 ws
  | _ => false

def checkRoFold3WrapperFn (g : FunId) (I : RoFoldIds) (lfn : Lower.Fn) : Bool :=
  match lfn.params with
  | [(px, tyU), (pz0, tyE0), (pz1, tyE1), (pz2, tyE2), (ws, tyE3)] =>
    lfn.name == funName g &&
    lfn.typeParams.isEmpty &&
    roFold3ParamNamesOk px pz0 pz1 pz2 ws &&
    tyU == .ptr (.named (dataName I.dUList) []) &&
    tyE0 == .ptr (.named (dataName I.dEList) []) &&
    tyE1 == .ptr (.named (dataName I.dEList) []) &&
    tyE2 == .ptr (.named (dataName I.dEList) []) &&
    tyE3 == .ptr (.named (dataName I.dEList) []) &&
    lfn.result == .named (dataName I.dOut) [] &&
    lfn.body == guardedRoFold3Body (funName g) px pz0 pz1 pz2 ws
  | _ => false

def checkGuardedRoFold2On (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (g : FunId) : Bool :=
  match P.fun? g, findRoFoldIds? P cert plan g false, fnsRun.find? (·.name == funName g) with
  | some fd, some I, some lfn =>
    matchesRoFold2 P I.toKeys (roCalleesOf P I.toKeys) g fd &&
    checkU64ListLayout P cert plan I.dUList I.ciUNil I.ciUCons I.idxUNil I.idxUCons
      I.kUNil I.kUCons I.dByte I.idxByte I.kByte I.laneIsPtr &&
    checkExtListLayout P cert plan I.dEList I.ciENil I.ciECons I.idxENil I.idxECons
      I.kENil I.kECons I.dExt I.idxExt I.kExt &&
    checkBoolEnumLayout P cert I.indBool I.kFalse I.kTrue I.idxFalse I.idxTrue &&
    checkRoFold2OutLayout P cert plan I.dOut I.idxOut I.kOut I.indBool I.dExt &&
    decide (paramBigReps cert plan (bigFast P cert) g fd =
      [.base (.data I.dUList), .base (.data I.dEList), .base (.data I.dEList), .base (.data I.dEList)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data I.dOut)) &&
    LinkPasses.fnMemB (encodeExtFn (dataName I.dExt) (ctorNameOf I.idxExt I.kExt)) fnsRun &&
    LinkPasses.fnMemB (guardedRoFold2LoopFn I.toAiurLayout (funName g)) fnsRun &&
    checkRoFold2WrapperFn g I lfn
  | _, _, _ => false

def checkGuardedRoFold3On (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (g : FunId) : Bool :=
  match P.fun? g, findRoFoldIds? P cert plan g true, fnsRun.find? (·.name == funName g) with
  | some fd, some I, some lfn =>
    matchesRoFold3 P I.toKeys (roCalleesOf P I.toKeys) g fd &&
    checkU64ListLayout P cert plan I.dUList I.ciUNil I.ciUCons I.idxUNil I.idxUCons
      I.kUNil I.kUCons I.dByte I.idxByte I.kByte I.laneIsPtr &&
    checkExtListLayout P cert plan I.dEList I.ciENil I.ciECons I.idxENil I.idxECons
      I.kENil I.kECons I.dExt I.idxExt I.kExt &&
    checkBoolEnumLayout P cert I.indBool I.kFalse I.kTrue I.idxFalse I.idxTrue &&
    checkRoFold3OutLayout P cert plan I.dOut I.idxOut I.kOut I.indBool I.dExt &&
    decide (paramBigReps cert plan (bigFast P cert) g fd =
      [.base (.data I.dUList), .base (.data I.dEList), .base (.data I.dEList),
       .base (.data I.dEList), .base (.data I.dEList)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data I.dOut)) &&
    LinkPasses.fnMemB (encodeExtFn (dataName I.dExt) (ctorNameOf I.idxExt I.kExt)) fnsRun &&
    LinkPasses.fnMemB (guardedRoFold3LoopFn I.toAiurLayout (funName g)) fnsRun &&
    checkRoFold3WrapperFn g I lfn
  | _, _, _ => false

private theorem worldHasFn_of_checkRoFold2Wrapper {world : World GLF} {fnsRun : List Lower.Fn}
    {g : FunId} {I : RoFoldIds} {lfn : Lower.Fn}
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (hmem : lfn ∈ fnsRun)
    (hchk : checkRoFold2WrapperFn g I lfn = true) :
    ∃ px pz0 pz1 ws, roFold2ParamNamesOk px pz0 pz1 ws = true ∧
      Gadgets.WorldHasFn world (qualified (funName g)) [px, pz0, pz1, ws]
        (qualifyExprF GLF (guardedRoFold2Body (funName g) px pz0 pz1 ws)) := by
  unfold checkRoFold2WrapperFn at hchk
  cases hp : lfn.params with
  | nil => simp [hp] at hchk
  | cons p0 r0 =>
    cases r0 with | nil => simp [hp] at hchk | cons p1 r1 =>
    cases r1 with | nil => simp [hp] at hchk | cons p2 r2 =>
    cases r2 with | nil => simp [hp] at hchk | cons p3 r3 =>
    cases r3 with | cons _ _ => simp [hp] at hchk | nil =>
    rcases p0 with ⟨px, tyU⟩; rcases p1 with ⟨pz0, tyE0⟩
    rcases p2 with ⟨pz1, tyE1⟩; rcases p3 with ⟨ws, tyE2⟩
    simp only [hp, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnm, _⟩, hnames⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hbody⟩ := hchk
    have wf := hasFns lfn hmem
    rw [hnm, hp, hbody] at wf
    exact ⟨px, pz0, pz1, ws, hnames, by simpa using wf⟩

private theorem worldHasFn_of_checkRoFold3Wrapper {world : World GLF} {fnsRun : List Lower.Fn}
    {g : FunId} {I : RoFoldIds} {lfn : Lower.Fn}
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (hmem : lfn ∈ fnsRun)
    (hchk : checkRoFold3WrapperFn g I lfn = true) :
    ∃ px pz0 pz1 pz2 ws, roFold3ParamNamesOk px pz0 pz1 pz2 ws = true ∧
      Gadgets.WorldHasFn world (qualified (funName g)) [px, pz0, pz1, pz2, ws]
        (qualifyExprF GLF (guardedRoFold3Body (funName g) px pz0 pz1 pz2 ws)) := by
  unfold checkRoFold3WrapperFn at hchk
  cases hp : lfn.params with
  | nil => simp [hp] at hchk
  | cons p0 r0 =>
    cases r0 with | nil => simp [hp] at hchk | cons p1 r1 =>
    cases r1 with | nil => simp [hp] at hchk | cons p2 r2 =>
    cases r2 with | nil => simp [hp] at hchk | cons p3 r3 =>
    cases r3 with | nil => simp [hp] at hchk | cons p4 r4 =>
    cases r4 with | cons _ _ => simp [hp] at hchk | nil =>
    rcases p0 with ⟨px, tyU⟩; rcases p1 with ⟨pz0, tyE0⟩
    rcases p2 with ⟨pz1, tyE1⟩; rcases p3 with ⟨pz2, tyE2⟩; rcases p4 with ⟨ws, tyE3⟩
    simp only [hp, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnm, _⟩, hnames⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hbody⟩ := hchk
    have wf := hasFns lfn hmem
    rw [hnm, hp, hbody] at wf
    exact ⟨px, pz0, pz1, pz2, ws, hnames, by simpa using wf⟩

theorem guardedRoFold2Relative_of_checkOn {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {fnsRun : List Lower.Fn} {g : FunId}
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (h : checkGuardedRoFold2On P cert plan fnsRun g = true) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedRoFold2On at h
  split at h
  · next fd I lfn hfd _ hlfn =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmatch, hU⟩, hE⟩, hB⟩, hO⟩, hargs⟩, hret⟩, hEnc⟩, hLoop⟩, hWrap⟩ := h
    have wfEnc := hasFns _ (LinkPasses.mem_of_fnMemB hEnc)
    have wfLoop := hasFns _ (LinkPasses.mem_of_fnMemB hLoop)
    obtain ⟨px, pz0, pz1, ws, hnames, wfWrap⟩ :=
      worldHasFn_of_checkRoFold2Wrapper hasFns (List.mem_of_find?_eq_some hlfn) hWrap
    exact guardedRoFold2Relative_world hfd hmatch hargs hret hnames
      (u64ListLayout_of_check hU) (extListLayout_of_check hE)
      (boolEnumLayout_of_check hB) (roFold2OutLayout_of_check hO)
      agree kw gw (by simpa [encodeExtFn] using wfEnc)
      (by simpa [guardedRoFold2LoopFn] using wfLoop) wfWrap
  · cases h

theorem guardedRoFold3Relative_of_checkOn {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {fnsRun : List Lower.Fn} {g : FunId}
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (h : checkGuardedRoFold3On P cert plan fnsRun g = true) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedRoFold3On at h
  split at h
  · next fd I lfn hfd _ hlfn =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmatch, hU⟩, hE⟩, hB⟩, hO⟩, hargs⟩, hret⟩, hEnc⟩, hLoop⟩, hWrap⟩ := h
    have wfEnc := hasFns _ (LinkPasses.mem_of_fnMemB hEnc)
    have wfLoop := hasFns _ (LinkPasses.mem_of_fnMemB hLoop)
    obtain ⟨px, pz0, pz1, pz2, ws, hnames, wfWrap⟩ :=
      worldHasFn_of_checkRoFold3Wrapper hasFns (List.mem_of_find?_eq_some hlfn) hWrap
    exact guardedRoFold3Relative_world hfd hmatch hargs hret hnames
      (u64ListLayout_of_check hU) (extListLayout_of_check hE)
      (boolEnumLayout_of_check hB) (roFold3OutLayout_of_check hO)
      agree kw gw (by simpa [encodeExtFn] using wfEnc)
      (by simpa [guardedRoFold3LoopFn] using wfLoop) wfWrap
  · cases h

/-! ### Direct `Source GLF` checkers (`World.checkFunction`) -/

def checkGuardedRoFold2 (s : Source GLF) (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (fuel : Nat) : Bool :=
  match P.fun? g, findRoFoldIds? P cert plan g false,
        s.program.findFunction? (qualified (funName g)) with
  | some fd, some I, some f =>
    match f.params with
    | [(px, _), (pz0, _), (pz1, _), (ws, _)] =>
      let wrapFn : Lower.Fn :=
        { name := funName g
          params := [(px, .ptr (.named (dataName I.dUList) [])),
                     (pz0, .ptr (.named (dataName I.dEList) [])),
                     (pz1, .ptr (.named (dataName I.dEList) [])),
                     (ws, .ptr (.named (dataName I.dEList) []))]
          result := .named (dataName I.dOut) []
          isInline := false
          body := guardedRoFold2Body (funName g) px pz0 pz1 ws }
      roFold2ParamNamesOk px pz0 pz1 ws &&
      matchesRoFold2 P I.toKeys (roCalleesOf P I.toKeys) g fd &&
      checkU64ListLayout P cert plan I.dUList I.ciUNil I.ciUCons I.idxUNil I.idxUCons
        I.kUNil I.kUCons I.dByte I.idxByte I.kByte I.laneIsPtr &&
      checkExtListLayout P cert plan I.dEList I.ciENil I.ciECons I.idxENil I.idxECons
        I.kENil I.kECons I.dExt I.idxExt I.kExt &&
      checkBoolEnumLayout P cert I.indBool I.kFalse I.kTrue I.idxFalse I.idxTrue &&
      checkRoFold2OutLayout P cert plan I.dOut I.idxOut I.kOut I.indBool I.dExt &&
      decide (paramBigReps cert plan (bigFast P cert) g fd =
        [.base (.data I.dUList), .base (.data I.dEList), .base (.data I.dEList), .base (.data I.dEList)]) &&
      decide (retBigRep cert plan (bigFast P cert) g = .base (.data I.dOut)) &&
      NativeGlBytesProof.checkAgreement s fuel &&
      KernelPrimSpec.checkKernelPrimWorld s &&
      GlLimbPrimProof.checkGlToFieldPrim s &&
      World.checkFunction s (encodeExtFn (dataName I.dExt) (ctorNameOf I.idxExt I.kExt)) &&
      World.checkFunction s (guardedRoFold2LoopFn I.toAiurLayout (funName g)) &&
      World.checkFunction s wrapFn
    | _ => false
  | _, _, _ => false

def checkGuardedRoFold3 (s : Source GLF) (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (fuel : Nat) : Bool :=
  match P.fun? g, findRoFoldIds? P cert plan g true,
        s.program.findFunction? (qualified (funName g)) with
  | some fd, some I, some f =>
    match f.params with
    | [(px, _), (pz0, _), (pz1, _), (pz2, _), (ws, _)] =>
      let wrapFn : Lower.Fn :=
        { name := funName g
          params := [(px, .ptr (.named (dataName I.dUList) [])),
                     (pz0, .ptr (.named (dataName I.dEList) [])),
                     (pz1, .ptr (.named (dataName I.dEList) [])),
                     (pz2, .ptr (.named (dataName I.dEList) [])),
                     (ws, .ptr (.named (dataName I.dEList) []))]
          result := .named (dataName I.dOut) []
          isInline := false
          body := guardedRoFold3Body (funName g) px pz0 pz1 pz2 ws }
      roFold3ParamNamesOk px pz0 pz1 pz2 ws &&
      matchesRoFold3 P I.toKeys (roCalleesOf P I.toKeys) g fd &&
      checkU64ListLayout P cert plan I.dUList I.ciUNil I.ciUCons I.idxUNil I.idxUCons
        I.kUNil I.kUCons I.dByte I.idxByte I.kByte I.laneIsPtr &&
      checkExtListLayout P cert plan I.dEList I.ciENil I.ciECons I.idxENil I.idxECons
        I.kENil I.kECons I.dExt I.idxExt I.kExt &&
      checkBoolEnumLayout P cert I.indBool I.kFalse I.kTrue I.idxFalse I.idxTrue &&
      checkRoFold3OutLayout P cert plan I.dOut I.idxOut I.kOut I.indBool I.dExt &&
      decide (paramBigReps cert plan (bigFast P cert) g fd =
        [.base (.data I.dUList), .base (.data I.dEList), .base (.data I.dEList),
         .base (.data I.dEList), .base (.data I.dEList)]) &&
      decide (retBigRep cert plan (bigFast P cert) g = .base (.data I.dOut)) &&
      NativeGlBytesProof.checkAgreement s fuel &&
      KernelPrimSpec.checkKernelPrimWorld s &&
      GlLimbPrimProof.checkGlToFieldPrim s &&
      World.checkFunction s (encodeExtFn (dataName I.dExt) (ctorNameOf I.idxExt I.kExt)) &&
      World.checkFunction s (guardedRoFold3LoopFn I.toAiurLayout (funName g)) &&
      World.checkFunction s wrapFn
    | _ => false
  | _, _, _ => false

theorem guardedRoFold2Relative {s : Source GLF} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {g : FunId} {fuel : Nat}
    (h : checkGuardedRoFold2 s P cert plan g fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedRoFold2 at h
  split at h
  · next fd I f hfd _ _ =>
    split at h
    · next px _ pz0 _ pz1 _ ws _ _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hmatch⟩, hU⟩, hE⟩, hB⟩, hO⟩, hargs⟩, hret⟩, hbytes⟩, hkern⟩, htf⟩, hEnc⟩, hLoop⟩, hWrap⟩ := h
      have wfEnc := World.worldHasFn_of_check s
        (by simp [encodeExtFn, qualified, Lower.moduleName, String.toList_append]) hEnc
      have wfLoop := World.worldHasFn_of_check s
        (by simp [guardedRoFold2LoopFn, qualified, Lower.moduleName, String.toList_append]) hLoop
      have wfWrap := World.worldHasFn_of_check s
        (by simp [qualified, Lower.moduleName, String.toList_append]) hWrap
      exact guardedRoFold2Relative_world hfd hmatch hargs hret hnames
        (u64ListLayout_of_check hU) (extListLayout_of_check hE)
        (boolEnumLayout_of_check hB) (roFold2OutLayout_of_check hO)
        (NativeGlBytesProof.agreement_of_check hbytes)
        (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
        (GlLimbPrimProof.glToFieldWorld_of_check htf)
        (by simpa [encodeExtFn] using wfEnc)
        (by simpa [guardedRoFold2LoopFn] using wfLoop)
        (by simpa using wfWrap)
    · cases h
  · cases h

theorem guardedRoFold3Relative {s : Source GLF} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {g : FunId} {fuel : Nat}
    (h : checkGuardedRoFold3 s P cert plan g fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedRoFold3 at h
  split at h
  · next fd I f hfd _ _ =>
    split at h
    · next px _ pz0 _ pz1 _ pz2 _ ws _ _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hmatch⟩, hU⟩, hE⟩, hB⟩, hO⟩, hargs⟩, hret⟩, hbytes⟩, hkern⟩, htf⟩, hEnc⟩, hLoop⟩, hWrap⟩ := h
      have wfEnc := World.worldHasFn_of_check s
        (by simp [encodeExtFn, qualified, Lower.moduleName, String.toList_append]) hEnc
      have wfLoop := World.worldHasFn_of_check s
        (by simp [guardedRoFold3LoopFn, qualified, Lower.moduleName, String.toList_append]) hLoop
      have wfWrap := World.worldHasFn_of_check s
        (by simp [qualified, Lower.moduleName, String.toList_append]) hWrap
      exact guardedRoFold3Relative_world hfd hmatch hargs hret hnames
        (u64ListLayout_of_check hU) (extListLayout_of_check hE)
        (boolEnumLayout_of_check hB) (roFold3OutLayout_of_check hO)
        (NativeGlBytesProof.agreement_of_check hbytes)
        (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
        (GlLimbPrimProof.glToFieldWorld_of_check htf)
        (by simpa [encodeExtFn] using wfEnc)
        (by simpa [guardedRoFold3LoopFn] using wfLoop)
        (by simpa using wfWrap)
    · cases h
  · cases h

/-- info: 'IxCC.AiurBackend.BigNatRoFoldProof.guardedRoFold2Relative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedRoFold2Relative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatRoFoldProof.guardedRoFold3Relative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedRoFold3Relative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatRoFoldProof.guardedRoFold2Relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedRoFold2Relative

/-- info: 'IxCC.AiurBackend.BigNatRoFoldProof.guardedRoFold3Relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedRoFold3Relative

end IxCC.AiurBackend.BigNatRoFoldProof

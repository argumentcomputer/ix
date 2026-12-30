import IxCCAiur.Blake3SpecCore
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for BLAKE3 Merkle Layers (`IxCCAiur.Blake3SpecMerkle`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open Internal
open private gByte from IxCCAiur.Blake3Core

/-! ## Section 7: Operational `EvalFn` Contracts for the Merkle Tree and Exported API -/

section MerkleAndAPI

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (lib : Blake3LibraryWorld world) (deps : MerkleDeps world)

/-! ### Pure Merkle Layer Model -/

/-- Parent node flags: `PARENT` (4), plus `ROOT` (8) for the root parent (12). -/
def parentFlags (root : Bool) : UInt32 := if root then 12 else 4

/-- Parent node chaining value: `compress(IV, left ++ right, 0, 64, parentFlags root)`. -/
def parentCV (root : Bool) (l r : Blake3.Pure.CV) : Blake3.Pure.CV :=
  Blake3.Pure.compress Blake3.Pure.iv (l ++ r) 0 64 (parentFlags root)

/-- Pure model of `Blake3::next_layer(layer, digest, root)` on a top-first stack `st`. -/
def nlM (root : Bool) : List Blake3.Pure.CV → Blake3.Pure.CV →
    Option Blake3.Pure.CV × List Blake3.Pure.CV
  | [], d => (some d, [])
  | other :: rest, d =>
    match nlM false rest other with
    | (none, nl) => (some d, nl)
    | (some last, nl) => (none, parentCV (root && nl.isEmpty) last d :: nl)

/-- Next stack passed to `compress_layer` after `next_layer` returns `(pending, nl)`. -/
def resM : Option Blake3.Pure.CV × List Blake3.Pure.CV → List Blake3.Pure.CV
  | (none, nl) => nl
  | (some x, nl) => x :: nl

private theorem nlM_none_eq {root : Bool} {other d : Blake3.Pure.CV}
    {rest nl : List Blake3.Pure.CV} (hr : nlM false rest other = (none, nl)) :
    nlM root (other :: rest) d = (some d, nl) := by
  simp only [nlM, hr]

private theorem nlM_some_eq {root : Bool} {other d last : Blake3.Pure.CV}
    {rest nl : List Blake3.Pure.CV} (hr : nlM false rest other = (some last, nl)) :
    nlM root (other :: rest) d = (none, parentCV (root && nl.isEmpty) last d :: nl) := by
  simp only [nlM, hr]

private theorem nlM_shape : ∀ (st : List Blake3.Pure.CV) (d : Blake3.Pure.CV) (root : Bool),
    ((nlM root st d).1 = none ↔ st.length % 2 = 1) ∧
      (nlM root st d).2.length = (st.length + 1) / 2
  | [], _, _ => by simp [nlM]
  | other :: rest, d, root => by
    have ih := nlM_shape rest other false
    rcases hr : nlM false rest other with ⟨_ | last, nl⟩
    · rw [hr] at ih; rw [nlM_none_eq hr]
      simp only [List.length_cons] at ih ⊢; simp at ih ⊢; omega
    · rw [hr] at ih; rw [nlM_some_eq hr]
      simp only [List.length_cons] at ih ⊢; simp at ih ⊢; omega

private theorem nextLayer_append : ∀ (Z W : List Blake3.Pure.CV), Z.length % 2 = 0 →
    Aiur.Library.Blake3.nextLayer (Z ++ W) =
      Aiur.Library.Blake3.nextLayer Z ++ Aiur.Library.Blake3.nextLayer W
  | [], _, _ => by simp [Aiur.Library.Blake3.nextLayer]
  | [_], _, hz => by simp at hz
  | a :: b :: Z, W, hz => by
    have ih := nextLayer_append Z W (by simp at hz; omega)
    simp only [List.cons_append, Aiur.Library.Blake3.nextLayer, ih]

private theorem nextLayer_single (x : Blake3.Pure.CV) :
    Aiur.Library.Blake3.nextLayer [x] = [x] := by
  simp [Aiur.Library.Blake3.nextLayer]

private theorem nextLayer_pair (l r : Blake3.Pure.CV) :
    Aiur.Library.Blake3.nextLayer [l, r] = [parentCV false l r] := by
  rw [Aiur.Library.Blake3.next_layer_pair_spec]; rfl

private theorem nlM_false_spec : ∀ (st : List Blake3.Pure.CV) (d : Blake3.Pure.CV),
    (resM (nlM false st d)).reverse = Aiur.Library.Blake3.nextLayer (st.reverse ++ [d])
  | [], d => by simp [nlM, resM, Aiur.Library.Blake3.nextLayer]
  | other :: rest, d => by
    have ih := nlM_false_spec rest other
    have sh := (nlM_shape rest other false).1
    rcases hr : nlM false rest other with ⟨_ | last, nl⟩
    · rw [hr] at ih sh
      have hodd : rest.length % 2 = 1 := sh.mp rfl
      rw [nlM_none_eq hr]
      have ih' : nl.reverse = Aiur.Library.Blake3.nextLayer (rest.reverse ++ [other]) := by
        simpa [resM] using ih
      show (d :: nl).reverse = _
      simp only [List.reverse_cons]
      rw [ih', nextLayer_append (rest.reverse ++ [other]) [d] (by simp; omega), nextLayer_single]
    · rw [hr] at ih sh
      have heven : rest.length % 2 = 0 := by simp at sh; omega
      rw [nlM_some_eq hr, Bool.false_and]
      show (parentCV false last d :: nl).reverse = _
      have h2 : Aiur.Library.Blake3.nextLayer (rest.reverse ++ [other]) =
          Aiur.Library.Blake3.nextLayer rest.reverse ++ [other] := by
        rw [nextLayer_append _ _ (by simp; omega), nextLayer_single]
      have ih' : nl.reverse ++ [last] = Aiur.Library.Blake3.nextLayer rest.reverse ++ [other] := by
        rw [← h2, ← ih]; simp [resM]
      obtain ⟨e1, e2⟩ := List.append_inj' ih' rfl
      obtain rfl : last = other := by simpa using e2
      simp only [List.reverse_cons]
      rw [e1, List.append_assoc, List.singleton_append,
        nextLayer_append _ [last, d] (by simp; omega), nextLayer_pair]

private theorem nlM_root (other : Blake3.Pure.CV) (rest : List Blake3.Pure.CV)
    (d : Blake3.Pure.CV) (hne : rest ≠ []) :
    nlM true (other :: rest) d = nlM false (other :: rest) d := by
  have sh := (nlM_shape rest other false).2
  rcases hr : nlM false rest other with ⟨_ | last, nl⟩
  · rw [nlM_none_eq hr, nlM_none_eq hr]
  · have hnl : nl ≠ [] := by
      rw [hr] at sh; rintro rfl
      have := List.length_pos_iff.mpr hne; simp at sh; omega
    simp only [nlM_some_eq hr, List.isEmpty_eq_false_iff.mpr hnl, Bool.and_false]

private theorem compressLayer_step (d : Blake3.Pure.CV) (rest : List Blake3.Pure.CV)
    (hne : rest ≠ []) :
    Aiur.Library.Blake3.compressLayer (resM (nlM true rest d)).reverse =
      Aiur.Library.Blake3.compressLayer (d :: rest).reverse := by
  match rest, hne with
  | [], hne => exact absurd rfl hne
  | [l], _ =>
    have e : nlM true [l] d = (none, [parentCV true l d]) := by simp [nlM]
    rw [e]
    show Aiur.Library.Blake3.compressLayer [parentCV true l d].reverse =
      Aiur.Library.Blake3.compressLayer [d, l].reverse
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Aiur.Library.Blake3.compressLayer]
    rfl
  | l :: m :: tl, _ =>
    rw [nlM_root l (m :: tl) d (by simp), nlM_false_spec,
      show (d :: l :: m :: tl).reverse = (l :: m :: tl).reverse ++ [d] from List.reverse_cons]
    have hlen : 3 ≤ ((l :: m :: tl).reverse ++ [d]).length := by simp
    generalize ((l :: m :: tl).reverse ++ [d]) = X at hlen ⊢
    rcases X with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · exact (Aiur.Library.Blake3.compress_layer_step_spec a b c t).symm

omit [DecidableEq F] in
private theorem maybeV_none {p : Option Blake3.Pure.CV}
    (h : maybeV p = (.construct "Blake3::MaybeDigest" "None" [] : SourceValue F)) : p = none := by
  cases p with
  | none => rfl
  | some _ => simp [maybeV] at h

omit [DecidableEq F] in
private theorem maybeV_some {p : Option Blake3.Pure.CV} {x : SourceValue F}
    (h : maybeV p = .construct "Blake3::MaybeDigest" "Some" [x]) :
    ∃ d, p = some d ∧ x = vecV d := by
  cases p with
  | none => simp [maybeV] at h
  | some d =>
    simp only [maybeV, Value.construct.injEq, List.cons.injEq, and_true, true_and] at h
    exact ⟨d, rfl, h.symm⟩

omit [DecidableEq F] in
private theorem parentFlags_field (root : Bool) :
    (((parentFlags root).toNat : Nat) : F) = 4 + 8 * rootF root := by
  cases root
  · show (((4 : UInt32).toNat : Nat) : F) = 4 + 8 * 0; norm_num
  · show (((12 : UInt32).toNat : Nat) : F) = 4 + 8 * 1; norm_num

private theorem parentFlags_lt (root : Bool) : (parentFlags root).toNat < 256 := by
  cases root <;> decide

omit [DecidableEq F] in
private theorem vecV_eight (a : Vector UInt32 8) :
    (vecV a : SourceValue F) =
      .tuple [wv a[0], wv a[1], wv a[2], wv a[3], wv a[4], wv a[5], wv a[6], wv a[7]] := rfl

omit [DecidableEq F] in
private theorem vecV_toList {n : Nat} (v : Vector UInt32 n) :
    (vecV v : SourceValue F) = .tuple (v.toList.map wv) := by
  unfold vecV; congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp

omit [DecidableEq F] in
private theorem vecV_append8 (a b : Vector UInt32 8) :
    (vecV (a ++ b) : SourceValue F) =
      .tuple [wv a[0], wv a[1], wv a[2], wv a[3], wv a[4], wv a[5], wv a[6], wv a[7],
              wv b[0], wv b[1], wv b[2], wv b[3], wv b[4], wv b[5], wv b[6], wv b[7]] := by
  have ea : (a.toList.map wv : List (SourceValue F)) =
      [wv a[0], wv a[1], wv a[2], wv a[3], wv a[4], wv a[5], wv a[6], wv a[7]] :=
    Value.tuple.inj ((vecV_toList a).symm.trans (vecV_eight a))
  have eb : (b.toList.map wv : List (SourceValue F)) =
      [wv b[0], wv b[1], wv b[2], wv b[3], wv b[4], wv b[5], wv b[6], wv b[7]] :=
    Value.tuple.inj ((vecV_toList b).symm.trans (vecV_eight b))
  simp only [vecV_toList, Vector.toList_append, List.map_append, ea, eb, List.cons_append,
    List.nil_append]

/-! ### `Blake3::next_layer` and `Blake3::compress_layer` -/

set_option maxHeartbeats 800000 in
include lib deps in
/-- **`Blake3::next_layer`**: pairs chaining values on the stack from bottom to top,
returning `(maybe_pending, new_layer)` as modeled by `nlM`. -/
theorem eval_next_layer_of (st : List Blake3.Pure.CV) {d : Blake3.Pure.CV} {root : Bool}
    {p r : SourceValue F} {h h' : Heap F}
    (hs : Stack h st p)
    (ev : EvalFn world "Blake3::next_layer" [p, vecV d, .field (rootF root)] h r h') :
    Heap.Extends h h' ∧ ∃ q, r = .tuple [maybeV (nlM root st d).1, q] ∧
      Stack h' (nlM root st d).2 q := by
  induction st generalizing d root p r h h' with
  | nil =>
    obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_next_layer rfl ev
    obtain ⟨v, _, bs, armBody, evLd, sel, db⟩ := evalExpr_match_inv body
    obtain ⟨pl, evpl, ld⟩ := evalExpr_load_inv evLd
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evpl
    rcases stack_inv hs ld with ⟨_, rfl⟩ | ⟨_, _, _, he, _, _⟩
    · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, _⟩
      · rw [match_construct0_same _ _ layerNode_ctor] at mt
        cases mt
        simp only [List.nil_append] at db
        obtain ⟨v1, v2, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv db
        obtain ⟨vd, evd, rfl⟩ := evalExpr_construct1_inv ev1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evd
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev2
        exact ⟨Heap.Extends.refl _, _, rfl, hs⟩
      · rw [match_construct0_same _ _ layerNode_ctor] at nm; cases nm
    · cases he
  | cons other rest ih =>
    obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_next_layer rfl ev
    obtain ⟨v, _, bs, armBody, evLd, sel, db⟩ := evalExpr_match_inv body
    obtain ⟨pl, evpl, ld⟩ := evalExpr_load_inv evLd
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evpl
    rcases stack_inv hs ld with ⟨he, _⟩ | ⟨other', rest', q0, he, rfl, hq0⟩
    · cases he
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
      · rw [match_construct_ne_ctor _ _ (by decide)] at mt; cases mt
      · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨_, sel3⟩
        · rw [match_construct2_bind _ _ layerNode_ctor] at mt2
          cases mt2
          obtain ⟨vLast, vNL, _, evRec, k1⟩ := evalExpr_let_tuple2_inv db
          obtain ⟨a0, a1, a2, _, _, _, e0, e1, e2, calRec⟩ := evalExpr_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
          rw [show (0 : F) = rootF false from rfl] at calRec
          obtain ⟨ext1, q', hq', hst'⟩ :=
            ih (d := other) (root := false) hq0 calRec
          rcases hr : nlM false rest other with ⟨pend, nl⟩
          rw [hr] at hq' hst'
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
          obtain ⟨rfl, rfl⟩ := hq'
          obtain ⟨vL, _, bsL, armL, evL, selL, dbL⟩ := evalExpr_match_inv k1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evL
          cases pend with
          | none =>
            -- Nothing pending below -> d becomes pending
            simp only [maybeV] at selL
            rcases selectArm_cons_inv selL with ⟨mtL, rfl⟩ | ⟨nmL, _⟩
            · rw [match_construct0_same _ _ maybeDigest_ctor] at mtL
              cases mtL
              simp only [List.nil_append] at dbL
              obtain ⟨u1, u2, _, eu1, eu2, rfl⟩ := evalExpr_tuple2_inv dbL
              obtain ⟨vd, evd, rfl⟩ := evalExpr_construct1_inv eu1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evd
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eu2
              rw [nlM_none_eq hr]
              exact ⟨ext1, _, rfl, hst'⟩
            · rw [match_construct0_same _ _ maybeDigest_ctor] at nmL; cases nmL
          | some last =>
            -- `last` pending below -> compress parent `(last ++ d)`
            simp only [maybeV] at selL
            rcases selectArm_cons_inv selL with ⟨mtL, _⟩ | ⟨_, selL2⟩
            · rw [match_construct_ne_ctor _ _ (by decide)] at mtL; cases mtL
            · rcases selectArm_cons_inv selL2 with ⟨mtL2, rfl⟩ | ⟨_, selL3⟩
              · rw [match_construct1_bind _ _ maybeDigest_ctor] at mtL2
                cases mtL2
                obtain ⟨vP, _, evP, k2⟩ := evalExpr_let_bind_inv dbL
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evP
                obtain ⟨vR, _, evR, k3⟩ := evalExpr_let_bind_inv k2
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evR
                obtain ⟨vIV, _, evIV, k4⟩ := evalExpr_let_bind_inv k3
                obtain ⟨rfl, rfl⟩ := deps.iv (evalExpr_call0_inv evIV)
                obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, _, evX0, k5⟩ := evalExpr_let_array8_inv k4
                obtain ⟨hlEq, rfl⟩ := evalExpr_var_eq (by simp; rfl) evX0
                rw [vecV_eight] at hlEq
                simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hlEq
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hlEq
                obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, _, evX8, k6⟩ := evalExpr_let_array8_inv k5
                obtain ⟨hdEq, rfl⟩ := evalExpr_var_eq (by simp; rfl) evX8
                rw [vecV_eight] at hdEq
                simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdEq
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hdEq
                obtain ⟨vBlk, _, evBlk, k7⟩ := evalExpr_let_bind_inv k6
                have hloc : ∀ (tailEnv : Environment F Nat) (i : Nat), i < 16 →
                    (([("x8", wv (F := F) d[0]), ("x9", wv d[1]), ("x10", wv d[2]), ("x11", wv d[3]),
                       ("x12", wv d[4]), ("x13", wv d[5]), ("x14", wv d[6]), ("x15", wv d[7])] ++
                      ([("x0", wv last[0]), ("x1", wv last[1]), ("x2", wv last[2]), ("x3", wv last[3]),
                        ("x4", wv last[4]), ("x5", wv last[5]), ("x6", wv last[6]), ("x7", wv last[7])] ++
                       tailEnv)) : Environment F Nat).find? (·.1 == s!"x{i}") =
                    some (s!"x{i}", if h8 : i < 8 then wv last[i] else if h16 : i < 16 then wv d[i - 8] else .tuple []) := by
                  intro tailEnv i hi; interval_cases i <;> rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 16)
                  (g := fun i => if h8 : i < 8 then wv (F := F) last[i]
                                 else if h16 : i < 16 then wv d[i - 8] else .tuple [])
                  (fun i hi _ _ _ ei => evalExpr_var_eq (hloc _ i (List.mem_range.mp hi)) ei) evBlk
                have hblkEq : Value.tuple ((List.range 16).map fun i =>
                    if h8 : i < 8 then wv (F := F) last[i]
                    else if h16 : i < 16 then wv d[i - 8] else .tuple []) = vecV (last ++ d) := by
                  rw [vecV_append8]; rfl
                rw [hblkEq] at k7
                obtain ⟨vN, _, bsN, armN, evN, selN, dbN⟩ := evalExpr_match_inv k7
                obtain ⟨pN, epN, ldN⟩ := evalExpr_load_inv evN
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epN
                rcases stack_inv hst' ldN with ⟨rfl, rfl⟩ | ⟨cvTop, nlTail, qTop, rfl, rfl, _⟩
                · -- `new_layer` is `Nil`: propagate `root`
                  rcases selectArm_cons_inv selN with ⟨mtN, rfl⟩ | ⟨nmN, _⟩
                  · rw [match_construct0_same _ _ layerNode_ctor] at mtN
                    cases mtN
                    simp only [List.nil_append] at dbN
                    obtain ⟨vFl, _, evFl, k8⟩ := evalExpr_let_bind_inv dbN
                    obtain ⟨vp', vm', _, evp', evm', opAdd⟩ := evalExpr_binary_inv evFl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evp'
                    obtain ⟨vr1, vr2, _, evr1, evr2, opMul⟩ := evalExpr_binary_inv evm'
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr1
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr2
                    obtain rfl := binop_mul opMul
                    obtain rfl := binop_add opAdd
                    obtain ⟨vDig, _, evDig, k9⟩ := evalExpr_let_bind_inv k8
                    obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, e0, e1, e2, e3, e4, calCI⟩ :=
                      evalExpr_call5_inv evDig
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
                    obtain ⟨rfl, rfl⟩ := evalExpr_zeroU64_inv lib e2
                    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
                    rw [← parentFlags_field root, show (64 : F) = ((64 : Nat) : F) by simp] at calCI
                    obtain ⟨rfl, rfl⟩ := deps.compress_init' (len := 64) (by omega)
                      (parentFlags_lt root) calCI
                    obtain ⟨u1, u2, _, eu1, eu2, rfl⟩ := evalExpr_tuple2_inv k9
                    obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv eu1
                    obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv eu2
                    obtain ⟨vq', vdg', _, evq', evdg', rfl⟩ := evalExpr_construct2_inv evcell
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evq'
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evdg'
                    rw [nlM_some_eq hr, List.isEmpty_nil, Bool.and_true, type_construct]
                    exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, rfl, stack_push_snoc hst'⟩
                  · rw [match_construct0_same _ _ layerNode_ctor] at nmN; cases nmN
                · -- `new_layer` is non-empty: not root (`flags = PARENT`)
                  rcases selectArm_cons_inv selN with ⟨mtN, _⟩ | ⟨_, selN2⟩
                  · rw [match_construct_ne_ctor _ _ (by decide)] at mtN; cases mtN
                  · rcases selectArm_cons_inv selN2 with ⟨mtN2, rfl⟩ | ⟨_, selN3⟩
                    · rw [match_wildcard] at mtN2
                      cases mtN2
                      simp only [List.nil_append] at dbN
                      obtain ⟨vFl, _, evFl, k8⟩ := evalExpr_let_bind_inv dbN
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evFl
                      obtain ⟨vDig, _, evDig, k9⟩ := evalExpr_let_bind_inv k8
                      obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, _, e0, e1, e2, e3, e4, calCI⟩ :=
                        evalExpr_call5_inv evDig
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
                      obtain ⟨rfl, rfl⟩ := evalExpr_zeroU64_inv lib e2
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
                      have h4 : (4 : F) = ((parentFlags false).toNat : F) := by
                        rw [parentFlags_field]; simp [rootF]
                      rw [h4, show (64 : F) = ((64 : Nat) : F) by simp] at calCI
                      obtain ⟨rfl, rfl⟩ := deps.compress_init' (len := 64) (by omega)
                        (parentFlags_lt false) calCI
                      obtain ⟨u1, u2, _, eu1, eu2, rfl⟩ := evalExpr_tuple2_inv k9
                      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv eu1
                      obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv eu2
                      obtain ⟨vq', vdg', _, evq', evdg', rfl⟩ := evalExpr_construct2_inv evcell
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evq'
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evdg'
                      rw [nlM_some_eq hr, List.isEmpty_cons, Bool.and_false, type_construct]
                      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, rfl, stack_push_snoc hst'⟩
                    · exact False.elim (selectArm_nil_inv selN3)
              · exact False.elim (selectArm_nil_inv selL3)
        · exact False.elim (selectArm_nil_inv sel3)

private def CLSpec (world : World F) (st : List Blake3.Pure.CV) : Prop :=
  ∀ {p r : SourceValue F} {h h' : Heap F},
    Stack h st p → EvalFn world "Blake3::compress_layer" [p] h r h' →
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.compressLayer st.reverse)

private theorem resM_none {p : Option Blake3.Pure.CV × List Blake3.Pure.CV} (h : p.1 = none) :
    resM p = p.2 := by
  rcases p with ⟨_ | _, _⟩
  · rfl
  · simp at h

private theorem resM_some {p : Option Blake3.Pure.CV × List Blake3.Pure.CV} {x : Blake3.Pure.CV}
    (h : p.1 = some x) : resM p = x :: p.2 := by
  rcases p with ⟨_ | _, _⟩
  · simp at h
  · simp at h; subst h; rfl

private theorem cl_core (lib : Blake3LibraryWorld world) (deps : MerkleDeps world)
    (st : List Blake3.Pure.CV)
    (ih : ∀ st' : List Blake3.Pure.CV, st'.length < st.length → CLSpec world st') :
    CLSpec world st := by
  intro p r h h' hs ev
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_layer rfl ev
  obtain ⟨vTop, _, bsTop, evTop, mtTop, k1⟩ := evalExpr_let_inv body
  obtain ⟨pl, evpl, ldTop⟩ := evalExpr_load_inv evTop
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evpl
  rcases stack_inv hs ldTop with ⟨rfl, rfl⟩ | ⟨d, rest, qRest, rfl, rfl, hrest⟩
  · rw [match_construct_ne_ctor _ _ (by decide)] at mtTop; cases mtTop
  · rw [match_construct2_bind _ _ layerNode_ctor] at mtTop
    cases mtTop
    obtain ⟨vR, _, bsR, armR, evR, selR, dbR⟩ := evalExpr_match_inv k1
    obtain ⟨pR, evpR, ldR⟩ := evalExpr_load_inv evR
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evpR
    rcases stack_inv hrest ldR with ⟨rfl, rfl⟩ | ⟨cv2, rest2, q2, rfl, rfl, _⟩
    · -- Single chaining value: it is the root
      rcases selectArm_cons_inv selR with ⟨mtR, rfl⟩ | ⟨nmR, _⟩
      · rw [match_construct0_same _ _ layerNode_ctor] at mtR
        cases mtR
        simp only [List.nil_append] at dbR
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) dbR
        refine ⟨Heap.Extends.refl _, ?_⟩
        rw [List.reverse_singleton, Aiur.Library.Blake3.compress_layer_singleton]
      · rw [match_construct0_same _ _ layerNode_ctor] at nmR; cases nmR
    · -- At least 2 chaining values: run `next_layer` and recurse
      rcases selectArm_cons_inv selR with ⟨mtR, _⟩ | ⟨_, selR2⟩
      · rw [match_construct_ne_ctor _ _ (by decide)] at mtR; cases mtR
      · rcases selectArm_cons_inv selR2 with ⟨mtR2, rfl⟩ | ⟨_, selR3⟩
        · rw [match_wildcard] at mtR2
          cases mtR2
          simp only [List.nil_append] at dbR
          obtain ⟨vLast, vNM, _, evNL, k2⟩ := evalExpr_let_tuple2_inv dbR
          obtain ⟨a0, a1, a2, _, _, _, e0, e1, e2, calNL⟩ := evalExpr_call3_inv evNL
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
          rw [show (1 : F) = rootF true from rfl] at calNL
          obtain ⟨ext1, q', hq', hst'⟩ :=
            eval_next_layer_of lib deps (cv2 :: rest2) (d := d) (root := true) hrest calNL
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq'
          obtain ⟨rfl, rfl⟩ := hq'
          obtain ⟨vL, _, bsL, armL, evL, selL, dbL⟩ := evalExpr_match_inv k2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evL
          have hsh := nlM_shape (cv2 :: rest2) d true
          rcases hr : nlM true (cv2 :: rest2) d with ⟨pend, nl⟩
          rw [hr] at selL hst' hsh
          cases pend with
          | none =>
            simp only [maybeV] at selL
            rcases selectArm_cons_inv selL with ⟨mtL, rfl⟩ | ⟨nmL, _⟩
            · rw [match_construct0_same _ _ maybeDigest_ctor] at mtL
              cases mtL
              simp only [List.nil_append] at dbL
              obtain ⟨vq, _, evq, calRec⟩ := evalExpr_call1_inv dbL
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evq
              obtain ⟨ext2, rfl⟩ := ih nl (by simp only [List.length_cons] at hsh ⊢; omega) hst' calRec
              refine ⟨ext1.trans ext2, ?_⟩
              rw [← compressLayer_step d (cv2 :: rest2) (by simp),
                resM_none (by rw [hr]), hr]
            · rw [match_construct0_same _ _ maybeDigest_ctor] at nmL; cases nmL
          | some last =>
            simp only [maybeV] at selL
            rcases selectArm_cons_inv selL with ⟨mtL, _⟩ | ⟨_, selL2⟩
            · rw [match_construct_ne_ctor _ _ (by decide)] at mtL; cases mtL
            · rcases selectArm_cons_inv selL2 with ⟨mtL2, rfl⟩ | ⟨_, selL3⟩
              · rw [match_construct1_bind _ _ maybeDigest_ctor] at mtL2
                cases mtL2
                obtain ⟨vp', _, evp', calRec⟩ := evalExpr_call1_inv dbL
                obtain ⟨vcell, _, evcell, rfl, rfl⟩ := evalExpr_store_inv evp'
                obtain ⟨vq', vl', _, evq', evl', rfl⟩ := evalExpr_construct2_inv evcell
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evq'
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evl'
                rw [type_construct] at calRec
                have heven : (cv2 :: rest2).length % 2 = 0 := by
                  have h1 := hsh.1; simp at h1; omega
                obtain ⟨ext2, rfl⟩ :=
                  ih (last :: nl) (by simp only [List.length_cons] at hsh heven ⊢; omega)
                    (stack_push_snoc hst') calRec
                refine ⟨ext1.trans ((Heap.Extends.snoc _ _).trans ext2), ?_⟩
                rw [← compressLayer_step d (cv2 :: rest2) (by simp),
                  resM_some (x := last) (by rw [hr]), hr]
              · exact False.elim (selectArm_nil_inv selL3)
        · exact False.elim (selectArm_nil_inv selR3)

private theorem eval_compress_layer_le (lib : Blake3LibraryWorld world) (deps : MerkleDeps world) :
    ∀ (N : Nat) (st : List Blake3.Pure.CV), st.length ≤ N → CLSpec world st
  | 0, st, h => cl_core lib deps st (fun _ hlt => absurd hlt (by omega))
  | N + 1, st, h => cl_core lib deps st (fun st' hlt => eval_compress_layer_le lib deps N st' (by omega))

include lib deps in
/-- **`Blake3::compress_layer`**: reduces a layer stack to its root chaining value as modeled by
`Aiur.Library.Blake3.compressLayer`. -/
theorem eval_compress_layer_of (st : List Blake3.Pure.CV) {p r : SourceValue F} {h h' : Heap F}
    (hs : Stack h st p) (ev : EvalFn world "Blake3::compress_layer" [p] h r h') :
    Heap.Extends h h' ∧ r = vecV (Aiur.Library.Blake3.compressLayer st.reverse) :=
  eval_compress_layer_le lib deps st.length st (Nat.le_refl _) hs ev


end MerkleAndAPI

end IxCC.AiurBackend.Blake3Spec

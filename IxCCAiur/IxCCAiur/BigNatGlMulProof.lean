import IxCCAiur.BigNatProof
import IxCCAiur.Compression.StarkWire
import Ix.Cert.MultiStarkRefinement.FieldBridge

/-! # Limb multiplication and reduction for the Goldilocks source operation

The physical multiplication may exceed both a machine word and the field. The two KernelPrim
calls multiply natural magnitudes and retain only the canonical remainder modulo the source
prime. The division quotient is an internal heap value.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatGlMul

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Gadgets (FieldCompatible)
open Lower (Fn Expr callE vE letE qualified qualifyExprF)
open KernelPrimSpec
open private KernelPrimSpec.kpEvalFnN_inv KernelPrimSpec.evalFn_to_evalFnN
  KernelPrimSpec.evalFnN_to_evalFn from IxCCAiur.KernelPrimSpec

variable {F : Type} [Field F] [DecidableEq F]

/-- FIR straight-line implementation of the retained `StarkWire.glMul` source body. -/
def firBody : Fir.Code :=
  .bind 2 (.prim .natMul [.var 0, .var 1])
    (.bind 3 (.prim .natMod [.var 2, .lit (.nat StarkWire.glPrime)]) (.ret (.var 3)))

theorem eval_fir {P : Fir.Program} {fid : Fir.FunId} {f : Fir.Fun}
    (find : P.fun? fid = some f) (params : f.params.map Prod.fst = [0, 1])
    (body : f.body = firBody) (a b : Nat) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) := by
  have len : f.params.length = 2 := by simpa using congrArg List.length params
  unfold Fir.run
  rw [Fir.evalCall, find]
  simp only [List.length_cons, List.length_nil, len, ↓reduceIte, params, body]
  simp only [firBody, Fir.eval]
  rfl

private theorem mod_division_trace {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {a b : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world "KernelPrim::klimbs_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ∃ q, EvalFn world "KernelPrim::klimbs_div_mod" [pa, pb] h (.tuple [q, r]) h' ∧
      RepLimbsC h' (a / b) q ∧ RepLimbsC h' (a % b) r := by
  obtain ⟨_, evN⟩ := KernelPrimSpec.evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := KernelPrimSpec.kpEvalFnN_inv w evN
    (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, _, _, evDM, k⟩ := evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨_, _, _, _, _, _, eva, evb, cal⟩ := evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  have dm := KernelPrimSpec.evalFnN_to_evalFn cal
  obtain ⟨ext, _, _, eq, hq, hr⟩ := (KernelPrimContracts.ofWorld fc w).nat_div_mod a b pa pb _ _ _ ha hb dm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) k
  exact ⟨ext, _, dm, hq, hr⟩

structure Result (world : World F) (a b : Nat) (h h' : Heap F) (out : SourceValue F) : Prop where
  heap : Heap.Extends h h'
  canonical : RepLimbsC h' (StarkWire.glMul a b) out
  belowPrime : StarkWire.glMul a b < StarkWire.glPrime
  euclidean : a * b = (a * b / StarkWire.glPrime) * StarkWire.glPrime + StarkWire.glMul a b
  division : ∃ (hm : Heap F) (product p q : SourceValue F), RepLimbs hm (a * b) product ∧
    RepLimbsC hm StarkWire.glPrime p ∧
    EvalFn world "KernelPrim::klimbs_div_mod" [product, p] hm (.tuple [q, out]) h' ∧
    RepLimbsC h' (a * b / StarkWire.glPrime) q

theorem compose {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {a b : Nat} {pa pb product p out : SourceValue F} {h hmul hm h' : Heap F}
    {locals : Environment F Nat}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (mul : EvalFn world "KernelPrim::klimbs_mul" [pa, pb] h product hmul)
    (lit : EvalExpr world [] locals (qualifyExprF F (BigNatLower.natToKlimbsExpr StarkWire.glPrime)) hmul p hm)
    (modulo : EvalFn world "KernelPrim::klimbs_mod" [product, p] hm out h') : Result world a b h h' out := by
  let c := KernelPrimContracts.ofWorld fc w
  obtain ⟨em, hp⟩ := c.nat_mul a b pa pb _ _ _ ha hb mul
  obtain ⟨el, hprime⟩ := BigNatProof.evalExpr_bigNatLit_sound fc c _ lit
  have prod := repLimbs_mono el hp
  obtain ⟨er, q, division, hq, hr⟩ := mod_division_trace fc w prod hprime.toRepLimbs modulo
  refine ⟨(em.trans el).trans er, hr, Nat.mod_lt _ (by decide : 0 < StarkWire.glPrime), ?_,
    ⟨hm, product, p, q, prod, hprime, division, hq⟩⟩
  simpa [StarkWire.glMul, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div (a * b) StarkWire.glPrime).symm

def productExpr (x y : String) : Expr :=
  callE "KernelPrim::klimbs_mul" [vE x, vE y]

def residueExpr (product : Expr) : Expr :=
  callE "KernelPrim::klimbs_mod" [product, BigNatLower.natToKlimbsExpr StarkWire.glPrime]

def boundBody (x y product remainder : String) : Expr :=
  letE product (productExpr x y) (letE remainder (residueExpr (vE product)) (vE remainder))

omit [DecidableEq F] in
private theorem qualVar (n : String) : qualifyExprF F (vE n) = .var n := by
  simp [vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualCall (name : String) (a b : Expr) : qualifyExprF F (callE name [a, b]) =
    .call (Lower.qualifyName name) (some []) [qualifyExprF F a, qualifyExprF F b] := by
  simp [callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualLet (n : String) (e body : Expr) : qualifyExprF F (letE n e body) =
    .letValue (.bind n) (qualifyExprF F e) (qualifyExprF F body) := by
  simp [letE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map]

private theorem varValue {world : World F} {locals : Environment F Nat} {name : String}
    {v r : SourceValue F} {h h' : Heap F}
    (lookup : locals.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] locals (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, sameHeap⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, sameHeap⟩

private theorem productCall {world : World F} {locals : Environment F Nat} {x y : String}
    {a b result : SourceValue F} {h h' : Heap F}
    (xIs : locals.find? (·.1 == x) = some (x, a)) (yIs : locals.find? (·.1 == y) = some (y, b))
    (ev : EvalExpr world [] locals (qualifyExprF F (productExpr x y)) h result h') :
    EvalFn world "KernelPrim::klimbs_mul" [a, b] h result h' := by
  rw [productExpr, qualCall, qualVar, qualVar] at ev
  obtain ⟨_, _, _, _, left, right, call⟩ := Gadgets.evalExpr_call2_inv ev
  obtain ⟨rfl, rfl⟩ := varValue xIs left
  obtain ⟨rfl, rfl⟩ := varValue yIs right
  exact call

theorem eval_boundBody {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {x y product remainder : String} {locals : Environment F Nat}
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (xIs : locals.find? (·.1 == x) = some (x, pa)) (yIs : locals.find? (·.1 == y) = some (y, pb))
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalExpr world [] locals (qualifyExprF F (boundBody x y product remainder)) h out h') :
    Result world a b h h' out := by
  simp only [boundBody, qualLet, qualVar] at ev
  obtain ⟨prod, _, mul, continuation⟩ := Gadgets.evalExpr_let_bind_inv ev
  obtain ⟨res, _, reduce, ret⟩ := Gadgets.evalExpr_let_bind_inv continuation
  rw [residueExpr, qualCall, qualVar] at reduce
  obtain ⟨_, _, _, _, readProd, literal, modulo⟩ := Gadgets.evalExpr_call2_inv reduce
  obtain ⟨rfl, rfl⟩ := varValue (v := prod) (by simp) readProd
  obtain ⟨rfl, rfl⟩ := varValue (v := res) (by simp) ret
  exact compose fc w ha hb (productCall xIs yIs mul) literal modulo

theorem eval_nestedBody {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {x y : String} {locals : Environment F Nat}
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (xIs : locals.find? (·.1 == x) = some (x, pa)) (yIs : locals.find? (·.1 == y) = some (y, pb))
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalExpr world [] locals (qualifyExprF F (residueExpr (productExpr x y))) h out h') :
    Result world a b h h' out := by
  rw [residueExpr, qualCall] at ev
  obtain ⟨_, _, _, _, mul, literal, modulo⟩ := Gadgets.evalExpr_call2_inv ev
  exact compose fc w ha hb (productCall xIs yIs mul) literal modulo

inductive Form where
  | bound (product remainder : String)
  | product (name : String)
  | nested
  deriving Repr, BEq

structure Layout where
  x : String
  y : String
  form : Form
  deriving Repr, BEq

def Layout.body (l : Layout) : Expr :=
  match l.form with
  | .bound p r => boundBody l.x l.y p r
  | .product p => letE p (productExpr l.x l.y) (residueExpr (vE p))
  | .nested => residueExpr (productExpr l.x l.y)

def Layout.check (l : Layout) (f : Fn) : Bool :=
  l.x != l.y && f.typeParams.isEmpty &&
    f.params == [(l.x, limbsTy), (l.y, limbsTy)] && f.result == limbsTy && f.body == l.body

private def inferredLayout? (f : Fn) : Option Layout := do
  let [(x, _), (y, _)] := f.params | none
  let form := match f.body with
    | .letValue (.bind p) _ (.letValue (.bind r) _ _) => Form.bound p r
    | .letValue (.bind p) _ _ => .product p
    | _ => .nested
  return ⟨x, y, form⟩

/-- Infer local names while requiring the complete body, two limb parameters, limb return,
and the exact source modulus. This also admits elimination of a redundant final let. -/
def layout? (f : Fn) : Option Layout :=
  (inferredLayout? f).filter (·.check f)

/-- The guarded specialization preserves this entire operation under a fresh, non-inline name. -/
theorem layout_renamed_fallback (f : Fn) (name : String) :
    layout? { f with name, isInline := false } = layout? f := by
  cases f
  rfl

theorem layout_checked {f : Fn} {l : Layout} (h : layout? f = some l) : l.check f = true := by
  cases hc : inferredLayout? f with
  | none => simp [layout?, hc] at h
  | some candidate =>
    simp [layout?, hc] at h
    exact h.2

private theorem plainBody (l : Layout) : Lower.isPlainExpr l.body = true := by
  cases l with
  | mk x y form =>
    cases form <;> simp [Layout.body, boundBody, productExpr, residueExpr, letE, vE, callE,
      Lower.isPlainExpr, Lower.isPlainList, BigNatProof.isPlainExpr_natToKlimbsExpr]

theorem checkedFunction_world {world : World F} (fc : FieldCompatible F) {f : Fn} {l : Layout}
    (kw : KernelPrimWorld world)
    (wf : Gadgets.WorldHasFn world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (selected : l.check f = true)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world (qualified f.name) [pa, pb] h out h') : Result world a b h h' out := by
  obtain ⟨x, y, form⟩ := l
  simp [Layout.check, and_assoc] at selected
  obtain ⟨distinct, _, params, _, body⟩ := selected
  rw [body, params] at wf
  obtain ⟨_, exec⟩ := Gadgets.evalFn_plain_inv wf (by rw [Lower.isPlainExpr_qualifyExprF]; exact plainBody _) ev
  have lookX : ([(x, pa), (y, pb)] : Environment F Nat).find? (·.1 == x) = some (x, pa) := by simp
  have lookY : ([(x, pa), (y, pb)] : Environment F Nat).find? (·.1 == y) = some (y, pb) := by simp [distinct]
  cases form with
  | bound prod rem => exact eval_boundBody fc kw lookX lookY ha hb exec
  | nested => exact eval_nestedBody fc kw lookX lookY ha hb exec
  | product p =>
    change EvalExpr world [] [(x, pa), (y, pb)]
      (qualifyExprF F (letE p (productExpr x y) (residueExpr (vE p)))) h out h' at exec
    rw [qualLet] at exec
    obtain ⟨prod, _, mul, reduce⟩ := Gadgets.evalExpr_let_bind_inv exec
    rw [residueExpr, qualCall, qualVar] at reduce
    obtain ⟨_, _, _, _, read, literal, modulo⟩ := Gadgets.evalExpr_call2_inv reduce
    obtain ⟨rfl, rfl⟩ := varValue (v := prod) (by simp) read
    exact compose fc kw ha hb (productCall lookX lookY mul) literal modulo

theorem checkedFunction {s : Source F} (fc : FieldCompatible F) {f : Fn} {l : Layout}
    (kernel : checkKernelPrimWorld s = true) (check : World.checkFunction s f = true)
    (selected : l.check f = true)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn s.world (qualified f.name) [pa, pb] h out h') : Result s.world a b h h' out :=
  checkedFunction_world fc (kernelPrimWorld_of_check fc kernel)
    (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) check)
    selected ha hb ev

/-- The matching FIR call returns precisely the natural represented by the canonical
output of the checked limb operation, for arbitrary magnitudes of the two inputs. -/
theorem source_to_lowered {s : Source F} (fc : FieldCompatible F) {P : Fir.Program} {fid : Fir.FunId}
    {source : Fir.Fun} (find : P.fun? fid = some source) (params : source.params.map Prod.fst = [0, 1])
    (body : source.body = firBody) {lowered : Fn} {l : Layout} (name : lowered.name = Lower.funName fid)
    (kernel : checkKernelPrimWorld s = true) (check : World.checkFunction s lowered = true)
    (matched : layout? lowered = some l)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn s.world (qualified (Lower.funName fid)) [pa, pb] h out h') :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
      Result s.world a b h h' out := by
  exact ⟨eval_fir find params body a b, checkedFunction fc kernel check (layout_checked matched) ha hb (name ▸ ev)⟩

section Canonical

open CompressionIntrinsicsProof (GLF GoldilocksBaseContracts glVal)
open Ix.Cert.MultiStarkRefinement (leBytes8Nat glValModel glLtPModel gl_to_bytes_spec glValModel_eq_natCast
  glLtPModel_eq_one_iff)

private theorem end_of_step {world : World F} (c : KernelPrimContracts world)
    {ls : List UInt64} {p zero tail : SourceValue F} {h h' : Heap F} (rep : LRep h ls p)
    (step : EvalFn world "KernelPrim::klimbs_step" [p] h (.tuple [.field 0, zero, tail]) h') :
    ls = [] ∧ h' = h := by
  obtain ⟨heap, empty | cons⟩ := c.klimbs_step ls p h _ h' rep step
  · exact ⟨empty.1, heap⟩
  · obtain ⟨_, _, _, _, _, _, _, eq⟩ := cons
    simp at eq

theorem zero_of_step {world : World F} (c : KernelPrimContracts world) {n : Nat}
    {p zero tail : SourceValue F} {h h' : Heap F} (rep : RepLimbs h n p)
    (step : EvalFn world "KernelPrim::klimbs_step" [p] h (.tuple [.field 0, zero, tail]) h') :
    n = 0 ∧ h' = h := by
  obtain ⟨ls, lsRep, val⟩ := rep
  obtain ⟨rfl, heap⟩ := end_of_step c lsRep step
  exact ⟨val.symm, heap⟩

/-- Two successful list-step observations identify a genuine singleton, even when the
input relation permits trailing zero limbs. -/
theorem singleton_of_steps {world : World F} (c : KernelPrimContracts world) {n : Nat}
    {p word tail zero rest : SourceValue F} {h hm h' : Heap F} (rep : RepLimbs h n p)
    (first : EvalFn world "KernelPrim::klimbs_step" [p] h (.tuple [.field 1, word, tail]) hm)
    (second : EvalFn world "KernelPrim::klimbs_step" [tail] hm (.tuple [.field 0, zero, rest]) h') :
    h' = h ∧ n < 2 ^ 64 ∧ Gadgets.isU64Val n word := by
  obtain ⟨ls, lsRep, val⟩ := rep
  obtain ⟨rfl, empty | cons⟩ := c.klimbs_step ls p h _ hm lsRep first
  · obtain ⟨_, _, _, eq⟩ := empty
    simp at eq
  · obtain ⟨w, tl, _, _, rfl, wordRep, tailRep, eq⟩ := cons
    simp only [Value.tuple.injEq, List.cons.injEq, and_true, true_and] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨rfl, heap⟩ := end_of_step c tailRep second
    simp [limbsVal] at val
    subst n
    exact ⟨heap, w.toNat_lt, (repU64_iff_isU64Val _ w _).mp wordRep⟩

def byteWord (bs : Fin 8 → UInt8) : SourceValue GLF :=
  .tuple [.field ((bs 0).toNat : GLF), .field ((bs 1).toNat : GLF),
    .field ((bs 2).toNat : GLF), .field ((bs 3).toNat : GLF),
    .field ((bs 4).toNat : GLF), .field ((bs 5).toNat : GLF),
    .field ((bs 6).toNat : GLF), .field ((bs 7).toNat : GLF)]

theorem fullWord (bs : Fin 8 → UInt8) : Gadgets.isU64Val (leBytes8Nat bs) (byteWord bs) :=
  ⟨(bs 0).toNat, (bs 1).toNat, (bs 2).toNat, (bs 3).toNat, (bs 4).toNat, (bs 5).toNat,
    (bs 6).toNat, (bs 7).toNat, (bs 0).toNat_lt, (bs 1).toNat_lt, (bs 2).toNat_lt,
    (bs 3).toNat_lt, (bs 4).toNat_lt, (bs 5).toNat_lt, (bs 6).toNat_lt, (bs 7).toNat_lt, rfl, rfl⟩

theorem bytes_of_fullWord {n : Nat} {v : SourceValue GLF} (rep : Gadgets.isU64Val n v) :
    ∃ bs : Fin 8 → UInt8, v = byteWord bs ∧ leBytes8Nat bs = n := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl,rfl⟩ := rep
  let bs : Fin 8 → UInt8 := ![b0.toUInt8, b1.toUInt8, b2.toUInt8, b3.toUInt8,
    b4.toUInt8, b5.toUInt8, b6.toUInt8, b7.toUInt8]
  have octet (b : Nat) (hb : b < 256) : b.toUInt8.toNat = b := by
    change (UInt8.ofNat b).toNat = b
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  refine ⟨bs, ?_, ?_⟩
  · dsimp only [bs, byteWord]
    simp [octet b0 h0, octet b1 h1, octet b2 h2, octet b3 h3,
      octet b4 h4, octet b5 h5, octet b6 h6, octet b7 h7]
  · dsimp only [leBytes8Nat, Aiur.Library.U64.pack, bs]
    simp [octet b0 h0, octet b1 h1, octet b2 h2, octet b3 h3,
      octet b4 h4, octet b5 h5, octet b6 h6, octet b7 h7]

private def boundaryBytes (n : Nat) (i : Fin 8) : UInt8 := UInt8.ofNat (n / 256 ^ i.val)

#guard let last := boundaryBytes (StarkWire.glPrime - 1)
       let prime := boundaryBytes StarkWire.glPrime
       leBytes8Nat last == StarkWire.glPrime - 1 && glLtPModel last == 1 &&
         leBytes8Nat prime == StarkWire.glPrime && glLtPModel prime == 0 &&
         glLtPModel (boundaryBytes (2^64 - 1)) == 0

/-- Conversion from checked output bytes preserves the complete canonical representative. -/
theorem canonicalLimb {world : World GLF} (c : KernelPrimContracts world) {bs : Fin 8 → UInt8}
    {v : GLF} (value : glValModel bs = v) (bound : glLtPModel bs = 1)
    {h h' : Heap GLF} {out : SourceValue GLF}
    (ev : EvalFn world "KernelPrim::klimbs_of_u64" [byteWord bs] h out h') :
    Heap.Extends h h' ∧ RepLimbsC h' v.val out := by
  obtain ⟨exactBytes, _⟩ := gl_to_bytes_spec value bound
  simpa [← exactBytes] using c.klimbs_of_u64 (leBytes8Nat bs) (byteWord bs) h out h' (fullWord bs) ev

/-- The checked byte decompositions may span the whole 64-bit word. The reduction
represented by the native field product is the same remainder as the Lean source. -/
theorem nativeProduct_checkedBytes {world : World GLF}
    (c : KernelPrimContracts world) (x y z : Fin 8 → UInt8)
    (cx : glLtPModel x = 1) (cy : glLtPModel y = 1) (cz : glLtPModel z = 1)
    {h h' : Heap GLF} {out : SourceValue GLF} (value : glValModel z = glValModel x * glValModel y)
    (wrap : EvalFn world "KernelPrim::klimbs_of_u64" [byteWord z] h out h') :
    Heap.Extends h h' ∧ leBytes8Nat x < StarkWire.glPrime ∧ leBytes8Nat y < StarkWire.glPrime ∧
      RepLimbsC h' (StarkWire.glMul (leBytes8Nat x) (leBytes8Nat y)) out := by
  have converted := canonicalLimb c value cz wrap
  have residue : (glValModel x * glValModel y).val = StarkWire.glMul (leBytes8Nat x) (leBytes8Nat y) := by
    rw [glValModel_eq_natCast, glValModel_eq_natCast, ← Nat.cast_mul, ZMod.val_natCast]
    rfl
  exact ⟨converted.1, (glLtPModel_eq_one_iff x).mp cx, (glLtPModel_eq_one_iff y).mp cy,
    residue ▸ converted.2⟩

theorem nativeMul_checkedBytes {world : World GLF} (gl : GoldilocksBaseContracts world)
    (c : KernelPrimContracts world) (x y z : Fin 8 → UInt8)
    (cx : glLtPModel x = 1) (cy : glLtPModel y = 1) (cz : glLtPModel z = 1)
    {h hm h' : Heap GLF} {out : SourceValue GLF}
    (mul : EvalFn world "Goldilocks::gl_mul" [.field (glValModel x), .field (glValModel y)]
      h (.field (glValModel z)) hm)
    (wrap : EvalFn world "KernelPrim::klimbs_of_u64" [byteWord z] hm out h') :
    Heap.Extends h h' ∧ leBytes8Nat x < StarkWire.glPrime ∧ leBytes8Nat y < StarkWire.glPrime ∧
      RepLimbsC h' (StarkWire.glMul (leBytes8Nat x) (leBytes8Nat y)) out := by
  obtain ⟨a, b, xa, yb, result, rfl⟩ := gl.gl_mul mul
  simp only [glVal, ZMod.natCast_zmod_val, Value.field.injEq] at xa yb result
  rw [← xa, ← yb] at result
  exact nativeProduct_checkedBytes c x y z cx cy cz result wrap

theorem nativeBinary_checkedBytes {world : World GLF} (c : KernelPrimContracts world)
    (x y z : Fin 8 → UInt8) (cx : glLtPModel x = 1) (cy : glLtPModel y = 1) (cz : glLtPModel z = 1)
    {locals : Environment GLF Nat} {h hm h' : Heap GLF} {out : SourceValue GLF}
    (xa : locals.find? (·.1 == "a") = some ("a", .field (glValModel x)))
    (yb : locals.find? (·.1 == "b") = some ("b", .field (glValModel y)))
    (mul : EvalExpr world [] locals (.binary .mul (.var "a") (.var "b")) h (.field (glValModel z)) hm)
    (wrap : EvalFn world "KernelPrim::klimbs_of_u64" [byteWord z] hm out h') :
    Heap.Extends h h' ∧ leBytes8Nat x < StarkWire.glPrime ∧ leBytes8Nat y < StarkWire.glPrime ∧
      RepLimbsC h' (StarkWire.glMul (leBytes8Nat x) (leBytes8Nat y)) out := by
  obtain ⟨_, _, _, left, right, product⟩ := Gadgets.evalExpr_binary_inv mul
  obtain ⟨rfl, rfl⟩ := varValue xa left
  obtain ⟨rfl, rfl⟩ := varValue yb right
  have value : glValModel z = glValModel x * glValModel y := by
    simpa [evalBinOp] using product.symm
  exact nativeProduct_checkedBytes c x y z cx cy cz value wrap

end Canonical

#guard Id.run do
  let core : Fir.Fun := { key := .const 0 [], params := [(0, .tobj), (1, .tobj)], vars := 4, body := firBody }
  let root : Fir.Fun := {
    key := .const 1 [], params := [], vars := 0
    body := .tcall 0 [.lit (.nat (2^56)), .lit (.nat (2^56))] }
  let P : Fir.Program := { funs := Src.NatMap.ofDense [core, root], size := 2, exports := [], ctors := [], known := {} }
  let cert : Fir.Shape.ShapeCert := { funs := Src.NatMap.ofDense [
    { params := [.nat, .nat], ret := .nat, vars := Src.NatMap.ofDense (List.replicate 4 .nat) },
    { params := [], ret := .nat, vars := .leaf }] }
  let sched : Schedule.CircuitSchedule := { byFun := [(0, { intrinsic := some "field.mul" })] }
  let .ok (lp, plan) := BigNatLower.lowerProgramWithBigNat P cert sched true | return false
  let some raw := lp.program.functions.find? (fun (f : Fn) => f.name == "f0") | return false
  let some opt := (InlineFuse.optimizeFns lp.program.functions).find? (fun (f : Fn) => f.name == "f0") | return false
  let otherPrime := letE "l2" (productExpr "l0" "l1") <| callE "KernelPrim::klimbs_mod"
    [vE "l2", BigNatLower.natToKlimbsExpr (StarkWire.glPrime - 1)]
  return ([0, 1, 2, 3].all (plan.isBigVar 0)) && plan.isBigRet 0 &&
    layout? raw == some ⟨"l0", "l1", .bound "l2" "l3"⟩ &&
    layout? opt == some ⟨"l0", "l1", .product "l2"⟩ &&
    (layout? { opt with body := otherPrime }).isNone &&
    (layout? { opt with result := .field }).isNone

/-- info: 'IxCC.AiurBackend.BigNatGlMul.source_to_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_to_lowered
/-- info: 'IxCC.AiurBackend.BigNatGlMul.nativeBinary_checkedBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeBinary_checkedBytes
/-- info: 'IxCC.AiurBackend.BigNatGlMul.singleton_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_of_steps

end IxCC.AiurBackend.BigNatGlMul

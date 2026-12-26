import IxCCAiur.Compression.Refine.Aggr.FixedDispatch
import IxCCAiur.Compression.Refine.Aggr.B2M16Types
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # Equality with the sixteen `B2M16` key words in the prepared fixed source

`FixedIxvmKey::assert_vk_digest(actual : B2M16::Address64Ref)` loads `*actual`
(64 bytes) and asserts `FixedIxvmKey::pack_le4(a[4k..4k+3]) == DIGEST_k` for
`k = 0..15`. The function bodies are independent of the fixed key; the sixteen
digest constants are checked through the prepared world's own lookups after
specialization.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedKeyDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open StarkWire FixedDispatch
open Refine.Aggr.B2M16

private def packLe4Code : Aiur.Generic.Function F :=
  { name := "FixedIxvmKey::pack_le4"
    params := [("b0", .field), ("b1", .field), ("b2", .field), ("b3", .field)]
    result := .field
    isInline := true
    body :=
      .binary .add
        (.binary .add
          (.binary .add
            (.call "UInt8::to_field" (some []) [.var "b0"])
            (.binary .mul (.literal 256) (.call "UInt8::to_field" (some []) [.var "b1"])))
          (.binary .mul (.literal 65536) (.call "UInt8::to_field" (some []) [.var "b2"])))
        (.binary .mul (.literal 16777216) (.call "UInt8::to_field" (some []) [.var "b3"])) }

private def assertion (k : Nat) (name msg : String) (rest : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  .letValue .wildcard (.builtin (.assertEq { message := some msg })
    [.call "FixedIxvmKey::pack_le4" (some [])
        [.index (.var "a") (4 * k), .index (.var "a") (4 * k + 1),
         .index (.var "a") (4 * k + 2), .index (.var "a") (4 * k + 3)],
     .global name (some .field)]) rest

private def code : Aiur.Generic.Function F :=
  { name := "FixedIxvmKey::assert_vk_digest"
    params := [("actual", .ptr (.array .field 64))]
    result := .tuple []
    isInline := true
    body :=
      .letValue (.bind "a") (.load (.var "actual")) <|
      assertion 0  "FixedIxvmKey::DIGEST_0"  "fixed ixvm vk: digest word 0 mismatch" <|
      assertion 1  "FixedIxvmKey::DIGEST_1"  "fixed ixvm vk: digest word 1 mismatch" <|
      assertion 2  "FixedIxvmKey::DIGEST_2"  "fixed ixvm vk: digest word 2 mismatch" <|
      assertion 3  "FixedIxvmKey::DIGEST_3"  "fixed ixvm vk: digest word 3 mismatch" <|
      assertion 4  "FixedIxvmKey::DIGEST_4"  "fixed ixvm vk: digest word 4 mismatch" <|
      assertion 5  "FixedIxvmKey::DIGEST_5"  "fixed ixvm vk: digest word 5 mismatch" <|
      assertion 6  "FixedIxvmKey::DIGEST_6"  "fixed ixvm vk: digest word 6 mismatch" <|
      assertion 7  "FixedIxvmKey::DIGEST_7"  "fixed ixvm vk: digest word 7 mismatch" <|
      assertion 8  "FixedIxvmKey::DIGEST_8"  "fixed ixvm vk: digest word 8 mismatch" <|
      assertion 9  "FixedIxvmKey::DIGEST_9"  "fixed ixvm vk: digest word 9 mismatch" <|
      assertion 10 "FixedIxvmKey::DIGEST_10" "fixed ixvm vk: digest word 10 mismatch" <|
      assertion 11 "FixedIxvmKey::DIGEST_11" "fixed ixvm vk: digest word 11 mismatch" <|
      assertion 12 "FixedIxvmKey::DIGEST_12" "fixed ixvm vk: digest word 12 mismatch" <|
      assertion 13 "FixedIxvmKey::DIGEST_13" "fixed ixvm vk: digest word 13 mismatch" <|
      assertion 14 "FixedIxvmKey::DIGEST_14" "fixed ixvm vk: digest word 14 mismatch" <|
      assertion 15 "FixedIxvmKey::DIGEST_15" "fixed ixvm vk: digest word 15 mismatch" <|
      .tuple [] }

private def word (s : Source F) (name : String) (n : Nat) : Bool :=
  decide (n < 2 ^ 32) && isLiteral (s.world.constant name (Aiur.Generic.Ty.subst [] .field)) (n : F)

/-- Match `assert_vk_digest`, `pack_le4`, `UInt8::to_field`, and the runtime bindings of all
sixteen `B2M16` digest constants `DIGEST_0..15`. -/
def check (s : Source F) (expected : Addr64) : Bool :=
  matchesFunction s "FixedIxvmKey::assert_vk_digest" code &&
  matchesFunction s "FixedIxvmKey::pack_le4" packLe4Code &&
  sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] &&
  word s "FixedIxvmKey::DIGEST_0"  (addr64Word expected 0) &&
  word s "FixedIxvmKey::DIGEST_1"  (addr64Word expected 1) &&
  word s "FixedIxvmKey::DIGEST_2"  (addr64Word expected 2) &&
  word s "FixedIxvmKey::DIGEST_3"  (addr64Word expected 3) &&
  word s "FixedIxvmKey::DIGEST_4"  (addr64Word expected 4) &&
  word s "FixedIxvmKey::DIGEST_5"  (addr64Word expected 5) &&
  word s "FixedIxvmKey::DIGEST_6"  (addr64Word expected 6) &&
  word s "FixedIxvmKey::DIGEST_7"  (addr64Word expected 7) &&
  word s "FixedIxvmKey::DIGEST_8"  (addr64Word expected 8) &&
  word s "FixedIxvmKey::DIGEST_9"  (addr64Word expected 9) &&
  word s "FixedIxvmKey::DIGEST_10" (addr64Word expected 10) &&
  word s "FixedIxvmKey::DIGEST_11" (addr64Word expected 11) &&
  word s "FixedIxvmKey::DIGEST_12" (addr64Word expected 12) &&
  word s "FixedIxvmKey::DIGEST_13" (addr64Word expected 13) &&
  word s "FixedIxvmKey::DIGEST_14" (addr64Word expected 14) &&
  word s "FixedIxvmKey::DIGEST_15" (addr64Word expected 15)

variable {s : Source F} {h h' : Heap F} {calls : List (Call F)}
  {v r : SourceValue F}

private theorem toField_id
    (htf : sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] = true)
    {x y : SourceValue F} {m m' : Heap F} {cs : List (Call F)}
    (ev : ObsFn s.world "UInt8::to_field" [x] m y m' cs) :
    y = x ∧ m' = m := by
  have obW := obs_of_sharedCalls htf (by simp) ev
  obtain ⟨rfl, rfl, -⟩ := MultiStarkSource.Aggregate.Obs.«UInt8::to_field».obs obW
  exact ⟨rfl, rfl⟩

private theorem packLe4_spec
    (hp : matchesFunction s "FixedIxvmKey::pack_le4" packLe4Code = true)
    (htf : sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] = true)
    {b0 b1 b2 b3 : UInt8} {y : SourceValue F} {m m' : Heap F} {cs : List (Call F)}
    (ev : ObsFn s.world "FixedIxvmKey::pack_le4"
      [IxVM.Refinement.Ingress.bv b0, IxVM.Refinement.Ingress.bv b1,
       IxVM.Refinement.Ingress.bv b2, IxVM.Refinement.Ingress.bv b3] m y m' cs) :
    y = natV (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) ∧ m' = m := by
  have d := ObsFn.function_inv (s := s) (lookup_of_match hp)
    (by simp [closureOf, packLe4Code, ControlLower.hasControl]) ev
  simp only [closureOf, packLe4Code, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left] at d
  have evalVarToField : ∀ {nm : String} {u : UInt8} {z : SourceValue F} {m0 m1 : Heap F} {c0 : List (Call F)},
      ([("b0", IxVM.Refinement.Ingress.bv b0), ("b1", IxVM.Refinement.Ingress.bv b1),
        ("b2", IxVM.Refinement.Ingress.bv b2), ("b3", IxVM.Refinement.Ingress.bv b3)] :
          Environment F Nat).find? (·.1 == nm) = some (nm, IxVM.Refinement.Ingress.bv u) →
      ObsExpr s.world [] [("b0", IxVM.Refinement.Ingress.bv b0), ("b1", IxVM.Refinement.Ingress.bv b1),
        ("b2", IxVM.Refinement.Ingress.bv b2), ("b3", IxVM.Refinement.Ingress.bv b3)]
        (.call "UInt8::to_field" (some []) [.var nm]) m0 z m1 c0 →
      z = .field (u.toNat : F) ∧ m1 = m0 := by
    intro nm u z m0 m1 c0 hlook dc
    obtain ⟨vs, mh, _, _, args, call, _⟩ := dc.call_inv
    rw [instanceName_plain_some] at call
    obtain ⟨u0, us0, m0', _, _, rfl, dv, anil, _⟩ := args.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := anil.nil_inv
    obtain ⟨hl, rfl, rfl⟩ := dv.var_inv
    have hvu := (Prod.mk.inj (Option.some.inj (hl.symm.trans hlook))).2
    subst hvu
    exact toField_id htf call
  obtain ⟨lhs3, rhs3, m3, _, _, d2, d3, op3, _⟩ := d.binary_inv
  obtain ⟨lhs2, rhs2, m2, _, _, d1, d2r, op2, _⟩ := d2.binary_inv
  obtain ⟨lhs1, rhs1, m1, _, _, d0, d1r, op1, _⟩ := d1.binary_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b0) rfl d0
  obtain ⟨c1l, c1r, m1', _, _, dl1, dr1, om1, _⟩ := d1r.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl1.literal_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b1) rfl dr1
  obtain rfl := IxVM.Refinement.Ingress.binop_mul om1
  obtain rfl := IxVM.Refinement.Ingress.binop_add op1
  obtain ⟨c2l, c2r, m2', _, _, dl2, dr2, om2, _⟩ := d2r.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl2.literal_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b2) rfl dr2
  obtain rfl := IxVM.Refinement.Ingress.binop_mul om2
  obtain rfl := IxVM.Refinement.Ingress.binop_add op2
  obtain ⟨c3l, c3r, m3', _, _, dl3, dr3, om3, _⟩ := d3.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl3.literal_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b3) rfl dr3
  obtain rfl := IxVM.Refinement.Ingress.binop_mul om3
  obtain rfl := IxVM.Refinement.Ingress.binop_add op3
  refine ⟨?_, rfl⟩
  simp only [natV, Value.field.injEq]
  push_cast
  ring

private theorem step {a : Addr64} {k n : Nat} (hk : k < 16) {name msg : String}
    {rest : Aiur.Generic.Expr F}
    (hp : matchesFunction s "FixedIxvmKey::pack_le4" packLe4Code = true)
    (htf : sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] = true)
    (ok : word s name n = true)
    (ev : ObsExpr s.world [] [("a", addr64V a), ("actual", v)]
      (assertion k name msg rest) h r h' calls) :
    addr64Word a k = n ∧
      ∃ calls', ObsExpr s.world [] [("a", addr64V a), ("actual", v)] rest h r h' calls' := by
  obtain ⟨bound, lit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, eq, pat, tail, _⟩ := ev.letValue_inv
  obtain ⟨_, args, app⟩ := eq.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, callExpr, restArgs, _⟩ := args.cons_inv
  obtain ⟨vs, mh, _, _, cargs, call, _⟩ := callExpr.call_inv
  rw [instanceName_plain_some] at call
  have evalIdx : ∀ {i : Nat} (hi : i < 64) {z : SourceValue F} {m0 m1 : Heap F} {c0 : List (Call F)},
      ObsExpr s.world [] [("a", addr64V a), ("actual", v)] (.index (.var "a") i) m0 z m1 c0 →
      z = IxVM.Refinement.Ingress.bv a[i] ∧ m1 = m0 := by
    intro i hi z m0 m1 c0 di
    obtain ⟨va, dv, pr⟩ := di.index_inv
    obtain ⟨hl, rfl, rfl⟩ := dv.var_inv
    cases hl
    rw [projectValue_addr64V a i hi] at pr
    exact ⟨(Except.ok.inj pr).symm, rfl⟩
  obtain ⟨u0, us0, m0, _, _, rfl, di0, a1, _⟩ := cargs.cons_inv
  obtain ⟨u1, us1, m1, _, _, rfl, di1, a2, _⟩ := a1.cons_inv
  obtain ⟨u2, us2, m2, _, _, rfl, di2, a3, _⟩ := a2.cons_inv
  obtain ⟨u3, us3, m3, _, _, rfl, di3, a4, _⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di0
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di1
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di2
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di3
  obtain ⟨rfl, rfl⟩ := packLe4_spec hp htf call
  obtain ⟨_, _, _, _, _, rfl, constObs, last, _⟩ := restArgs.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := constObs.global_literal_inv (eq_of_isLiteral lit)
  obtain ⟨rfl, rfl, rfl⟩ := last.nil_inv
  obtain ⟨heq, rfl⟩ := Builtin.assertEq_inv app
  obtain rfl := matchPattern_wildcard_inv pat
  have hwd : addr64Word a k =
      (a[4 * k]'(by omega)).toNat + 256 * (a[4 * k + 1]'(by omega)).toNat +
      65536 * (a[4 * k + 2]'(by omega)).toNat + 16777216 * (a[4 * k + 3]'(by omega)).toNat := by
    rw [addr64Word_eq a ⟨k, hk⟩]; simp [addr64Words16]
  rw [← hwd] at heq
  simp only [List.nil_append] at tail
  exact ⟨natCast_inj (lt_p_of_lt32 (addr64Word_lt a k))
    (lt_p_of_lt32 (of_decide_eq_true bound)) (Value.field.inj heq), _, tail⟩

/-- An accepting invocation of `FixedIxvmKey::assert_vk_digest` on a represented 64-byte
`B2M16` address forces full 64-byte equality with `expected`. -/
theorem eq_of_obs {a expected : Addr64} (ok : check s expected = true)
    (ha : RepAddr64 h a v)
    (ev : ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls) :
    a = expected := by
  simp only [check, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨hfn, hp, htf, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := ok
  have d0 := ObsFn.function_inv (s := s) (lookup_of_match hfn)
    (by simp [closureOf, code, assertion, ControlLower.hasControl]) ev
  simp only [closureOf, code, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left] at d0
  obtain ⟨va, m0, bs0, _, _, dload, mt0, a0, _⟩ := d0.letValue_inv
  obtain ⟨pv, dvar, hld⟩ := dload.load_inv
  obtain ⟨hl, rfl, rfl⟩ := dvar.var_inv
  cases hl
  rw [ha.load] at hld
  cases hld
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨e0,  _, a1⟩  := step (by omega) hp htf w0  a0
  obtain ⟨e1,  _, a2⟩  := step (by omega) hp htf w1  a1
  obtain ⟨e2,  _, a3⟩  := step (by omega) hp htf w2  a2
  obtain ⟨e3,  _, a4⟩  := step (by omega) hp htf w3  a3
  obtain ⟨e4,  _, a5⟩  := step (by omega) hp htf w4  a4
  obtain ⟨e5,  _, a6⟩  := step (by omega) hp htf w5  a5
  obtain ⟨e6,  _, a7⟩  := step (by omega) hp htf w6  a6
  obtain ⟨e7,  _, a8⟩  := step (by omega) hp htf w7  a7
  obtain ⟨e8,  _, a9⟩  := step (by omega) hp htf w8  a8
  obtain ⟨e9,  _, a10⟩ := step (by omega) hp htf w9  a9
  obtain ⟨e10, _, a11⟩ := step (by omega) hp htf w10 a10
  obtain ⟨e11, _, a12⟩ := step (by omega) hp htf w11 a11
  obtain ⟨e12, _, a13⟩ := step (by omega) hp htf w12 a12
  obtain ⟨e13, _, a14⟩ := step (by omega) hp htf w13 a13
  obtain ⟨e14, _, a15⟩ := step (by omega) hp htf w14 a14
  obtain ⟨e15, _, _⟩   := step (by omega) hp htf w15 a15
  apply addr64_eq_of_words16
  intro k
  fin_cases k <;> assumption

/-- info: 'Refine.Aggr.FixedKeyDigest.eq_of_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_obs

end Refine.Aggr.FixedKeyDigest

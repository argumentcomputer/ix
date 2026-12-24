import IxCCAiur.Compression.Refine.Aggr.FixedDispatch

/-! # Equality with the eight key words in the prepared fixed source

The function body is independent of the fixed key. The digest constants
are checked through the prepared world's own lookups after specialization.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedKeyDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire FixedDispatch

private def assertion (i : Nat) (name msg : String) (rest : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  .letValue .wildcard (.builtin (.assertEq {message := some msg})
    [.index (.var "actual") i, .global name (some .field)]) rest

private def code : Aiur.Generic.Function F :=
  { name := "FixedIxvmKey::assert_vk_digest"
    params := [("actual", .array .field 8)]
    result := .tuple []
    isInline := true
    body :=
      assertion 0 "FixedIxvmKey::DIGEST_0" "fixed ixvm vk: digest word 0 mismatch" <|
      assertion 1 "FixedIxvmKey::DIGEST_1" "fixed ixvm vk: digest word 1 mismatch" <|
      assertion 2 "FixedIxvmKey::DIGEST_2" "fixed ixvm vk: digest word 2 mismatch" <|
      assertion 3 "FixedIxvmKey::DIGEST_3" "fixed ixvm vk: digest word 3 mismatch" <|
      assertion 4 "FixedIxvmKey::DIGEST_4" "fixed ixvm vk: digest word 4 mismatch" <|
      assertion 5 "FixedIxvmKey::DIGEST_5" "fixed ixvm vk: digest word 5 mismatch" <|
      assertion 6 "FixedIxvmKey::DIGEST_6" "fixed ixvm vk: digest word 6 mismatch" <|
      assertion 7 "FixedIxvmKey::DIGEST_7" "fixed ixvm vk: digest word 7 mismatch" <|
      .tuple [] }

private def word (s : Source F) (name : String) (n : Nat) : Bool :=
  decide (n < 2 ^ 32) && isLiteral (s.world.constant name (Aiur.Generic.Ty.subst [] .field)) (n : F)

/-- Match the body and the runtime bindings of its eight global constants.
Expected values must be canonical 32-bit digest words. -/
def check (s : Source F) (expected : Digest32Words) : Bool :=
  matchesFunction s "FixedIxvmKey::assert_vk_digest" code &&
  word s "FixedIxvmKey::DIGEST_0" expected.w0 &&
  word s "FixedIxvmKey::DIGEST_1" expected.w1 &&
  word s "FixedIxvmKey::DIGEST_2" expected.w2 &&
  word s "FixedIxvmKey::DIGEST_3" expected.w3 &&
  word s "FixedIxvmKey::DIGEST_4" expected.w4 &&
  word s "FixedIxvmKey::DIGEST_5" expected.w5 &&
  word s "FixedIxvmKey::DIGEST_6" expected.w6 &&
  word s "FixedIxvmKey::DIGEST_7" expected.w7

variable {s : Source F} {h h' : Heap F} {calls : List (Call F)}
  {v r : SourceValue F}

private theorem step {i n : Nat} {name msg : String} {rest : Aiur.Generic.Expr F}
    (ok : word s name n = true)
    (ev : ObsExpr s.world [] [("actual", v)] (assertion i name msg rest) h r h' calls) :
    Canon n ∧ projectValue v i = .ok (natV n) ∧
      ObsExpr s.world [] [("actual", v)] rest h r h' calls := by
  obtain ⟨bound, lit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, eq, pat, tail, rfl⟩ := ev.letValue_inv
  obtain ⟨_, args, app⟩ := eq.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, idx, restArgs, rfl⟩ := args.cons_inv
  obtain ⟨_, varObs, proj⟩ := idx.index_inv
  obtain ⟨lookup, rfl, rfl⟩ := varObs.var_inv
  cases lookup
  obtain ⟨_, _, _, _, _, rfl, constObs, last, rfl⟩ := restArgs.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := constObs.global_literal_inv (eq_of_isLiteral lit)
  obtain ⟨rfl, rfl, rfl⟩ := last.nil_inv
  obtain ⟨rfl, rfl⟩ := Builtin.assertEq_inv app
  obtain rfl := matchPattern_wildcard_inv pat
  exact ⟨lt_p_of_lt32 (of_decide_eq_true bound), proj, tail⟩

/-- An accepting invocation with canonical input forces equality as natural
words. The expected digest can in particular be `keyDigest kb.data.toList`. -/
theorem eq_of_obs {d expected : Digest32Words} (ok : check s expected = true)
    (hd : WordsCanon d)
    (ev : ObsFn s.world "FixedIxvmKey::assert_vk_digest" [wordsV d] h r h' calls) :
    d = expected := by
  simp only [check, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨hfn, w0, w1, w2, w3, w4, w5, w6, w7⟩ := ok
  have a0 := ObsFn.function_inv (s := s) (lookup_of_match hfn)
    (by simp [closureOf, code, assertion, ControlLower.hasControl]) ev
  simp only [closureOf, code, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left] at a0
  obtain ⟨b0, p0, a1⟩ := step w0 a0
  obtain ⟨b1, p1, a2⟩ := step w1 a1
  obtain ⟨b2, p2, a3⟩ := step w2 a2
  obtain ⟨b3, p3, a4⟩ := step w3 a3
  obtain ⟨b4, p4, a5⟩ := step w4 a4
  obtain ⟨b5, p5, a6⟩ := step w5 a5
  obtain ⟨b6, p6, a7⟩ := step w6 a6
  obtain ⟨b7, p7, _⟩ := step w7 a7
  apply Eq.symm
  apply proj8_wordsV ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ hd
  intro i hi
  interval_cases i <;> assumption

/-- info: 'Refine.Aggr.FixedKeyDigest.eq_of_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_obs

end Refine.Aggr.FixedKeyDigest

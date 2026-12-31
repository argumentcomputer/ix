import Ix.Cert.Whir.FixedHopV7FullSound
import Ix.Cert.Whir.V7BatchFraming

/-! # Full row comparison in the transparent fixed-hop verifier -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Ix.Cert.Whir.FixedHopV7Claims

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.Aggr.V7Child (Row SoleRow checkFns wordV byteV octet)
open Ix.Cert.Whir.FixedHopV7FullSound (W Val Calls)
open Ix.Cert.Whir.FixedHopV7FullSound

variable {s : Source F} {h h' : Heap F} {a b r : Val} {calls : Calls}

private def byteExpr (x : String) : Generic.Expr F := .call "UInt8::to_field" (some []) [.var x]

private def diff (x y : String) : Generic.Expr F := .binary .sub (byteExpr x) (byteExpr y)

/-- The eight subtractions and the zero pattern of the prepared library function. -/
private def eqBody : Generic.Expr F :=
  .letValue (.array [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
    .bind "a4", .bind "a5", .bind "a6", .bind "a7"]) (.var "a") <|
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
    .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "b") <|
  .matchValue (.array [diff "a0" "b0", diff "a1" "b1", diff "a2" "b2", diff "a3" "b3",
      diff "a4" "b4", diff "a5" "b5", diff "a6" "b6", diff "a7" "b7"])
    [(.array (List.replicate 8 (.literal 0)), .literal 1), (.wildcard, .literal 0)]

/-- Check the implementation of the one library primitive outside the
generated path lemmas. The source is the one used by the observation. -/
def checkEq (s : Source F) : Bool :=
  match s.program.sourceFunction? "UInt64::eq" with
  | none => false
  | some f => f.types.isEmpty && f.params.map Prod.fst == ["a","b"] && f.body == eqBody

private theorem eq_body (check : checkEq s = true)
    (run : ObsFn (W s) "UInt64::eq" [a, b] h r h' calls) :
    ObsExpr (W s) [] [("a", a), ("b", b)] eqBody h r h' calls := by
  unfold checkEq at check
  cases hf : s.program.sourceFunction? "UInt64::eq" with
  | none => simp [hf] at check
  | some f =>
    simp only [hf, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at check
    obtain ⟨⟨ht, hp⟩, hb⟩ := check
    have obs := ObsFn.function_inv (s := s) hf (by rw [hb]; simp [eqBody, diff, byteExpr, ControlLower.hasControl]) run
    rw [ht, hp, hb] at obs
    exact obs

private theorem byte_read {localEnv : Aiur.Environment F Nat} {name : String} {x : Val}
    (checked : checkFns s Decls.program = true)
    (lookup : localEnv.find? (·.1 == name) = some (name, x))
    (run : ObsExpr (W s) [] localEnv (byteExpr name) h r h' calls) :
    r = x ∧ h' = h := by
  obtain ⟨_, _, _, _, args, invoke, _⟩ := run.call_inv
  obtain ⟨_, _, _, _, _, rfl, arg, endArgs, _⟩ := args.cons_inv
  obtain ⟨rfl, rfl, _⟩ := endArgs.nil_inv
  obtain ⟨found, rfl, _⟩ := arg.var_inv
  rw [lookup] at found
  cases found
  obtain ⟨ret, same, _⟩ := Obs.«UInt8::to_field».obs checked invoke
  exact ⟨ret, same⟩

private theorem diff_zero {localEnv : Aiur.Environment F Nat} {x y : String}
    (checked : checkFns s Decls.program = true)
    (lx : localEnv.find? (·.1 == x) = some (x, a))
    (ly : localEnv.find? (·.1 == y) = some (y, b))
    (run : ObsExpr (W s) [] localEnv (diff x y) h (.field 0) h' calls) :
    a = b ∧ h' = h := by
  obtain ⟨_, _, _, _, _, left, right, op, _⟩ := run.binary_inv
  obtain ⟨ex, rfl⟩ := byte_read checked lx left
  obtain ⟨ey, rfl⟩ := byte_read checked ly right
  rw [ex, ey] at op
  refine ⟨?_, rfl⟩
  cases a <;> cases b <;> simp [evalBinOp, sub_eq_zero] at op ⊢
  exact op

private theorem binds {names : List String} {vs : List Val}
    {bs : Aiur.Environment F Nat}
    (matched : matchListWith ((W s).matchPattern [] h) (names.map Generic.Pattern.bind) vs =
       .ok (some bs)) : bs = names.zip vs := by
  induction names generalizing vs bs with
  | nil =>
    obtain ⟨_, rfl⟩ := matchListWith_nil_inv matched
    rfl
  | cons n ns ih =>
    obtain ⟨v, tail, left, right, rfl, hv, ht, rfl⟩ := matchListWith_cons_inv matched
    rw [matchPattern_bind_inv hv, ih ht]
    rfl

private theorem matched_zero {n : Nat} {vs : List Val} {bs : Aiur.Environment F Nat}
    (matched : matchListWith ((W s).matchPattern [] h)
      (List.replicate n (.literal 0)) vs = .ok (some bs)) :
    vs = List.replicate n (.field 0) := by
  induction n generalizing vs bs with
  | zero => exact (matchListWith_nil_inv matched).1
  | succ n ih =>
    obtain ⟨v, _, left, _, rfl, hv, ht, _⟩ := matchListWith_cons_inv matched
    rw [matchPattern_literal_any] at hv
    split at hv
    · rename_i eq
      rw [eq, ih ht]
      rfl
    · cases hv

private theorem let8 {localEnv : Aiur.Environment F Nat} {name : String}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {rest : Generic.Expr F}
    (lookup : localEnv.find? (·.1 == name) = some (name, a))
    (run : ObsExpr (W s) [] localEnv
      (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3,
        .bind n4, .bind n5, .bind n6, .bind n7]) (.var name) rest) h r h' calls) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 cs,
      a = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] ∧
      ObsExpr (W s) [] ([(n0,v0), (n1,v1), (n2,v2), (n3,v3),
        (n4,v4), (n5,v5), (n6,v6), (n7,v7)] ++ localEnv) rest h r h' cs := by
  obtain ⟨_, _, _, _, _, read, test, tail, _⟩ := run.letValue_inv
  obtain ⟨matchA, rfl, _⟩ := read.var_inv
  rw [lookup] at matchA
  cases matchA
  obtain ⟨vs, rfl, len, matched⟩ := matchPattern_array_inv test
  rw [binds (names := [n0,n1,n2,n3,n4,n5,n6,n7]) matched] at tail
  obtain _ | ⟨v0, vs⟩ := vs
  · cases len
  obtain _ | ⟨v1, vs⟩ := vs
  · cases len
  obtain _ | ⟨v2, vs⟩ := vs
  · cases len
  obtain _ | ⟨v3, vs⟩ := vs
  · cases len
  obtain _ | ⟨v4, vs⟩ := vs
  · cases len
  obtain _ | ⟨v5, vs⟩ := vs
  · cases len
  obtain _ | ⟨v6, vs⟩ := vs
  · cases len
  obtain _ | ⟨v7, vs⟩ := vs
  · cases len
  cases vs with
  | nil => exact ⟨_, _, _, _, _, _, _, _, _, rfl, tail⟩
  | cons => cases len

/-- A successful library equality call compares every coordinate. The
argument values may be arbitrary. Its success also preserves the heap. -/
theorem eq_word (checked : checkFns s Decls.program = true)
    (body : checkEq s = true) (run : ObsFn (W s) "UInt64::eq" [a, b] h (.field 1) h' calls) :
    a = b ∧ h' = h := by
  have ev := eq_body body run
  unfold eqBody at ev
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,_,rfl,rest⟩ := let8 (a := a) (by rfl) ev
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,_,rfl,comparison⟩ := let8 (a := b) (by rfl) rest
  obtain ⟨_, _, _, _, _, _, scrut, selected, branch, _⟩ := comparison.matchValue_inv
  rcases selectArm_cons_inv selected with ⟨matched, rfl⟩ | ⟨_, other⟩
  · obtain ⟨_, rfl, _⟩ := branch.literal_inv
    obtain ⟨_, args0, rfl⟩ := scrut.array_inv
    rw [matched_zero (matchPattern_array_tuple_inv matched)] at args0
    obtain ⟨_, _, _, _, _, split0, arg0, args1, _⟩ := args0.cons_inv
    cases split0
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a0) (b := b0) checked (by rfl) (by rfl) arg0
    obtain ⟨_, _, _, _, _, split1, arg1, args2, _⟩ := args1.cons_inv
    cases split1
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a1) (b := b1) checked (by rfl) (by rfl) arg1
    obtain ⟨_, _, _, _, _, split2, arg2, args3, _⟩ := args2.cons_inv
    cases split2
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a2) (b := b2) checked (by rfl) (by rfl) arg2
    obtain ⟨_, _, _, _, _, split3, arg3, args4, _⟩ := args3.cons_inv
    cases split3
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a3) (b := b3) checked (by rfl) (by rfl) arg3
    obtain ⟨_, _, _, _, _, split4, arg4, args5, _⟩ := args4.cons_inv
    cases split4
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a4) (b := b4) checked (by rfl) (by rfl) arg4
    obtain ⟨_, _, _, _, _, split5, arg5, args6, _⟩ := args5.cons_inv
    cases split5
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a5) (b := b5) checked (by rfl) (by rfl) arg5
    obtain ⟨_, _, _, _, _, split6, arg6, args7, _⟩ := args6.cons_inv
    cases split6
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a6) (b := b6) checked (by rfl) (by rfl) arg6
    obtain ⟨_, _, _, _, _, split7, arg7, args8, _⟩ := args7.cons_inv
    cases split7
    obtain ⟨rfl, rfl⟩ := diff_zero (a := a7) (b := b7) checked (by rfl) (by rfl) arg7
    exact ⟨rfl, args8.nil_inv.2.1⟩
  · obtain ⟨_, rfl⟩ := selectArm_wildcard_inv other
    exact (one_ne_zero (Value.field.inj branch.literal_inv.1)).elim


private theorem word_node :
    Obs.Names.«Lists::Node<[Field; 8]>» = Ix.Cert.Aggr.V7Child.wordNode := by decide +kernel

private theorem rows_node :
    Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» =
      Ix.Cert.Aggr.V7Child.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» := by decide +kernel

/-- Transfer the entire canonical row from the expected pointer to the
returned pointer. The final Nil is checked on both sides. -/
theorem same_limbs {xs : List F}
    (checked : checkFns s Decls.program = true) (body : checkEq s = true)
    (expected : Row h xs b)
    (run : ObsFn (W s) "BatchVerifierV7::assert_same_limbs" [a,b] h r h' calls) :
    Row h xs a ∧ h' = h ∧ r = .field 1 := by
  induction expected generalizing a r h' calls with
  | nil ld =>
    cases Obs.«BatchVerifierV7::assert_same_limbs».obs checked run with
    | Nil left _ ret same _ => rw [word_node] at left; exact ⟨.nil left, same, ret⟩
    | Cons _ _ _ _ _ _ _ _ _ right _ _ _ _ => rw [ld] at right; simp at right
  | cons ld _ ih =>
    cases Obs.«BatchVerifierV7::assert_same_limbs».obs checked run with
    | Nil _ right _ _ _ => rw [ld] at right; simp at right
    | Cons _ _ _ _ _ _ _ _ left right eq ok tail _ =>
      rw [word_node] at left right
      rw [ld] at right
      cases right
      rw [ok] at eq
      obtain ⟨identical, unchanged⟩ := eq_word checked body eq
      rw [identical] at left
      rw [unchanged] at tail
      obtain ⟨row, same, ret⟩ := ih tail
      exact ⟨.cons left row, same, ret⟩

/-- The fixed verifier's returned pointer contains precisely the one
expected row irrespective of aliasing or additional heap contents. -/
theorem same_claims {xs : List F} {v : Val}
    (checked : checkFns s Decls.program = true) (body : checkEq s = true)
    (single : SoleRow h b v) (expected : Row h xs v)
    (run : ObsFn (W s) "BatchVerifierV7::assert_same_claims" [a,b] h r h' calls) :
    h' = h ∧ r = .field 1 ∧ ∃ u, SoleRow h a u ∧ Row h xs u := by
  obtain ⟨t, start, stop⟩ := single
  cases Obs.«BatchVerifierV7::assert_same_claims».obs checked run with
  | Nil _ right _ _ _ => rw [start] at right; simp at right
  | Cons _ _ _ _ _ _ _ _ left right limbs _ tail _ =>
    rw [rows_node] at left right
    rw [start] at right
    cases right
    obtain ⟨row, unchanged, _⟩ := same_limbs checked body expected limbs
    rw [unchanged] at tail
    cases Obs.«BatchVerifierV7::assert_same_claims».obs checked tail with
    | Nil last _ ret same _ => rw [rows_node] at last; exact ⟨same, ret, _, ⟨_, left, last⟩, row⟩
    | Cons _ _ _ _ _ _ _ _ _ bad _ _ _ _ => rw [stop] at bad; simp at bad


private theorem extend_row {xs : List F} (more : Heap.Extends h h')
    (row : Row h xs a) : Row h' xs a := by
  induction row with
  | nil last => exact .nil (more.loadValue_eq last)
  | cons head _ tail => exact .cons (more.loadValue_eq head) tail

private theorem extend_single {v : Val} (more : Heap.Extends h h')
    (single : SoleRow h a v) : SoleRow h' a v := by
  obtain ⟨_, head, last⟩ := single
  exact ⟨_, more.loadValue_eq head, more.loadValue_eq last⟩

/-- On the actual guard path the expected pointer comes from the completed
claims decoder. Its representation survives flattening, hashing, packing,
batch decoding, the unary header check and the fixed verification. -/
theorem root_transfer {input hash : Val}
    (checked : checkFns s Decls.program = true) (body : checkEq s = true)
    (path : RootChecks s input h calls hash) :
    ∃ cidx clen bytes claims rest batch found h₁ h₂ h₈ h₉ c₁ c₂ c₉ c₁₀,
      ObsFn (W s) "StarkIO::read_byte_stream" [.field 2, cidx, clen] h bytes h₁ c₁ ∧
      ObsFn (W s) "BatchVerifierV7::read_claims" [bytes] h₁ (.tuple [claims, rest]) h₂ c₂ ∧
      loadValue h₂ rest = .ok (.construct Obs.Names.«Lists::Node<Field>» "Nil" []) ∧
      ObsFn (W s) "FixedIxvmKeyV7::verify_batch_fixed" [batch] h₈ found h₉ c₉ ∧
      Heap.Extends h₂ h₉ ∧
      ∃ h₁₀, ObsFn (W s) "BatchVerifierV7::assert_same_claims" [found, claims]
        h₉ (.field 1) h₁₀ c₁₀ ∧
      ∀ (v : Val) (xs : List F), SoleRow h₂ claims v → Row h₂ xs v →
        h₁₀ = h₉ ∧ ∃ u, SoleRow h₉ found u ∧ Row h₉ xs u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    read, parse, last, flatten, init, hashCall, pack, batchRead, _, count, fixed, _, same, _⟩ := path
  have more := flatten.heap_extends.trans (init.heap_extends.trans
    (hashCall.heap_extends.trans (pack.heap_extends.trans
      (batchRead.heap_extends.trans (count.heap_extends.trans fixed.heap_extends)))))
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read, parse, last, fixed,
    more, _, same, ?_⟩
  intro v xs single row
  obtain ⟨finish, _, returned⟩ := same_claims checked body (extend_single more single)
    (extend_row more row) same
  exact ⟨finish, returned⟩

open _root_.MultiStark.V7.FixedHopV7Full (programWithInnerVk rootEntry)
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Ix.Cert.Aggr.V7Child (checkRow checkRow_iff)
open Ix.Cert.IxVMBridge (aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

/-- Recover the comparison and packing declarations checked when the
source was specialized to this key. -/
theorem source_checked {innerVk : ByteArray} (ok : checkedSource innerVk = .ok s) :
    checkFns s Decls.program = true := by
  unfold checkedSource at ok
  cases hp : programWithInnerVk innerVk with
  | error e => simp [hp, bind, Except.bind] at ok
  | ok p =>
    cases hd : Modules.prepareWithKey ZMod.val p [rootEntry] with
    | error e => simp [hp, hd, bind, Except.bind] at ok
    | ok result =>
      cases test : checkFns result.environment.source Decls.program <;>
        simp [hp, hd, test, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at ok
      exact ok ▸ test

/-- The full aggregate wire, the observed digest, and the comparison
made by this invocation of the fixed verifier. The remaining input
correspondence is required only at the decoder's own post-state. A
successful check there suffices for the verifier's returned list,
including the complete entry and both sixteen-word commitments.
The fixed table and proof verification semantics remain separate. -/
theorem root_aggregate {vk env allowed statement narrow innerVk d : ByteArray} {idx : Nat}
    {hdr : WhirEnvelopeHeaderV2} {outer : Array Goldilocks}
    (prepared : checkedSource innerVk = .ok s) (body : checkEq s = true)
    (hn : v7Backend.hop25NarrowClaimsBytes 1 (aggrClaimsBytes allowed idx statement) = .ok narrow)
    (ok : v7Backend.verifyWhirV2Envelope vk narrow env = .ok hdr)
    (row : decodeClaims narrow = some #[outer])
    (run : ObsFn (W s) rootEntry [payload outer] [] (.tuple []) h' calls)
    (observed : recorded calls d = true) :
    ∃ claim, decodeClaims (aggrClaimsBytes allowed idx statement) = some #[claim] ∧
      claim.size = 34 ∧
      claim.toList.map baseToFp =
        aggrClaimFp idx (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 #[outer] ∧ d = v7ClaimDigest64 #[claim] ∧
      RootChecks s (payload outer) [] calls (digest64 d) ∧
      ∃ cidx clen bytes claims rest batch found h₁ h₂ h₈ h₉ h₁₀ c₁ c₂ c₉ c₁₀,
        ObsFn (W s) "StarkIO::read_byte_stream" [.field 2, cidx, clen] [] bytes h₁ c₁ ∧
        ObsFn (W s) "BatchVerifierV7::read_claims" [bytes] h₁ (.tuple [claims, rest]) h₂ c₂ ∧
        loadValue h₂ rest = .ok (.construct Obs.Names.«Lists::Node<Field>» "Nil" []) ∧
        ObsFn (W s) "FixedIxvmKeyV7::verify_batch_fixed" [batch] h₈ found h₉ c₉ ∧
        ObsFn (W s) "BatchVerifierV7::assert_same_claims" [found, claims] h₉ (.field 1) h₁₀ c₁₀ ∧
        Heap.Extends h₂ h₉ ∧
        ∀ v, SoleRow h₂ claims v → checkRow h₂ (claim.toList.map baseToFp) v = true →
          h₁₀ = h₉ ∧ ∃ u, SoleRow h₉ found u ∧ Row h₉
            (aggrClaimFp idx (packDigest (Address.b2m16 allowed))
              (packDigest (Address.b2m16 statement))) u := by
  obtain ⟨claim, decoded, layout, header, path, digest⟩ := root_wire prepared hn ok row run observed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read, parsed, last, fixed, more,
    _, same, transfer⟩ := root_transfer (source_checked prepared) body path
  refine ⟨claim, decoded, by simpa [aggrClaimFp] using congrArg List.length layout,
    layout, header, digest, path, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    read, parsed, last, fixed, same, more, ?_⟩
  intro v one words
  rw [← layout]
  exact transfer v _ one (checkRow_iff.mp words)

/-- info: 'Ix.Cert.Whir.FixedHopV7Claims.eq_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_word

/-- info: 'Ix.Cert.Whir.FixedHopV7Claims.same_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_limbs

/-- info: 'Ix.Cert.Whir.FixedHopV7Claims.same_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_claims

/-- info: 'Ix.Cert.Whir.FixedHopV7Claims.root_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root_transfer

/-- info: 'Ix.Cert.Whir.FixedHopV7Claims.source_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_checked

/-- info: 'Ix.Cert.Whir.FixedHopV7Claims.root_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root_aggregate

end Ix.Cert.Whir.FixedHopV7Claims

-- Check the extra library declaration on the shipped template as well as
-- on the actual source passed to the theorems.
open _root_.MultiStark.V7.FixedHopV7Full (rootEntry withLibraries templateSource) in
run_cmd do
  let (prepared, _) ← Lean.ofExcept (MultiStarkSource.Elab.prepareProgram
    (MultiStark.V7.stripUnusedU8Tables (withLibraries templateSource)) rootEntry)
  unless Ix.Cert.Whir.FixedHopV7Claims.checkEq prepared do
    throwError "prepared UInt64::eq declaration mismatch"

import IxCCAiur.BigNatGlMulProof
import IxCCAiur.WorldCheck
import IxCCAiur.FieldLowerProof

/-! # Standalone canonical eight-byte conversion in the native Goldilocks library

Directly checks and specifies the native Goldilocks byte conversion helpers
(`UInt8::{to_field, from_fields, range_pair}`, `UInt64::{from_bytes, to_bytes}`,
`Fields::is_zero`, and `Goldilocks::{gl_val, gl_lt_p, gl_from_bytes, gl_to_bytes}`)
against `Aiur.Generic.Source` without importing `MultiStarkSource` or `IxVM_A`.

Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.NativeGlBytes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.MultiStarkRefinement (glValModel glLtPModel leBytes8Nat gl_to_bytes_spec
  glValModel_eq_natCast glLtPModel_eq_one_iff)
open BigNatGlMul (byteWord)
open CompressionIntrinsicsProof (GLF)

/-- Eight byte-checked coordinates with a unique natural representative strictly below the prime. -/
def CanonicalWord (v : GLF) (out : SourceValue GLF) : Prop :=
  ∃ bs : Fin 8 → UInt8, out = byteWord bs ∧ leBytes8Nat bs = v.val ∧ glLtPModel bs = 1 ∧ glValModel bs = v

/-! ## Expected Elaborated Bodies -/

private abbrev tf (i : Nat) : Aiur.Generic.Expr GLF :=
  .call "UInt8::to_field" (some []) [.index (.var "x") i]

def u8ToFieldBody : Aiur.Generic.Expr GLF := .var "byte"

def u8FromFieldsBody : Aiur.Generic.Expr GLF :=
  .letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
    (.tuple [.var "a", .var "b"])

def u64FromBytesBody : Aiur.Generic.Expr GLF := .var "bytes"

def u64ToBytesBody : Aiur.Generic.Expr GLF := .var "word"

def nativeGlValBody : Aiur.Generic.Expr GLF :=
  .binary .add
    (.binary .add
      (.binary .add
        (.binary .add
          (.binary .add
            (.binary .add
              (.binary .add
                (tf 0)
                (.binary .mul (.literal (256 : GLF)) (tf 1)))
              (.binary .mul (.literal (65536 : GLF)) (tf 2)))
            (.binary .mul (.literal (16777216 : GLF)) (tf 3)))
          (.binary .mul (.literal (4294967296 : GLF)) (tf 4)))
        (.binary .mul (.literal (1099511627776 : GLF)) (tf 5)))
      (.binary .mul (.literal (281474976710656 : GLF)) (tf 6)))
    (.binary .mul (.literal (72057594037927936 : GLF)) (tf 7))

def nativeGlLtPBody : Aiur.Generic.Expr GLF :=
  .letValue (.bind "hi_max")
    (.call "Fields::is_zero" (some [])
      [.binary .sub
        (.binary .add (.binary .add (.binary .add (tf 4) (tf 5)) (tf 6)) (tf 7))
        (.literal (1020 : GLF))]) <|
  .letValue (.bind "lo_zero")
    (.call "Fields::is_zero" (some [])
      [.binary .add (.binary .add (.binary .add (tf 0) (tf 1)) (tf 2)) (tf 3)]) <|
  .binary .sub (.literal (1 : GLF))
    (.binary .mul (.var "hi_max") (.binary .sub (.literal (1 : GLF)) (.var "lo_zero")))

def nativeGlFromBytesBody : Aiur.Generic.Expr GLF :=
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.call "Goldilocks::gl_lt_p" (some []) [.var "x"], .literal (1 : GLF)]) <|
  .call "Goldilocks::gl_val" (some []) [.var "x"]

def nativeGlToBytesBody : Aiur.Generic.Expr GLF :=
  .letValue (.bind "b") (.hint (.array .field 8) (.var "v") "bytes_le") <|
  .letValue (.tuple [.bind "c0", .bind "c1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 0, .index (.var "b") 1]) <|
  .letValue (.tuple [.bind "c2", .bind "c3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 2, .index (.var "b") 3]) <|
  .letValue (.tuple [.bind "c4", .bind "c5"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 4, .index (.var "b") 5]) <|
  .letValue (.tuple [.bind "c6", .bind "c7"])
    (.call "UInt8::from_fields" (some []) [.index (.var "b") 6, .index (.var "b") 7]) <|
  .letValue (.bind "r")
    (.array [.var "c0", .var "c1", .var "c2", .var "c3",
             .var "c4", .var "c5", .var "c6", .var "c7"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.call "Goldilocks::gl_val" (some []) [.var "r"], .var "v"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.call "Goldilocks::gl_lt_p" (some []) [.var "r"], .literal (1 : GLF)]) <|
  .var "r"

/-! ## World Predicate and Decidable Checker -/

structure NativeGlBytesWorld (world : World GLF) : Prop where
  u8Maps : Gadgets.U8MapSpec world
  fieldsIsZero : FieldLowerProof.FieldsIsZeroSpec world
  u8_to_field : Gadgets.WorldHasFn world "UInt8::to_field" ["byte"] u8ToFieldBody
  u8_from_fields : Gadgets.WorldHasFn world "UInt8::from_fields" ["a", "b"] u8FromFieldsBody
  u64_from_bytes : Gadgets.WorldHasFn world "UInt64::from_bytes" ["bytes"] u64FromBytesBody
  u64_to_bytes : Gadgets.WorldHasFn world "UInt64::to_bytes" ["word"] u64ToBytesBody
  gl_val : Gadgets.WorldHasFn world "Goldilocks::gl_val" ["x"] nativeGlValBody
  gl_lt_p : Gadgets.WorldHasFn world "Goldilocks::gl_lt_p" ["x"] nativeGlLtPBody
  gl_from_bytes : Gadgets.WorldHasFn world "Goldilocks::gl_from_bytes" ["x"] nativeGlFromBytesBody
  gl_to_bytes : Gadgets.WorldHasFn world "Goldilocks::gl_to_bytes" ["v"] nativeGlToBytesBody

private def checkFnBody (s : Generic.Source GLF) (name : String) (params : List String)
    (body : Aiur.Generic.Expr GLF) : Bool :=
  match s.program.findFunction? name with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == params) && (f.body == body)
  | none => false

/-- Standalone decidable check verifying the static `UInt8` tables, `Fields::is_zero`,
and all eight native Goldilocks/UInt64/UInt8 byte-conversion functions directly on `s`. -/
def checkNativeGlBytes (s : Generic.Source GLF) : Bool :=
  World.checkTables s &&
  FieldLower.checkFieldsIsZero s &&
  checkFnBody s "UInt8::to_field" ["byte"] u8ToFieldBody &&
  checkFnBody s "UInt8::from_fields" ["a", "b"] u8FromFieldsBody &&
  checkFnBody s "UInt64::from_bytes" ["bytes"] u64FromBytesBody &&
  checkFnBody s "UInt64::to_bytes" ["word"] u64ToBytesBody &&
  checkFnBody s "Goldilocks::gl_val" ["x"] nativeGlValBody &&
  checkFnBody s "Goldilocks::gl_lt_p" ["x"] nativeGlLtPBody &&
  checkFnBody s "Goldilocks::gl_from_bytes" ["x"] nativeGlFromBytesBody &&
  checkFnBody s "Goldilocks::gl_to_bytes" ["v"] nativeGlToBytesBody

private theorem worldHasFn_of_checkFnBody {s : Generic.Source GLF} {name : String}
    {params : List String} {body : Aiur.Generic.Expr GLF}
    (hnd : name.toList.head? ≠ some '$')
    (h : checkFnBody s name params body = true) :
    Gadgets.WorldHasFn s.world name params body := by
  unfold checkFnBody at h
  apply World.worldHasFn_of_check s hnd
  cases hf : s.program.findFunction? name with
  | none => simp [hf] at h
  | some f => simpa [hf] using h

theorem nativeGlBytesWorld_of_check {s : Generic.Source GLF}
    (h : checkNativeGlBytes s = true) : NativeGlBytesWorld s.world := by
  simp only [checkNativeGlBytes, Bool.and_eq_true, and_assoc] at h
  obtain ⟨htbl, hiz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact {
    u8Maps := Gadgets.u8MapSpec_of_source s (World.u8TablesMatch_of_check htbl)
    fieldsIsZero := FieldLowerProof.fieldsIsZeroSpec_of_check hiz
    u8_to_field := worldHasFn_of_checkFnBody (by decide) h1
    u8_from_fields := worldHasFn_of_checkFnBody (by decide) h2
    u64_from_bytes := worldHasFn_of_checkFnBody (by decide) h3
    u64_to_bytes := worldHasFn_of_checkFnBody (by decide) h4
    gl_val := worldHasFn_of_checkFnBody (by decide) h5
    gl_lt_p := worldHasFn_of_checkFnBody (by decide) h6
    gl_from_bytes := worldHasFn_of_checkFnBody (by decide) h7
    gl_to_bytes := worldHasFn_of_checkFnBody (by decide) h8
  }

/-! ## Operational Contracts -/

private theorem u8ToField_eval {world : World GLF} (w : NativeGlBytesWorld world)
    {v out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "UInt8::to_field" [v] h out h') : out = v ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.u8_to_field rfl ev
  obtain ⟨hl, rfl⟩ := Gadgets.evalExpr_var_inv body
  simp at hl
  exact ⟨hl.symm, rfl⟩

private theorem u8FromFields_eval {world : World GLF} (w : NativeGlBytesWorld world)
    {x y out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "UInt8::from_fields" [x, y] h out h') :
    ∃ a b : UInt8, x = .field (a.toNat : GLF) ∧ y = .field (b.toNat : GLF) ∧
      out = .tuple [.field (a.toNat : GLF), .field (b.toNat : GLF)] ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.u8_from_fields rfl ev
  obtain ⟨_, _, erp, etup⟩ := Gadgets.evalExpr_let_wildcard_inv body
  obtain ⟨_, _, _, _, ea, eb, hcall⟩ := Gadgets.evalExpr_call2_inv erp
  obtain ⟨hla, rfl⟩ := Gadgets.evalExpr_var_inv ea
  obtain ⟨hlb, rfl⟩ := Gadgets.evalExpr_var_inv eb
  simp at hla hlb; subst hla hlb
  obtain ⟨_, rfl, a, b, ha, hb, rfl, rfl⟩ := w.u8Maps.range_pair _ _ _ _ _ hcall
  obtain ⟨_, _, _, ea2, eb2, rfl⟩ := Gadgets.evalExpr_tuple2_inv etup
  obtain ⟨hla2, rfl⟩ := Gadgets.evalExpr_var_inv ea2
  obtain ⟨hlb2, rfl⟩ := Gadgets.evalExpr_var_inv eb2
  simp at hla2 hlb2; subst hla2 hlb2
  have ha' : (UInt8.ofNat a).toNat = a := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha]
  have hb' : (UInt8.ofNat b).toNat = b := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  exact ⟨UInt8.ofNat a, UInt8.ofNat b, by rw [ha'], by rw [hb'], by rw [ha', hb'], rfl⟩

theorem wordFromBytes {world : World GLF} (w : NativeGlBytesWorld world)
    {bs out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "UInt64::from_bytes" [bs] h out h') : out = bs ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.u64_from_bytes rfl ev
  obtain ⟨hl, rfl⟩ := Gadgets.evalExpr_var_inv body
  simp at hl
  exact ⟨hl.symm, rfl⟩

theorem wordToBytes {world : World GLF} (w : NativeGlBytesWorld world)
    {word out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "UInt64::to_bytes" [word] h out h') : out = word ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.u64_to_bytes rfl ev
  obtain ⟨hl, rfl⟩ := Gadgets.evalExpr_var_inv body
  simp at hl
  exact ⟨hl.symm, rfl⟩

private theorem eval_tf_idx {world : World GLF} (w : NativeGlBytesWorld world)
    {bs : Fin 8 → UInt8} {i : Fin 8} {r : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalExpr world [] [("x", byteWord bs)] (tf i.val) h r h') :
    r = .field ((bs i).toNat : GLF) ∧ h' = h := by
  obtain ⟨vidx, _, eidx, hcall⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨vx, ex, hget⟩ := Gadgets.evalExpr_index_inv eidx
  obtain ⟨hlx, rfl⟩ := Gadgets.evalExpr_var_inv ex
  simp at hlx; subst hlx
  obtain ⟨rfl, rfl⟩ := u8ToField_eval w hcall
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 1 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 2 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 3 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 4 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 5 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 6 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 7 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | _ + 8 => omega

private theorem eval_mul_tf {world : World GLF} (w : NativeGlBytesWorld world)
    {bs : Fin 8 → UInt8} {c : GLF} {i : Fin 8} {r : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalExpr world [] [("x", byteWord bs)] (.binary .mul (.literal c) (tf i.val)) h r h') :
    r = .field (c * ((bs i).toNat : GLF)) ∧ h' = h := by
  obtain ⟨_, _, _, el, et, hop⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv el
  obtain ⟨rfl, rfl⟩ := eval_tf_idx w (i := i) et
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

theorem glVal_of_world {world : World GLF} (w : NativeGlBytesWorld world)
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_val" [byteWord bs] h out h') :
    out = .field (glValModel bs) ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.gl_val rfl ev
  obtain ⟨_, _, _, e6, t7, hop7⟩ := Gadgets.evalExpr_binary_inv body
  obtain ⟨_, _, _, e5, t6, hop6⟩ := Gadgets.evalExpr_binary_inv e6
  obtain ⟨_, _, _, e4, t5, hop5⟩ := Gadgets.evalExpr_binary_inv e5
  obtain ⟨_, _, _, e3, t4, hop4⟩ := Gadgets.evalExpr_binary_inv e4
  obtain ⟨_, _, _, e2, t3, hop3⟩ := Gadgets.evalExpr_binary_inv e3
  obtain ⟨_, _, _, e1, t2, hop2⟩ := Gadgets.evalExpr_binary_inv e2
  obtain ⟨_, _, _, t0, t1, hop1⟩ := Gadgets.evalExpr_binary_inv e1
  obtain ⟨rfl, rfl⟩ := eval_tf_idx w (i := 0) t0
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 1) t1
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 2) t2
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 3) t3
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 4) t4
  simp only [evalBinOp, Except.ok.injEq] at hop4; subst hop4
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 5) t5
  simp only [evalBinOp, Except.ok.injEq] at hop5; subst hop5
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 6) t6
  simp only [evalBinOp, Except.ok.injEq] at hop6; subst hop6
  obtain ⟨rfl, rfl⟩ := eval_mul_tf w (i := 7) t7
  simp only [evalBinOp, Except.ok.injEq] at hop7; subst hop7
  exact ⟨rfl, rfl⟩

private theorem eval_tf_idx_env {world : World GLF} (w : NativeGlBytesWorld world)
    {env : Environment GLF Nat} {bs : Fin 8 → UInt8}
    (hx : env.find? (·.1 == "x") = some ("x", byteWord bs))
    {i : Fin 8} {r : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (tf i.val) h r h') :
    r = .field ((bs i).toNat : GLF) ∧ h' = h := by
  obtain ⟨vidx, _, eidx, hcall⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨vx, ex, hget⟩ := Gadgets.evalExpr_index_inv eidx
  obtain ⟨hlx, rfl⟩ := Gadgets.evalExpr_var_inv ex
  rw [hx] at hlx
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hlx; subst hlx
  obtain ⟨rfl, rfl⟩ := u8ToField_eval w hcall
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 1 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 2 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 3 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 4 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 5 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 6 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | 7 => simp [byteWord, projectValue] at hget; exact ⟨hget.symm, rfl⟩
  | _ + 8 => omega

theorem glLtP_of_world {world : World GLF} (w : NativeGlBytesWorld world)
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_lt_p" [byteWord bs] h out h') :
    out = .field (glLtPModel bs) ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.gl_lt_p rfl ev
  obtain ⟨vhi, _, ehi, body1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨_, _, esub, hiz1⟩ := Gadgets.evalExpr_call1_inv ehi
  obtain ⟨_, _, _, esumHi, e1020, hsubOp⟩ := Gadgets.evalExpr_binary_inv esub
  obtain ⟨_, _, _, esum6, et7, hadd7⟩ := Gadgets.evalExpr_binary_inv esumHi
  obtain ⟨_, _, _, esum5, et6, hadd6⟩ := Gadgets.evalExpr_binary_inv esum6
  obtain ⟨_, _, _, et4, et5, hadd5⟩ := Gadgets.evalExpr_binary_inv esum5
  obtain ⟨rfl, rfl⟩ := eval_tf_idx w (i := 4) et4
  obtain ⟨rfl, rfl⟩ := eval_tf_idx w (i := 5) et5
  simp only [evalBinOp, Except.ok.injEq] at hadd5; subst hadd5
  obtain ⟨rfl, rfl⟩ := eval_tf_idx w (i := 6) et6
  simp only [evalBinOp, Except.ok.injEq] at hadd6; subst hadd6
  obtain ⟨rfl, rfl⟩ := eval_tf_idx w (i := 7) et7
  simp only [evalBinOp, Except.ok.injEq] at hadd7; subst hadd7
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1020
  simp only [evalBinOp, Except.ok.injEq] at hsubOp; subst hsubOp
  obtain ⟨xhi, hxhi, hvhi, hh1⟩ := w.fieldsIsZero.1 _ _ _ _ hiz1
  have hxhi' : xhi = _ := (Value.field.inj hxhi).symm
  rw [hvhi, hxhi'] at body1; rw [hh1] at body1
  obtain ⟨vlo, _, elo, body2⟩ := Gadgets.evalExpr_let_bind_inv body1
  obtain ⟨_, _, esumLo, hiz2⟩ := Gadgets.evalExpr_call1_inv elo
  obtain ⟨_, _, _, esum2, et3, hadd3⟩ := Gadgets.evalExpr_binary_inv esumLo
  obtain ⟨_, _, _, esum1, et2, hadd2⟩ := Gadgets.evalExpr_binary_inv esum2
  obtain ⟨_, _, _, et0, et1, hadd1⟩ := Gadgets.evalExpr_binary_inv esum1
  obtain ⟨rfl, rfl⟩ := eval_tf_idx_env w (bs := bs) (by simp) (i := 0) et0
  obtain ⟨rfl, rfl⟩ := eval_tf_idx_env w (bs := bs) (by simp) (i := 1) et1
  simp only [evalBinOp, Except.ok.injEq] at hadd1; subst hadd1
  obtain ⟨rfl, rfl⟩ := eval_tf_idx_env w (bs := bs) (by simp) (i := 2) et2
  simp only [evalBinOp, Except.ok.injEq] at hadd2; subst hadd2
  obtain ⟨rfl, rfl⟩ := eval_tf_idx_env w (bs := bs) (by simp) (i := 3) et3
  simp only [evalBinOp, Except.ok.injEq] at hadd3; subst hadd3
  obtain ⟨xlo, hxlo, hvlo, hh2⟩ := w.fieldsIsZero.1 _ _ _ _ hiz2
  have hxlo' : xlo = _ := (Value.field.inj hxlo).symm
  rw [hvlo, hxlo'] at body2; rw [hh2] at body2
  obtain ⟨_, _, _, eone1, emul, hfinSub⟩ := Gadgets.evalExpr_binary_inv body2
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eone1
  obtain ⟨_, _, _, erhi, eroneSub, hmulOp⟩ := Gadgets.evalExpr_binary_inv emul
  obtain ⟨hlhi, rfl⟩ := Gadgets.evalExpr_var_inv erhi
  simp at hlhi; subst hlhi
  obtain ⟨_, _, _, eone2, erlo, honeSub⟩ := Gadgets.evalExpr_binary_inv eroneSub
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eone2
  obtain ⟨hllo, rfl⟩ := Gadgets.evalExpr_var_inv erlo
  simp at hllo; subst hllo
  simp only [evalBinOp, Except.ok.injEq] at honeSub; subst honeSub
  simp only [evalBinOp, Except.ok.injEq] at hmulOp; subst hmulOp
  simp only [evalBinOp, Except.ok.injEq] at hfinSub; subst hfinSub
  exact ⟨rfl, rfl⟩

theorem canonical_of_guard {world : World GLF} (w : NativeGlBytesWorld world)
    (bs : Fin 8 → UInt8) {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_lt_p" [byteWord bs] h (.field 1) h') :
    leBytes8Nat bs < StarkWire.glPrime ∧ h' = h := by
  obtain ⟨heq, rfl⟩ := glLtP_of_world w bs ev
  have h1 : glLtPModel bs = 1 := (Value.field.inj heq).symm
  exact ⟨(glLtPModel_eq_one_iff bs).mp h1, rfl⟩

theorem out_of_range_excludes_fast {world : World GLF} (w : NativeGlBytesWorld world)
    (bs : Fin 8 → UInt8) (outside : StarkWire.glPrime ≤ leBytes8Nat bs) {h h' : Heap GLF} :
    ¬EvalFn world "Goldilocks::gl_lt_p" [byteWord bs] h (.field 1) h' :=
  fun ev => (Nat.not_lt_of_ge outside) (canonical_of_guard w bs ev).1

theorem fromBytes_of_world {world : World GLF} (w : NativeGlBytesWorld world)
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_from_bytes" [byteWord bs] h out h') :
    glLtPModel bs = 1 ∧ out = .field (glValModel bs) ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.gl_from_bytes rfl ev
  obtain ⟨_, _, eass, evalCall⟩ := Gadgets.evalExpr_let_wildcard_inv body
  obtain ⟨_, _, _, eltExpr, e1, heq, _⟩ := Gadgets.evalExpr_assertEq_inv eass
  obtain ⟨_, _, ex1, hltCall⟩ := Gadgets.evalExpr_call1_inv eltExpr
  obtain ⟨hlx1, rfl⟩ := Gadgets.evalExpr_var_inv ex1
  simp at hlx1; subst hlx1
  obtain ⟨rfl, rfl⟩ := glLtP_of_world w bs hltCall
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
  have hlt1 : glLtPModel bs = 1 := Value.field.inj heq
  obtain ⟨_, _, ex2, hvalCall⟩ := Gadgets.evalExpr_call1_inv evalCall
  obtain ⟨hlx2, rfl⟩ := Gadgets.evalExpr_var_inv ex2
  simp at hlx2; subst hlx2
  obtain ⟨rfl, rfl⟩ := glVal_of_world w bs hvalCall
  exact ⟨hlt1, rfl, rfl⟩

theorem fromBytes_of_check {s : Generic.Source GLF} (hchk : checkNativeGlBytes s = true)
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn s.world "Goldilocks::gl_from_bytes" [byteWord bs] h out h') :
    glLtPModel bs = 1 ∧ out = .field (glValModel bs) ∧ h' = h :=
  fromBytes_of_world (nativeGlBytesWorld_of_check hchk) bs ev

private theorem eval_hint_pair {world : World GLF} (w : NativeGlBytesWorld world)
    {env : Environment GLF Nat}
    {i j : Nat} {r : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalExpr world [] env
      (.call "UInt8::from_fields" (some []) [.index (.var "b") i, .index (.var "b") j]) h r h') :
    ∃ a b : UInt8, r = .tuple [.field (a.toNat : GLF), .field (b.toNat : GLF)] ∧ h' = h := by
  obtain ⟨_, _, _, _, ei, ej, hcall⟩ := Gadgets.evalExpr_call2_inv ev
  obtain ⟨_, eb1, _⟩ := Gadgets.evalExpr_index_inv ei
  obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv eb1
  obtain ⟨_, eb2, _⟩ := Gadgets.evalExpr_index_inv ej
  obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv eb2
  obtain ⟨a, b, _, _, rfl, rfl⟩ := u8FromFields_eval w hcall
  exact ⟨a, b, rfl, rfl⟩

theorem toBytes_of_world {world : World GLF} (w : NativeGlBytesWorld world)
    {v : GLF} {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_to_bytes" [.field v] h out h') :
    CanonicalWord v out ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv w.gl_to_bytes rfl ev
  obtain ⟨vb, _, ehint, b1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨_, evv⟩ := Gadgets.evalExpr_hint_inv ehint
  obtain ⟨hlv, rfl⟩ := Gadgets.evalExpr_var_inv evv
  simp at hlv; subst hlv
  obtain ⟨c0, c1, _, ep01, b2⟩ := Gadgets.evalExpr_let_tuple2_inv b1
  obtain ⟨a0, a1, he01, rfl⟩ := eval_hint_pair w ep01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he01
  obtain ⟨rfl, rfl⟩ := he01
  obtain ⟨c2, c3, _, ep23, b3⟩ := Gadgets.evalExpr_let_tuple2_inv b2
  obtain ⟨a2, a3, he23, rfl⟩ := eval_hint_pair w ep23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he23
  obtain ⟨rfl, rfl⟩ := he23
  obtain ⟨c4, c5, _, ep45, b4⟩ := Gadgets.evalExpr_let_tuple2_inv b3
  obtain ⟨a4, a5, he45, rfl⟩ := eval_hint_pair w ep45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he45
  obtain ⟨rfl, rfl⟩ := he45
  obtain ⟨c6, c7, _, ep67, b5⟩ := Gadgets.evalExpr_let_tuple2_inv b4
  obtain ⟨a6, a7, he67, rfl⟩ := eval_hint_pair w ep67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he67
  obtain ⟨rfl, rfl⟩ := he67
  obtain ⟨vr, _, earr, b6⟩ := Gadgets.evalExpr_let_bind_inv b5
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, e6, e7, hvr⟩ :=
    Gadgets.evalExpr_array8_inv earr
  subst hvr
  obtain ⟨h0, rfl⟩ := Gadgets.evalExpr_var_inv e0; simp at h0; subst h0
  obtain ⟨h1, rfl⟩ := Gadgets.evalExpr_var_inv e1; simp at h1; subst h1
  obtain ⟨h2, rfl⟩ := Gadgets.evalExpr_var_inv e2; simp at h2; subst h2
  obtain ⟨h3, rfl⟩ := Gadgets.evalExpr_var_inv e3; simp at h3; subst h3
  obtain ⟨h4, rfl⟩ := Gadgets.evalExpr_var_inv e4; simp at h4; subst h4
  obtain ⟨h5, rfl⟩ := Gadgets.evalExpr_var_inv e5; simp at h5; subst h5
  obtain ⟨h6, rfl⟩ := Gadgets.evalExpr_var_inv e6; simp at h6; subst h6
  obtain ⟨h7, rfl⟩ := Gadgets.evalExpr_var_inv e7; simp at h7; subst h7
  let bs : Fin 8 → UInt8 := ![a0, a1, a2, a3, a4, a5, a6, a7]
  have hbw : (.tuple [.field (a0.toNat : GLF), .field (a1.toNat : GLF),
      .field (a2.toNat : GLF), .field (a3.toNat : GLF),
      .field (a4.toNat : GLF), .field (a5.toNat : GLF),
      .field (a6.toNat : GLF), .field (a7.toNat : GLF)] : SourceValue GLF) = byteWord bs := rfl
  obtain ⟨_, _, eass1, b7⟩ := Gadgets.evalExpr_let_wildcard_inv b6
  obtain ⟨_, _, _, egvExpr, evRef, hvalEq, _⟩ := Gadgets.evalExpr_assertEq_inv eass1
  obtain ⟨_, _, er1, hgvCall⟩ := Gadgets.evalExpr_call1_inv egvExpr
  obtain ⟨hr1, rfl⟩ := Gadgets.evalExpr_var_inv er1; simp at hr1; subst hr1
  rw [hbw] at hgvCall
  obtain ⟨rfl, rfl⟩ := glVal_of_world w bs hgvCall
  obtain ⟨hvRef, rfl⟩ := Gadgets.evalExpr_var_inv evRef; simp at hvRef; subst hvRef
  have hval : glValModel bs = v := Value.field.inj hvalEq
  obtain ⟨_, _, eass2, b8⟩ := Gadgets.evalExpr_let_wildcard_inv b7
  obtain ⟨_, _, _, eltExpr, eone, hltEq, _⟩ := Gadgets.evalExpr_assertEq_inv eass2
  obtain ⟨_, _, er2, hltCall⟩ := Gadgets.evalExpr_call1_inv eltExpr
  obtain ⟨hr2, rfl⟩ := Gadgets.evalExpr_var_inv er2; simp at hr2; subst hr2
  rw [hbw] at hltCall
  obtain ⟨rfl, rfl⟩ := glLtP_of_world w bs hltCall
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eone
  have hlt : glLtPModel bs = 1 := Value.field.inj hltEq
  obtain ⟨hrFin, rfl⟩ := Gadgets.evalExpr_var_inv b8; simp at hrFin; subst hrFin
  exact ⟨⟨bs, hbw, (gl_to_bytes_spec hval hlt).1, hlt, hval⟩, rfl⟩

theorem toBytes_of_check {s : Generic.Source GLF} (hchk : checkNativeGlBytes s = true)
    {v : GLF} {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn s.world "Goldilocks::gl_to_bytes" [.field v] h out h') :
    CanonicalWord v out ∧ h' = h :=
  toBytes_of_world (nativeGlBytesWorld_of_check hchk) ev

/-- The canonical branch's actual conversion calls and native `.binary .mul` jointly
return a canonical limb representation of the Lean operation for full-width inputs. -/
theorem canonical_branch {world : World GLF} (w : NativeGlBytesWorld world)
    (kernel : KernelPrimSpec.KernelPrimContracts world) (x y : Fin 8 → UInt8)
    {locals : Environment GLF Nat} {a b product bytes word out : SourceValue GLF}
    {h ha hb hm hbytes hw h' : Heap GLF}
    (convA : EvalFn world "Goldilocks::gl_from_bytes" [byteWord x] h a ha)
    (convB : EvalFn world "Goldilocks::gl_from_bytes" [byteWord y] ha b hb)
    (lookA : locals.find? (·.1 == "a") = some ("a", a))
    (lookB : locals.find? (·.1 == "b") = some ("b", b))
    (mul : EvalExpr world [] locals (.binary .mul (.var "a") (.var "b")) hb product hm)
    (toBytes : EvalFn world "Goldilocks::gl_to_bytes" [product] hm bytes hbytes)
    (toWord : EvalFn world "UInt64::from_bytes" [bytes] hbytes word hw)
    (toLimbs : EvalFn world "KernelPrim::klimbs_of_u64" [word] hw out h') :
    Heap.Extends h h' ∧ leBytes8Nat x < StarkWire.glPrime ∧ leBytes8Nat y < StarkWire.glPrime ∧
      KernelPrimSpec.RepLimbsC h' (StarkWire.glMul (leBytes8Nat x) (leBytes8Nat y)) out := by
  obtain ⟨cx, rfl, rfl⟩ := fromBytes_of_world w x convA
  obtain ⟨cy, rfl, rfl⟩ := fromBytes_of_world w y convB
  obtain ⟨_, _, _, left, right, productEq⟩ := Gadgets.evalExpr_binary_inv mul
  obtain ⟨foundA, rfl⟩ := Gadgets.evalExpr_var_inv left
  obtain ⟨foundB, rfl⟩ := Gadgets.evalExpr_var_inv right
  rw [lookA] at foundA
  rw [lookB] at foundB
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at foundA foundB
  subst foundA foundB
  simp only [evalBinOp, Except.ok.injEq] at productEq
  subst product
  obtain ⟨⟨z, rfl, _, cz, rz⟩, rfl⟩ := toBytes_of_world w toBytes
  obtain ⟨rfl, rfl⟩ := wordFromBytes w toWord
  exact BigNatGlMul.nativeProduct_checkedBytes kernel x y z cx cy cz rz toLimbs

/-- info: 'IxCC.AiurBackend.NativeGlBytes.canonical_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_branch

/-- info: 'IxCC.AiurBackend.NativeGlBytes.out_of_range_excludes_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms out_of_range_excludes_fast

/-- info: 'IxCC.AiurBackend.NativeGlBytes.toBytes_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toBytes_of_check

/-- info: 'IxCC.AiurBackend.NativeGlBytes.fromBytes_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fromBytes_of_check

end IxCC.AiurBackend.NativeGlBytes

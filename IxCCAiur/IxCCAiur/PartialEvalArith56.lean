import IxCCAiur.PartialEvalSValDefs

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

/-! ## Section 5: Constructive 56-bit Arithmetic Helper Contracts (`Arith56WorldSpec`) -/

section Arith56Helpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Demand-guarded constructive specification of the 9 pure helpers folded by
`PartialEval.tryFoldHelperCall`. Each clause is guarded by `(∃ f ∈ fns, callsAny [nm] f.body = true)`,
so demand-linked worlds satisfy unused helper clauses vacuously. -/
structure Arith56WorldSpec (fns : List Fn) (w : World F) : Prop where
  check_u8 :
    (∃ f ∈ fns, callsAny ["check_u8"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 256 →
      EvalFn w (qualifyName "check_u8") [.field (k : F)] h (.tuple []) h
  check_u16 :
    (∃ f ∈ fns, callsAny ["check_u16"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 65536 →
      EvalFn w (qualifyName "check_u16") [.field (k : F)] h (.tuple []) h
  check_u24 :
    (∃ f ∈ fns, callsAny ["check_u24"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 16777216 →
      EvalFn w (qualifyName "check_u24") [.field (k : F)] h (.tuple []) h
  check_u56 :
    (∃ f ∈ fns, callsAny ["check_u56"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFn w (qualifyName "check_u56") [.field (k : F)] h (.tuple []) h
  sub_borrow_56 :
    (∃ f ∈ fns, callsAny ["sub_borrow_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit →
      EvalFn w (qualifyName "sub_borrow_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h
  split_32_24 :
    (∃ f ∈ fns, callsAny ["split_32_24"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFn w (qualifyName "split_32_24") [.field (k : F)] h
        (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h
  mul_56 :
    (∃ f ∈ fns, callsAny ["mul_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit → a * b < natLimit →
      EvalFn w (qualifyName "mul_56") [.field (a : F), .field (b : F)] h
        (.field ((a * b : Nat) : F)) h
  divmod_56 :
    (∃ f ∈ fns, callsAny ["divmod_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → 0 < b → b < natLimit →
      EvalFn w (qualifyName "divmod_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h
  fields_is_zero :
    (∃ f ∈ fns, callsAny ["Fields::is_zero"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFn w (qualifyName "Fields::is_zero") [.field (k : F)] h
        (.field ((if k == 0 then 1 else 0 : Nat) : F)) h

/-- Soundness of `PartialEval.tryFoldHelperCall`: whenever a helper call folds statically
to `svRes`, the original world evaluates the call on `vsOrig` without modifying the heap
to a value denoted by `svRes`. -/
theorem tryFoldHelperCall_sound {fns : List Fn} {wOrig : World F}
    (hspec : Arith56WorldSpec fns wOrig)
    {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {nm : String} {svArgs : List SVal} {vsOrig : List (SourceValue F)} {svRes : SVal}
    (hcalled : ∃ f ∈ fns, callsAny [nm] f.body = true)
    (hargs : SValListDenotes hOpt hOrig locOpt svArgs vsOrig)
    (hfold : tryFoldHelperCall nm svArgs = some svRes) :
    ∃ vRes,
      EvalFn wOrig (qualifyName nm) vsOrig hOrig vRes hOrig ∧
      SValDenotes hOpt hOrig locOpt svRes vRes := by
  unfold tryFoldHelperCall at hfold
  split at hfold
  · -- check_u8
    rename_i k
    split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          exact ⟨.tuple [], hspec.check_u8 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u16
    rename_i k
    split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          exact ⟨.tuple [], hspec.check_u16 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u24
    rename_i k
    split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          exact ⟨.tuple [], hspec.check_u24 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u56
    rename_i k
    split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          exact ⟨.tuple [], hspec.check_u56 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- sub_borrow_56
    rename_i a b
    split at hfold
    · next hab =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩
            rcases hargs.2.1 with ⟨_, rfl⟩
            refine ⟨_, hspec.sub_borrow_56 hcalled a b hOrig hab.1 hab.2, ?_⟩
            refine ⟨[.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)], rfl, ?_⟩
            refine ⟨⟨by omega, rfl⟩, ⟨?_, rfl⟩, trivial⟩
            split <;> unfold natLimit <;> omega
    · cases hfold
  · -- split_32_24
    rename_i k
    split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          refine ⟨_, hspec.split_32_24 hcalled k hOrig hk, ?_⟩
          refine ⟨[.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)], rfl, ?_⟩
          exact ⟨⟨by unfold natLimit at *; omega, rfl⟩, ⟨by unfold natLimit at *; omega, rfl⟩, trivial⟩
    · cases hfold
  · -- mul_56
    rename_i a b
    split at hfold
    · next hab =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩
            rcases hargs.2.1 with ⟨_, rfl⟩
            exact ⟨_, hspec.mul_56 hcalled a b hOrig hab.1.1 hab.1.2 hab.2, ⟨hab.2, rfl⟩⟩
    · cases hfold
  · -- divmod_56
    rename_i a b
    split at hfold
    · next hab =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩
            rcases hargs.2.1 with ⟨_, rfl⟩
            refine ⟨_, hspec.divmod_56 hcalled a b hOrig hab.1.1 hab.1.2 hab.2, ?_⟩
            refine ⟨[.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)], rfl, ?_⟩
            have hdiv : a / b < natLimit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) hab.1.1
            have hmod : a % b < natLimit := Nat.lt_trans (Nat.mod_lt a hab.1.2) hab.2
            exact ⟨⟨hdiv, rfl⟩, ⟨hmod, rfl⟩, trivial⟩
    · cases hfold
  · -- Fields::is_zero
    rename_i k
    split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          refine ⟨_, hspec.fields_is_zero hcalled k hOrig hk, ⟨?_, rfl⟩⟩
          split <;> unfold natLimit <;> omega
    · cases hfold
  · cases hfold

/-! ### Constructive Forward Derivations for `TypedLower`'s 56-bit Gadgets -/

/-- `i`-th little-endian byte of natural number `k`. -/
def byteAt (k i : Nat) : Nat := (k / 256 ^ i) % 256

theorem byteAt_lt (k i : Nat) : byteAt k i < 256 :=
  Nat.mod_lt _ (by omega)

theorem byteAt_eq_zero {k i : Nat} (h : k < 256 ^ i) : byteAt k i = 0 := by
  unfold byteAt; simp [Nat.div_eq_of_lt h]

/-- Constant 8-byte little-endian decomposition witness for `bytes_le` hints. -/
def bytes8Const (F : Type) [NatCast F] (k : Nat) : Aiur.Constant F :=
  .tuple [.field (byteAt k 0 : F), .field (byteAt k 1 : F), .field (byteAt k 2 : F),
          .field (byteAt k 3 : F), .field (byteAt k 4 : F), .field (byteAt k 5 : F),
          .field (byteAt k 6 : F), .field (byteAt k 7 : F)]

/-- Constant 2-field tuple witness for `ixcc.divmod` hints. -/
def tuple2Const (F : Type) [NatCast F] (q r : Nat) : Aiur.Constant F :=
  .tuple [.field (q : F), .field (r : F)]

/-- Constructive byte-check availability in `w` (for either the 256-row `U8Byte::check`
tier or the `UInt8::from_fields` pair tier). -/
def ByteCheckProvides (w : World F) (usePair : Bool) : Prop :=
  if usePair then
    ∀ b1 b2 : Nat, b1 < 256 → b2 < 256 → ∀ h : Heap F,
      ∃ v, EvalFn w "UInt8::from_fields" [.field (b1 : F), .field (b2 : F)] h v h
  else
    ∀ b : Nat, b < 256 → ∀ h : Heap F,
      EvalFn w "U8Byte::check" [.field (b : F)] h (.tuple []) h

/-- Typing availability for the two constant shapes emitted by `TypedLower`'s 56-bit hints
(`bytes_le` → `[Field; 8]` and `ixcc.divmod` → `(Field, Field)`). -/
structure Arith56HintsTyped (w : World F) : Prop where
  bytes8_typed : ∀ k : Nat,
    w.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore (bytes8Const F k) = true
  tuple2_typed : ∀ q r : Nat,
    w.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore (tuple2Const F q r) = true

private theorem mk_let_wild {w : World F} {loc : Environment F Nat}
    {e body : Aiur.Generic.Expr F} {h : Heap F} {v r : SourceValue F}
    (ev1 : EvalExpr w [] loc e h v h) (ev2 : EvalExpr w [] loc body h r h) :
    EvalExpr w [] loc (.letValue .wildcard e body) h r h :=
  .letValue (bindings := []) ev1 (by simp [World.matchPattern, matchPatternWith]) ev2

private theorem mk_let_bind {w : World F} {loc : Environment F Nat} {x : String}
    {e body : Aiur.Generic.Expr F} {h : Heap F} {v r : SourceValue F}
    (ev1 : EvalExpr w [] loc e h v h)
    (ev2 : EvalExpr w [] ((x, v) :: loc) body h r h) :
    EvalExpr w [] loc (.letValue (.bind x) e body) h r h :=
  .letValue (bindings := [(x, v)]) ev1 (by simp [World.matchPattern, matchPatternWith]) ev2

private theorem mk_let_tuple2 {w : World F} {loc : Environment F Nat} {x y : String}
    {e body : Aiur.Generic.Expr F} {h : Heap F} {v1 v2 r : SourceValue F}
    (ev1 : EvalExpr w [] loc e h (.tuple [v1, v2]) h)
    (ev2 : EvalExpr w [] ((x, v1) :: (y, v2) :: loc) body h r h) :
    EvalExpr w [] loc (.letValue (.tuple [.bind x, .bind y]) e body) h r h :=
  .letValue (bindings := [(x, v1), (y, v2)]) ev1
    (by simp [World.matchPattern, matchPatternWith, matchListWith]) ev2

private theorem mk_let_tuple2_wild1 {w : World F} {loc : Environment F Nat} {y : String}
    {e body : Aiur.Generic.Expr F} {h : Heap F} {v1 v2 r : SourceValue F}
    (ev1 : EvalExpr w [] loc e h (.tuple [v1, v2]) h)
    (ev2 : EvalExpr w [] ((y, v2) :: loc) body h r h) :
    EvalExpr w [] loc (.letValue (.tuple [.wildcard, .bind y]) e body) h r h :=
  .letValue (bindings := [(y, v2)]) ev1
    (by simp [World.matchPattern, matchPatternWith, matchListWith]) ev2

private theorem mk_assertEq_field {w : World F} {loc : Environment F Nat}
    {msg : Aiur.Assertion} {a b : Aiur.Generic.Expr F} {h : Heap F} {x y : F}
    (eva : EvalExpr w [] loc a h (.field x) h) (evb : EvalExpr w [] loc b h (.field y) h)
    (hxy : x = y) :
    EvalExpr w [] loc (.builtin (.assertEq msg) [a, b]) h (.tuple []) h := by
  subst hxy
  exact .builtin (.cons eva (.cons evb .nil))
    (by simp [Builtin.apply, evalAssertEq, Value.pointerFree])

private theorem mk_add {w : World F} {loc : Environment F Nat}
    {a b : Aiur.Generic.Expr F} {h : Heap F} {x y : F}
    (eva : EvalExpr w [] loc a h (.field x) h) (evb : EvalExpr w [] loc b h (.field y) h) :
    EvalExpr w [] loc (.binary .add a b) h (.field (x + y)) h :=
  .binary eva evb (by simp [evalBinOp])

private theorem mk_sub {w : World F} {loc : Environment F Nat}
    {a b : Aiur.Generic.Expr F} {h : Heap F} {x y : F}
    (eva : EvalExpr w [] loc a h (.field x) h) (evb : EvalExpr w [] loc b h (.field y) h) :
    EvalExpr w [] loc (.binary .sub a b) h (.field (x - y)) h :=
  .binary eva evb (by simp [evalBinOp])

private theorem mk_mul {w : World F} {loc : Environment F Nat}
    {a b : Aiur.Generic.Expr F} {h : Heap F} {x y : F}
    (eva : EvalExpr w [] loc a h (.field x) h) (evb : EvalExpr w [] loc b h (.field y) h) :
    EvalExpr w [] loc (.binary .mul a b) h (.field (x * y)) h :=
  .binary eva evb (by simp [evalBinOp])

private def bytes8Env (F : Type) [NatCast F] (k : Nat) : Environment F Nat :=
  [("b0", .field (byteAt k 0 : F)), ("b1", .field (byteAt k 1 : F)),
   ("b2", .field (byteAt k 2 : F)), ("b3", .field (byteAt k 3 : F)),
   ("b4", .field (byteAt k 4 : F)), ("b5", .field (byteAt k 5 : F)),
   ("b6", .field (byteAt k 6 : F)), ("b7", .field (byteAt k 7 : F))]

omit [DecidableEq F] in
private theorem bytes8Const_toValue (k : Nat) :
    ((bytes8Const F k).toValue : SourceValue F) =
      .tuple [.field (byteAt k 0 : F), .field (byteAt k 1 : F), .field (byteAt k 2 : F),
              .field (byteAt k 3 : F), .field (byteAt k 4 : F), .field (byteAt k 5 : F),
              .field (byteAt k 6 : F), .field (byteAt k 7 : F)] := by
  simp [bytes8Const, Aiur.Constant.toValue, Aiur.Value.mapAddress]

omit [DecidableEq F] in
private theorem tuple2Const_toValue (q r : Nat) :
    ((tuple2Const F q r).toValue : SourceValue F) =
      .tuple [.field (q : F), .field (r : F)] := by
  simp [tuple2Const, Aiur.Constant.toValue, Aiur.Value.mapAddress]

private theorem mk_let_bytes8 {w : World F} {loc : Environment F Nat}
    {kExpr body : Aiur.Generic.Expr F} {h : Heap F} {kv r : SourceValue F} {n : Nat}
    (ht : w.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore (bytes8Const F n) = true)
    (evk : EvalExpr w [] loc kExpr h kv h)
    (evBody : EvalExpr w [] (bytes8Env F n ++ loc) body h r h) :
    EvalExpr w [] loc
      (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) kExpr "bytes_le") body) h r h := by
  refine .letValue (bindings := bytes8Env F n) (.hint evk ht) ?_ evBody
  rw [bytes8Const_toValue]
  simp [World.matchPattern, matchPatternWith, matchListWith, bytes8Env]

private theorem mk_check_b_false {w : World F} (hbc : ByteCheckProvides w false)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm : String} {i : Nat}
    (hl : loc.find? (·.1 == nm) = some (nm, .field (byteAt k i : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExpr w [] loc body h v h) :
    EvalExpr w [] loc (.letValue .wildcard (.call "U8Byte::check" (some []) [.var nm]) body) h v h :=
  mk_let_wild (.call (.cons (.var hl) .nil) (hbc (byteAt k i) (byteAt_lt k i) h)) evb

private theorem mk_check_pair_true {w : World F} (hbc : ByteCheckProvides w true)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm1 nm2 : String} {i j : Nat}
    (hl1 : loc.find? (·.1 == nm1) = some (nm1, .field (byteAt k i : F)))
    (hl2 : loc.find? (·.1 == nm2) = some (nm2, .field (byteAt k j : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExpr w [] loc body h v h) :
    EvalExpr w [] loc
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var nm1, .var nm2]) body) h v h := by
  obtain ⟨u, hfn⟩ := hbc (byteAt k i) (byteAt k j) (byteAt_lt k i) (byteAt_lt k j) h
  exact mk_let_wild (.call (.cons (.var hl1) (.cons (.var hl2) .nil)) hfn) evb

private theorem mk_check_single_true {w : World F} (hbc : ByteCheckProvides w true)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm : String} {i : Nat}
    (hl : loc.find? (·.1 == nm) = some (nm, .field (byteAt k i : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExpr w [] loc body h v h) :
    EvalExpr w [] loc
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var nm, .literal (0 : F)]) body) h v h := by
  obtain ⟨u, hfn⟩ := hbc (byteAt k i) 0 (byteAt_lt k i) (by omega) h
  have hfn' : EvalFn w "UInt8::from_fields" [.field (byteAt k i : F), .field (0 : F)] h u h := by
    simpa using hfn
  exact mk_let_wild (.call (.cons (.var hl) (.cons .literal .nil)) hfn') evb

/-- Constructive forward derivation of `Prog::check_u8(k)` for `k < 256`. -/
theorem evalFn_check_u8_mk {w : World F} {usePair : Bool}
    (hbc : ByteCheckProvides w usePair)
    (hprov : WorldProvidesFn w (qualified "check_u8") ["x"] (qualifyExprF F (checkU8Fn usePair).body))
    (k : Nat) (h : Heap F) (hk : k < 256) :
    EvalFn w (qualified "check_u8") [.field (k : F)] h (.tuple []) h := by
  apply EvalFn.intro (hprov [.field (k : F)] rfl)
  simp only [List.zip, List.zipWith]
  cases usePair with
  | false =>
    rw [show (checkU8Fn false).body = .call "U8Byte::check" (some []) [.var "x"] from rfl]
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
      TypedGadgets.qualifyName_u8Byte_check]
    exact .call (.cons (.var (by simp)) .nil) (hbc k hk h)
  | true =>
    rw [show (checkU8Fn true).body =
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "x", .literal 0]) (.tuple []) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      Option.map_some, List.map, Nat.cast_zero, TypedGadgets.qualifyName_u8_from_fields]
    obtain ⟨u, hfn⟩ := hbc k 0 hk (by omega) h
    have hfn' : EvalFn w "UInt8::from_fields" [.field (k : F), .field (0 : F)] h u h := by
      simpa using hfn
    exact mk_let_wild (.call (.cons (.var (by simp)) (.cons .literal .nil)) hfn') (.tuple .nil)

/-- Constructive forward derivation of `Prog::check_u16(k)` for `k < 2^16`. -/
theorem evalFn_check_u16_mk {w : World F} {usePair : Bool}
    (hbc : ByteCheckProvides w usePair) (hhints : Arith56HintsTyped w)
    (hprov : WorldProvidesFn w (qualified "check_u16") ["x"] (qualifyExprF F (checkU16Fn usePair).body))
    (k : Nat) (h : Heap F) (hk : k < 65536) :
    EvalFn w (qualified "check_u16") [.field (k : F)] h (.tuple []) h := by
  apply EvalFn.intro (hprov [.field (k : F)] rfl)
  simp only [List.zip, List.zipWith]
  have hb2 : byteAt k 2 = 0 := byteAt_eq_zero (by omega)
  have hb3 : byteAt k 3 = 0 := byteAt_eq_zero (by omega)
  have hb4 : byteAt k 4 = 0 := byteAt_eq_zero (by omega)
  have hb5 : byteAt k 5 = 0 := byteAt_eq_zero (by omega)
  have hb6 : byteAt k 6 = 0 := byteAt_eq_zero (by omega)
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by omega)
  have hrec : (byteAt k 0 : F) + ((256 : Nat) : F) * (byteAt k 1 : F) = (k : F) := by
    have hnat : byteAt k 0 + 256 * byteAt k 1 = k := by unfold byteAt; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have htail :
      EvalExpr w [] (bytes8Env F k ++ [("x", .field (k : F))])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b2", .literal (0 : F)])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b3", .literal (0 : F)])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b4", .literal (0 : F)])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b5", .literal (0 : F)])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b6", .literal (0 : F)])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b7", .literal (0 : F)])
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "u16: bytes do not recompose"))
                        [.binary .add (.var "b0") (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")), .var "x"])
                      (.tuple [])))))))) h (.tuple []) h := by
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb2])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb3])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb4])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb5])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb6])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb7])) ?_
    refine mk_let_wild (mk_assertEq_field
      (mk_add (.var (by simp [bytes8Env])) (mk_mul (.literal (value := ((256 : Nat) : F))) (.var (by simp [bytes8Env]))))
      (.var (by simp [bytes8Env])) hrec) (.tuple .nil)
  cases usePair with
  | false =>
    rw [show (checkU16Fn false).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b2", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b3", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b4", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b5", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b6", .literal 0])
                      (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b7", .literal 0])
                        (.letValue .wildcard
                          (.builtin (.assertEq (Lower.assertion "u16: bytes do not recompose"))
                            [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")), .var "x"])
                          (.tuple [])))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8Byte_check]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    refine mk_check_b_false hbc (k := k) (i := 0) (by simp [bytes8Env]) ?_
    refine mk_check_b_false hbc (k := k) (i := 1) (by simp [bytes8Env]) htail
  | true =>
    rw [show (checkU16Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b2", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b3", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b4", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b5", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b6", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u16: high bytes must be zero")) [.var "b7", .literal 0])
                      (.letValue .wildcard
                        (.builtin (.assertEq (Lower.assertion "u16: bytes do not recompose"))
                          [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")), .var "x"])
                        (.tuple []))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8_from_fields]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    exact mk_check_pair_true hbc (k := k) (i := 0) (j := 1) (by simp [bytes8Env]) (by simp [bytes8Env]) htail

/-- Constructive forward derivation of `Prog::check_u24(k)` for `k < 2^24`. -/
theorem evalFn_check_u24_mk {w : World F} {usePair : Bool}
    (hbc : ByteCheckProvides w usePair) (hhints : Arith56HintsTyped w)
    (hprov : WorldProvidesFn w (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (k : Nat) (h : Heap F) (hk : k < 16777216) :
    EvalFn w (qualified "check_u24") [.field (k : F)] h (.tuple []) h := by
  apply EvalFn.intro (hprov [.field (k : F)] rfl)
  simp only [List.zip, List.zipWith]
  have hb3 : byteAt k 3 = 0 := byteAt_eq_zero (by omega)
  have hb4 : byteAt k 4 = 0 := byteAt_eq_zero (by omega)
  have hb5 : byteAt k 5 = 0 := byteAt_eq_zero (by omega)
  have hb6 : byteAt k 6 = 0 := byteAt_eq_zero (by omega)
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by omega)
  have hrec : (byteAt k 0 : F) + (((256 : Nat) : F) * (byteAt k 1 : F) + ((65536 : Nat) : F) * (byteAt k 2 : F)) = (k : F) := by
    have hnat : byteAt k 0 + (256 * byteAt k 1 + 65536 * byteAt k 2) = k := by unfold byteAt; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have htail :
      EvalExpr w [] (bytes8Env F k ++ [("x", .field (k : F))])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b3", .literal (0 : F)])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b4", .literal (0 : F)])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b5", .literal (0 : F)])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b6", .literal (0 : F)])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b7", .literal (0 : F)])
                  (.letValue .wildcard
                    (.builtin (.assertEq (Lower.assertion "u24: bytes do not recompose"))
                      [.binary .add (.var "b0")
                        (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
                          (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))), .var "x"])
                    (.tuple []))))))) h (.tuple []) h := by
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb3])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb4])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb5])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb6])) ?_
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb7])) ?_
    refine mk_let_wild (mk_assertEq_field
      (mk_add (.var (by simp [bytes8Env]))
        (mk_add (mk_mul (.literal (value := ((256 : Nat) : F))) (.var (by simp [bytes8Env])))
          (mk_mul (.literal (value := ((65536 : Nat) : F))) (.var (by simp [bytes8Env])))))
      (.var (by simp [bytes8Env])) hrec) (.tuple .nil)
  cases usePair with
  | false =>
    rw [show (checkU24Fn false).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b3", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b4", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b5", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b6", .literal 0])
                      (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b7", .literal 0])
                        (.letValue .wildcard
                          (.builtin (.assertEq (Lower.assertion "u24: bytes do not recompose"))
                            [.binary .add (.var "b0")
                              (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                                (.binary .mul (.literal 65536) (.var "b2"))), .var "x"])
                          (.tuple [])))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8Byte_check]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    refine mk_check_b_false hbc (k := k) (i := 0) (by simp [bytes8Env]) ?_
    refine mk_check_b_false hbc (k := k) (i := 1) (by simp [bytes8Env]) ?_
    refine mk_check_b_false hbc (k := k) (i := 2) (by simp [bytes8Env]) htail
  | true =>
    rw [show (checkU24Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b3", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b4", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b5", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b6", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b7", .literal 0])
                      (.letValue .wildcard
                        (.builtin (.assertEq (Lower.assertion "u24: bytes do not recompose"))
                          [.binary .add (.var "b0")
                            (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                              (.binary .mul (.literal 65536) (.var "b2"))), .var "x"])
                        (.tuple []))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8_from_fields]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    refine mk_check_pair_true hbc (k := k) (i := 0) (j := 1) (by simp [bytes8Env]) (by simp [bytes8Env]) ?_
    exact mk_check_single_true hbc (k := k) (i := 2) (by simp [bytes8Env]) htail

/-- Shared helper: 7-byte range check sequence on `b0..b6` inside `bytes8Env F k ++ loc`. -/
private theorem mk_check_7bytes_false {w : World F} (hbc : ByteCheckProvides w false)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {tail : Aiur.Generic.Expr F}
    (evTail : EvalExpr w [] (bytes8Env F k ++ loc) tail h v h) :
    EvalExpr w [] (bytes8Env F k ++ loc)
      (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                  (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                    tail))))))) h v h := by
  refine mk_check_b_false hbc (k := k) (i := 0) (by simp [bytes8Env]) ?_
  refine mk_check_b_false hbc (k := k) (i := 1) (by simp [bytes8Env]) ?_
  refine mk_check_b_false hbc (k := k) (i := 2) (by simp [bytes8Env]) ?_
  refine mk_check_b_false hbc (k := k) (i := 3) (by simp [bytes8Env]) ?_
  refine mk_check_b_false hbc (k := k) (i := 4) (by simp [bytes8Env]) ?_
  refine mk_check_b_false hbc (k := k) (i := 5) (by simp [bytes8Env]) ?_
  exact mk_check_b_false hbc (k := k) (i := 6) (by simp [bytes8Env]) evTail

private theorem mk_check_7bytes_true {w : World F} (hbc : ByteCheckProvides w true)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {tail : Aiur.Generic.Expr F}
    (evTail : EvalExpr w [] (bytes8Env F k ++ loc) tail h v h) :
    EvalExpr w [] (bytes8Env F k ++ loc)
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal (0 : F)])
              tail)))) h v h := by
  refine mk_check_pair_true hbc (k := k) (i := 0) (j := 1) (by simp [bytes8Env]) (by simp [bytes8Env]) ?_
  refine mk_check_pair_true hbc (k := k) (i := 2) (j := 3) (by simp [bytes8Env]) (by simp [bytes8Env]) ?_
  refine mk_check_pair_true hbc (k := k) (i := 4) (j := 5) (by simp [bytes8Env]) (by simp [bytes8Env]) ?_
  exact mk_check_single_true hbc (k := k) (i := 6) (by simp [bytes8Env]) evTail

private def recompose7ExprF (F : Type) [NatCast F] : Aiur.Generic.Expr F :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
      (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
        (.binary .add (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3"))
          (.binary .add (.binary .mul (.literal ((4294967296 : Nat) : F)) (.var "b4"))
            (.binary .add (.binary .mul (.literal ((1099511627776 : Nat) : F)) (.var "b5"))
              (.binary .mul (.literal ((281474976710656 : Nat) : F)) (.var "b6")))))))

private theorem eval_recompose7ExprF {w : World F} {k : Nat} {loc : Environment F Nat} {h : Heap F} :
    EvalExpr w [] (bytes8Env F k ++ loc) (recompose7ExprF F) h (.field ((k % natLimit : Nat) : F)) h := by
  have hnat :
      byteAt k 0 + (256 * byteAt k 1 + (65536 * byteAt k 2 + (16777216 * byteAt k 3 +
        (4294967296 * byteAt k 4 + (1099511627776 * byteAt k 5 + 281474976710656 * byteAt k 6))))) =
      k % natLimit := by
    unfold byteAt natLimit; omega
  have hF :
      (byteAt k 0 : F) + (((256 : Nat) : F) * (byteAt k 1 : F) +
        (((65536 : Nat) : F) * (byteAt k 2 : F) +
          (((16777216 : Nat) : F) * (byteAt k 3 : F) +
            (((4294967296 : Nat) : F) * (byteAt k 4 : F) +
              (((1099511627776 : Nat) : F) * (byteAt k 5 : F) +
                ((281474976710656 : Nat) : F) * (byteAt k 6 : F)))))) =
      ((k % natLimit : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [← hF]
  unfold recompose7ExprF
  exact mk_add (.var (by simp [bytes8Env]))
    (mk_add (mk_mul .literal (.var (by simp [bytes8Env])))
      (mk_add (mk_mul .literal (.var (by simp [bytes8Env])))
        (mk_add (mk_mul .literal (.var (by simp [bytes8Env])))
          (mk_add (mk_mul .literal (.var (by simp [bytes8Env])))
            (mk_add (mk_mul .literal (.var (by simp [bytes8Env])))
              (mk_mul .literal (.var (by simp [bytes8Env]))))))))

private def recompose7ExprNat : Expr :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal 256) (.var "b1"))
      (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
        (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
          (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
            (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
              (.binary .mul (.literal 281474976710656) (.var "b6")))))))

/-- Constructive forward derivation of `Prog::check_u56(k)` for `k < 2^56`. -/
theorem evalFn_check_u56_mk {w : World F} {usePair : Bool}
    (hbc : ByteCheckProvides w usePair) (hhints : Arith56HintsTyped w)
    (hprov : WorldProvidesFn w (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (k : Nat) (h : Heap F) (hk : k < natLimit) :
    EvalFn w (qualified "check_u56") [.field (k : F)] h (.tuple []) h := by
  apply EvalFn.intro (hprov [.field (k : F)] rfl)
  simp only [List.zip, List.zipWith]
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by unfold natLimit at hk; omega)
  have hmod : k % natLimit = k := Nat.mod_eq_of_lt hk
  have htail :
      EvalExpr w [] (bytes8Env F k ++ [("x", .field (k : F))])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: top byte must be zero")) [.var "b7", .literal (0 : F)])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: bytes do not recompose"))
            [recompose7ExprF F, .var "x"]) (.tuple []))) h (.tuple []) h := by
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb7])) ?_
    refine mk_let_wild (mk_assertEq_field eval_recompose7ExprF (.var (by simp [bytes8Env]; rfl)) (by simp [hmod]))
      (.tuple .nil)
  cases usePair with
  | false =>
    rw [show (checkU56Fn false).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
                  (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                    (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                      (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: top byte must be zero")) [.var "b7", .literal 0])
                        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: bytes do not recompose"))
                          [recompose7ExprNat, .var "x"]) (.tuple [])))))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8Byte_check]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    exact mk_check_7bytes_false hbc htail
  | true =>
    rw [show (checkU56Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: top byte must be zero")) [.var "b7", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: bytes do not recompose"))
                    [recompose7ExprNat, .var "x"]) (.tuple []))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8_from_fields]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    exact mk_check_7bytes_true hbc htail

/-- Constructive forward derivation of `Prog::sub_borrow_56(a, b)` for `a, b < 2^56`. -/
theorem evalFn_sub_borrow_56_mk {w : World F} {usePair : Bool}
    (hbc : ByteCheckProvides w usePair) (hhints : Arith56HintsTyped w)
    (hprov : WorldProvidesFn w (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (a b : Nat) (h : Heap F) (ha : a < natLimit) (hb : b < natLimit) :
    EvalFn w (qualified "sub_borrow_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  apply EvalFn.intro (hprov [.field (a : F), .field (b : F)] rfl)
  simp only [List.zip, List.zipWith]
  let zNat : Nat := a + natLimit - b
  have hzF : (a : F) - (b : F) + (natLimit : F) = (zNat : F) := by
    have hle : b ≤ a + natLimit := by omega
    have hadd : zNat + b = a + natLimit := Nat.sub_add_cancel hle
    have hcast : (zNat : F) + (b : F) = (a : F) + (natLimit : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd
      simpa [Nat.cast_add] using this
    calc (a : F) - (b : F) + (natLimit : F)
        = (a : F) + (natLimit : F) - (b : F) := by ring
      _ = ((zNat : F) + (b : F)) - (b : F) := by rw [← hcast]
      _ = (zNat : F) := by ring
  have hb7_eq : byteAt zNat 7 = if b ≤ a then 1 else 0 := by
    dsimp only [zNat, byteAt]
    unfold natLimit at *
    split <;> omega
  have hb7_bool : (byteAt zNat 7 : F) * ((byteAt zNat 7 : F) - (1 : F)) = (0 : F) := by
    rw [hb7_eq]; split <;> simp
  have hrecomp :
      ((zNat % natLimit : Nat) : F) + (natLimit : F) * (byteAt zNat 7 : F) = (zNat : F) := by
    have hnat : zNat % natLimit + natLimit * byteAt zNat 7 = zNat := by
      dsimp only [zNat, byteAt]
      unfold natLimit at *
      omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (byteAt zNat 7 : F) * ((zNat % natLimit : Nat) : F) = ((a - b : Nat) : F) := by
    rw [hb7_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have hmod : zNat % natLimit = a - b := by
        dsimp only [zNat]; unfold natLimit at *; omega
      rw [hmod]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  let env0 : Environment F Nat := [("x", .field (a : F)), ("y", .field (b : F))]
  let envZ : Environment F Nat := ("z", .field (zNat : F)) :: env0
  have evZ : EvalExpr w [] env0
      (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal (natLimit : F)))
      h (.field (zNat : F)) h := by
    rw [← hzF]
    exact mk_add (mk_sub (.var (by simp [env0])) (.var (by simp [env0]))) .literal
  have htail :
      EvalExpr w [] (bytes8Env F zNat ++ envZ)
        (.letValue .wildcard
          (.builtin (.assertEq (Lower.assertion "sub_borrow_56: b7 not boolean"))
            [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal (1 : F))), .literal (0 : F)])
          (.letValue (.bind "lo") (recompose7ExprF F)
            (.letValue .wildcard
              (.builtin (.assertEq (Lower.assertion "sub_borrow_56: recomposition failed"))
                [.binary .add (.var "lo") (.binary .mul (.literal (natLimit : F)) (.var "b7")), .var "z"])
              (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"]))))
        h (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
    refine mk_let_wild
      (mk_assertEq_field
        (mk_mul (.var (by simp [bytes8Env])) (mk_sub (.var (by simp [bytes8Env])) (.literal (value := (1 : F)))))
        (.literal (value := (0 : F))) hb7_bool) ?_
    refine mk_let_bind eval_recompose7ExprF ?_
    refine mk_let_wild
      (mk_assertEq_field
        (mk_add (.var (by simp)) (mk_mul (.literal (value := (natLimit : F))) (.var (by simp [bytes8Env]))))
        (.var (by simp [bytes8Env, envZ])) hrecomp) ?_
    have ev0 : EvalExpr w [] (("lo", .field ((zNat % natLimit : Nat) : F)) :: (bytes8Env F zNat ++ envZ))
        (.binary .mul (.var "b7") (.var "lo")) h (.field ((a - b : Nat) : F)) h := by
      rw [← hres0]
      exact mk_mul (.var (by simp [bytes8Env])) (.var (by simp))
    have ev1 : EvalExpr w [] (("lo", .field ((zNat % natLimit : Nat) : F)) :: (bytes8Env F zNat ++ envZ))
        (.var "b7") h (.field ((if b ≤ a then 1 else 0 : Nat) : F)) h := by
      rw [← hb7_eq]
      exact .var (by simp [bytes8Env])
    exact .tuple (.cons ev0 (.cons ev1 .nil))
  cases usePair with
  | false =>
    rw [show (subBorrow56Fn false).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal natLimit))
        (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                            .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
          (.hint (.array .field 8) (.var "z") "bytes_le")
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
                  (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
                    (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                      (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                        (.letValue .wildcard
                          (.builtin (.assertEq (Lower.assertion "sub_borrow_56: b7 not boolean"))
                            [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal 1)), .literal 0])
                          (.letValue (.bind "lo") recompose7ExprNat
                            (.letValue .wildcard
                              (.builtin (.assertEq (Lower.assertion "sub_borrow_56: recomposition failed"))
                                [.binary .add (.var "lo") (.binary .mul (.literal natLimit) (.var "b7")), .var "z"])
                              (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"])))))))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      TypedGadgets.qualifyName_u8Byte_check]
    refine mk_let_bind evZ ?_
    refine mk_let_bytes8 (n := zNat) (hhints.bytes8_typed zNat) (.var (by simp; rfl)) ?_
    exact mk_check_7bytes_false hbc htail
  | true =>
    rw [show (subBorrow56Fn true).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal natLimit))
        (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                            .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
          (.hint (.array .field 8) (.var "z") "bytes_le")
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
                (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                  (.letValue .wildcard
                    (.builtin (.assertEq (Lower.assertion "sub_borrow_56: b7 not boolean"))
                      [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal 1)), .literal 0])
                    (.letValue (.bind "lo") recompose7ExprNat
                      (.letValue .wildcard
                        (.builtin (.assertEq (Lower.assertion "sub_borrow_56: recomposition failed"))
                          [.binary .add (.var "lo") (.binary .mul (.literal natLimit) (.var "b7")), .var "z"])
                        (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"]))))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      TypedGadgets.qualifyName_u8_from_fields]
    refine mk_let_bind evZ ?_
    refine mk_let_bytes8 (n := zNat) (hhints.bytes8_typed zNat) (.var (by simp; rfl)) ?_
    exact mk_check_7bytes_true hbc htail

/-- Constructive forward derivation of `Prog::split_32_24(k)` for `k < 2^56`. -/
theorem evalFn_split_32_24_mk {w : World F} {usePair : Bool}
    (hbc : ByteCheckProvides w usePair) (hhints : Arith56HintsTyped w)
    (hprov : WorldProvidesFn w (qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (k : Nat) (h : Heap F) (hk : k < natLimit) :
    EvalFn w (qualified "split_32_24") [.field (k : F)] h
      (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h := by
  apply EvalFn.intro (hprov [.field (k : F)] rfl)
  simp only [List.zip, List.zipWith]
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by unfold natLimit at hk; omega)
  have hloF :
      (byteAt k 0 : F) + (((256 : Nat) : F) * (byteAt k 1 : F) +
        (((65536 : Nat) : F) * (byteAt k 2 : F) + ((16777216 : Nat) : F) * (byteAt k 3 : F))) =
      ((k % 4294967296 : Nat) : F) := by
    have hnat : byteAt k 0 + (256 * byteAt k 1 + (65536 * byteAt k 2 + 16777216 * byteAt k 3)) =
        k % 4294967296 := by unfold byteAt; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hhiF :
      (byteAt k 4 : F) + (((256 : Nat) : F) * (byteAt k 5 : F) + ((65536 : Nat) : F) * (byteAt k 6 : F)) =
      ((k / 4294967296 : Nat) : F) := by
    have hnat : byteAt k 4 + (256 * byteAt k 5 + 65536 * byteAt k 6) = k / 4294967296 := by
      unfold byteAt natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp :
      ((k % 4294967296 : Nat) : F) + ((2 ^ 32 : Nat) : F) * ((k / 4294967296 : Nat) : F) = (k : F) := by
    have hnat : k % 4294967296 + 2 ^ 32 * (k / 4294967296) = k := by omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have htail :
      EvalExpr w [] (bytes8Env F k ++ [("x", .field (k : F))])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "split_32_24: top byte must be zero"))
          [.var "b7", .literal (0 : F)])
          (.letValue (.bind "lo")
            (.binary .add (.var "b0")
              (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
                (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
                  (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3")))))
            (.letValue (.bind "hi")
              (.binary .add (.var "b4")
                (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b5"))
                  (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b6"))))
              (.letValue .wildcard
                (.builtin (.assertEq (Lower.assertion "split_32_24: recomposition failed"))
                  [.binary .add (.var "lo") (.binary .mul (.literal ((2 ^ 32 : Nat) : F)) (.var "hi")), .var "x"])
                (.tuple [.var "lo", .var "hi"])))))
        h (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h := by
    refine mk_let_wild (mk_assertEq_field (.var (by simp [bytes8Env]; rfl)) (.literal (value := (0 : F))) (by simp [hb7])) ?_
    refine mk_let_bind (v := .field ((k % 4294967296 : Nat) : F)) ?_ ?_
    · rw [← hloF]
      exact mk_add (.var (by simp [bytes8Env]))
        (mk_add (mk_mul (.literal (value := ((256 : Nat) : F))) (.var (by simp [bytes8Env])))
          (mk_add (mk_mul (.literal (value := ((65536 : Nat) : F))) (.var (by simp [bytes8Env])))
            (mk_mul (.literal (value := ((16777216 : Nat) : F))) (.var (by simp [bytes8Env])))))
    · refine mk_let_bind (v := .field ((k / 4294967296 : Nat) : F)) ?_ ?_
      · rw [← hhiF]
        exact mk_add (.var (by simp [bytes8Env]))
          (mk_add (mk_mul (.literal (value := ((256 : Nat) : F))) (.var (by simp [bytes8Env])))
            (mk_mul (.literal (value := ((65536 : Nat) : F))) (.var (by simp [bytes8Env]))))
      · refine mk_let_wild (mk_assertEq_field
          (mk_add (.var (by simp)) (mk_mul (.literal (value := ((2 ^ 32 : Nat) : F))) (.var (by simp))))
          (.var (by simp [bytes8Env])) hrecomp) ?_
        exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
  cases usePair with
  | false =>
    rw [show (split32_24Fn false).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
                  (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                    (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                      (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "split_32_24: top byte must be zero"))
                        [.var "b7", .literal 0])
                        (.letValue (.bind "lo")
                          (.binary .add (.var "b0")
                            (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                              (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                                (.binary .mul (.literal 16777216) (.var "b3")))))
                          (.letValue (.bind "hi")
                            (.binary .add (.var "b4")
                              (.binary .add (.binary .mul (.literal 256) (.var "b5"))
                                (.binary .mul (.literal 65536) (.var "b6"))))
                            (.letValue .wildcard
                              (.builtin (.assertEq (Lower.assertion "split_32_24: recomposition failed"))
                                [.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "hi")), .var "x"])
                              (.tuple [.var "lo", .var "hi"])))))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8Byte_check]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    exact mk_check_7bytes_false hbc htail
  | true =>
    rw [show (split32_24Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "split_32_24: top byte must be zero"))
                  [.var "b7", .literal 0])
                  (.letValue (.bind "lo")
                    (.binary .add (.var "b0")
                      (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                        (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                          (.binary .mul (.literal 16777216) (.var "b3")))))
                    (.letValue (.bind "hi")
                      (.binary .add (.var "b4")
                        (.binary .add (.binary .mul (.literal 256) (.var "b5"))
                          (.binary .mul (.literal 65536) (.var "b6"))))
                      (.letValue .wildcard
                        (.builtin (.assertEq (Lower.assertion "split_32_24: recomposition failed"))
                          [.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "hi")), .var "x"])
                        (.tuple [.var "lo", .var "hi"]))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_u8_from_fields]
    refine mk_let_bytes8 (n := k) (hhints.bytes8_typed k) (.var (by simp; rfl)) ?_
    exact mk_check_7bytes_true hbc htail

/-- Constructive forward derivation of `Prog::mul_56(a, b)` for `a, b, a * b < 2^56`. -/
theorem evalFn_mul_56_mk {w : World F}
    (hsplit : ∀ (k : Nat), k < natLimit → ∀ h : Heap F,
      EvalFn w (qualified "split_32_24") [.field (k : F)] h
        (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h)
    (hu24 : ∀ (k : Nat), k < 16777216 → ∀ h : Heap F,
      EvalFn w (qualified "check_u24") [.field (k : F)] h (.tuple []) h)
    (hu56 : ∀ (k : Nat), k < natLimit → ∀ h : Heap F,
      EvalFn w (qualified "check_u56") [.field (k : F)] h (.tuple []) h)
    (hprov : WorldProvidesFn w (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (a b : Nat) (h : Heap F) (ha : a < natLimit) (hb : b < natLimit) (hab : a * b < natLimit) :
    EvalFn w (qualified "mul_56") [.field (a : F), .field (b : F)] h (.field ((a * b : Nat) : F)) h := by
  apply EvalFn.intro (hprov [.field (a : F), .field (b : F)] rfl)
  simp only [List.zip, List.zipWith]
  rw [show mul56Fn.body =
    .letValue (.tuple [.bind "xlo", .bind "xhi"]) (.call "split_32_24" (some []) [.var "x"])
      (.letValue (.tuple [.bind "ylo", .bind "yhi"]) (.call "split_32_24" (some []) [.var "y"])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "mul_56: high product overflow"))
          [.binary .mul (.var "xhi") (.var "yhi"), .literal 0])
          (.letValue (.bind "mid")
            (.binary .add (.binary .mul (.var "xlo") (.var "yhi")) (.binary .mul (.var "xhi") (.var "ylo")))
            (.letValue .wildcard (.call "check_u24" (some []) [.var "mid"])
              (.letValue (.bind "lo") (.binary .mul (.var "xlo") (.var "ylo"))
                (.letValue .wildcard (.call "check_u56" (some []) [.var "lo"])
                  (.letValue (.bind "prod")
                    (.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "mid")))
                    (.letValue .wildcard (.call "check_u56" (some []) [.var "prod"]) (.var "prod"))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    Option.map_some, List.map, Nat.cast_zero, TypedGadgets.qualifyName_split_32_24,
    TypedGadgets.qualifyName_check_u24, TypedGadgets.qualifyName_check_u56]
  let alo : Nat := a % 4294967296
  let ahi : Nat := a / 4294967296
  let blo : Nat := b % 4294967296
  let bhi : Nat := b / 4294967296
  have ha_eq : a = alo + 4294967296 * ahi := by dsimp only [alo, ahi]; omega
  have hb_eq : b = blo + 4294967296 * bhi := by dsimp only [blo, bhi]; omega
  have hprod_eq : a * b = alo * blo + 4294967296 * (alo * bhi + ahi * blo) +
      4294967296 * 4294967296 * (ahi * bhi) := by
    rw [ha_eq, hb_eq]; ring
  have hhi0 : ahi * bhi = 0 := by
    by_contra hne
    have hge1 : 1 ≤ ahi * bhi := Nat.pos_of_ne_zero hne
    have hbig : 4294967296 * 4294967296 ≤ a * b := by
      have h1 : 4294967296 * 4294967296 * 1 ≤ 4294967296 * 4294967296 * (ahi * bhi) :=
        Nat.mul_le_mul_left _ hge1
      omega
    unfold natLimit at hab; omega
  let mid : Nat := alo * bhi + ahi * blo
  let lo : Nat := alo * blo
  have hprod_ab : lo + 4294967296 * mid = a * b := by
    dsimp only [lo, mid]; rw [hprod_eq, hhi0]; ring
  have hmid_lt : mid < 16777216 := by unfold natLimit at hab; omega
  have hlo_lt : lo < natLimit := by omega
  have hhi0F : (ahi : F) * (bhi : F) = (0 : F) := by
    have := congrArg (Nat.cast : Nat → F) hhi0
    simpa [Nat.cast_mul] using this
  have hmidF : (alo : F) * (bhi : F) + (ahi : F) * (blo : F) = (mid : F) := by
    simp [mid, Nat.cast_add, Nat.cast_mul]
  have hloF : (alo : F) * (blo : F) = (lo : F) := by
    simp [lo, Nat.cast_mul]
  have hprodF : (lo : F) + ((2 ^ 32 : Nat) : F) * (mid : F) = ((a * b : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hprod_ab
    simpa [Nat.cast_add, Nat.cast_mul] using this
  refine mk_let_tuple2 (.call (.cons (.var (by simp)) .nil) (hsplit a ha h)) ?_
  refine mk_let_tuple2 (.call (.cons (.var (by simp)) .nil) (hsplit b hb h)) ?_
  refine mk_let_wild (mk_assertEq_field (mk_mul (.var (by simp [ahi])) (.var (by simp [bhi]))) (.literal (value := (0 : F))) hhi0F) ?_
  refine mk_let_bind (v := .field (mid : F))
    (by rw [← hmidF]; exact mk_add (mk_mul (.var (by simp [alo])) (.var (by simp [bhi]))) (mk_mul (.var (by simp [ahi])) (.var (by simp [blo])))) ?_
  refine mk_let_wild (.call (.cons (.var (by simp)) .nil) (hu24 mid hmid_lt h)) ?_
  refine mk_let_bind (v := .field (lo : F))
    (by rw [← hloF]; exact mk_mul (.var (by simp [alo])) (.var (by simp [blo]))) ?_
  refine mk_let_wild (.call (.cons (.var (by simp)) .nil) (hu56 lo hlo_lt h)) ?_
  refine mk_let_bind (v := .field ((a * b : Nat) : F))
    (by rw [← hprodF]; exact mk_add (.var (by simp)) (mk_mul (.literal (value := ((2 ^ 32 : Nat) : F))) (.var (by simp)))) ?_
  refine mk_let_wild (.call (.cons (.var (by simp)) .nil) (hu56 (a * b) hab h)) ?_
  exact .var (by simp)

/-- Constructive forward derivation of `Prog::divmod_56(a, b)` for `a < 2^56`, `0 < b < 2^56`. -/
theorem evalFn_divmod_56_mk {w : World F}
    (hhints : Arith56HintsTyped w)
    (hmul : ∀ a b : Nat, a < natLimit → b < natLimit → a * b < natLimit → ∀ h : Heap F,
      EvalFn w (qualified "mul_56") [.field (a : F), .field (b : F)] h (.field ((a * b : Nat) : F)) h)
    (hu56 : ∀ (k : Nat), k < natLimit → ∀ h : Heap F,
      EvalFn w (qualified "check_u56") [.field (k : F)] h (.tuple []) h)
    (hsub : ∀ a b : Nat, a < natLimit → b < natLimit → ∀ h : Heap F,
      EvalFn w (qualified "sub_borrow_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h)
    (hprov : WorldProvidesFn w (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (a b : Nat) (h : Heap F) (ha : a < natLimit) (hbPos : 0 < b) (hb : b < natLimit) :
    EvalFn w (qualified "divmod_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h := by
  apply EvalFn.intro (hprov [.field (a : F), .field (b : F)] rfl)
  simp only [List.zip, List.zipWith]
  rw [show divmod56Fn.body =
    .letValue (.tuple [.bind "q", .bind "r"])
      (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
      (.letValue (.bind "p") (.call "mul_56" (some []) [.var "q", .var "y"])
        (.letValue .wildcard (.call "check_u56" (some []) [.var "r"])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "divmod_56: q*y + r = x"))
            [.binary .add (.var "p") (.var "r"), .var "x"])
            (.letValue (.tuple [.wildcard, .bind "ge"]) (.call "sub_borrow_56" (some []) [.var "r", .var "y"])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "divmod_56: r < y")) [.var "ge", .literal 0])
                (.tuple [.var "q", .var "r"])))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_mul_56, TypedGadgets.qualifyName_check_u56,
    TypedGadgets.qualifyName_sub_borrow_56]
  let q : Nat := a / b
  let r : Nat := a % b
  have hqLt : q < natLimit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < natLimit := Nat.lt_trans hrLtB hb
  have hdiv : q * b + r = a := by
    dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hqbLt : q * b < natLimit := by omega
  have hdivF : ((q * b : Nat) : F) + (r : F) = (a : F) := by
    have := congrArg (Nat.cast : Nat → F) hdiv
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hsubR : EvalFn w (qualified "sub_borrow_56") [.field (r : F), .field (b : F)] h
      (.tuple [.field ((r - b : Nat) : F), .field (0 : F)]) h := by
    have hnot : ¬ (b ≤ r) := by omega
    simpa [hnot] using hsub r b hrLt hb h
  refine mk_let_tuple2
    (by
      rw [← tuple2Const_toValue (F := F) q r]
      exact .hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
        (hhints.tuple2_typed q r)) ?_
  refine mk_let_bind (.call (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
    (hmul q b hqLt hb hqbLt h)) ?_
  refine mk_let_wild (.call (.cons (.var (by simp)) .nil) (hu56 r hrLt h)) ?_
  refine mk_let_wild (mk_assertEq_field (mk_add (.var (by simp)) (.var (by simp))) (.var (by simp)) hdivF) ?_
  refine mk_let_tuple2_wild1 (.call (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hsubR) ?_
  refine mk_let_wild (mk_assertEq_field (.var (by simp)) (.literal (value := (0 : F))) rfl) ?_
  exact .tuple (.cons (.var (by simp [q])) (.cons (.var (by simp [r])) .nil))

/-- Constructive forward derivation of `Fields::is_zero(k)` for `k < 2^56` under `FieldCompatible64 F`. -/
theorem evalFn_fields_is_zero_mk (fc : FieldCompatible64 F) {w : World F}
    (hprov : WorldProvidesFn w "Fields::is_zero" ["x"]
      (Aiur.Generic.Expr.matchValue (.var "x")
        [(.literal (0 : F), .literal (1 : F)), (.wildcard, .literal (0 : F))]))
    (k : Nat) (h : Heap F) (hk : k < natLimit) :
    EvalFn w "Fields::is_zero" [.field (k : F)] h
      (.field ((if k == 0 then 1 else 0 : Nat) : F)) h := by
  apply EvalFn.intro (hprov [.field (k : F)] rfl)
  by_cases hk0 : k = 0
  · subst hk0
    have hsel : SourceSemantics.selectArm w [] h (.field ((0 : Nat) : F))
        [(.literal (0 : F), .literal (1 : F)), (.wildcard, .literal (0 : F))] =
        .ok (some ([], .literal (1 : F))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    simpa using EvalExpr.matchValue (.var (by simp)) hsel EvalExpr.literal
  · have hkPos : 0 < k := Nat.pos_of_ne_zero hk0
    have hne : (0 : F) ≠ (k : F) := Ne.symm (fc.ne_zero_of_pos56 hkPos hk)
    have hsel : SourceSemantics.selectArm w [] h (.field (k : F))
        [(.literal (0 : F), .literal (1 : F)), (.wildcard, .literal (0 : F))] =
        .ok (some ([], .literal (0 : F))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne]
    have hbeq : (k == 0) = false := beq_false_of_ne hk0
    simpa [hbeq] using EvalExpr.matchValue (.var (by simp)) hsel EvalExpr.literal

mutual

private theorem callsAny_mono {ns1 ns2 : List String} (hsub : ∀ s ∈ ns1, s ∈ ns2) :
    ∀ e : Expr, callsAny ns1 e = true → callsAny ns2 e = true
  | .call nm _ xs, h => by
    simp only [callsAny, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hsub nm h1)
    · exact Or.inr (callsAnyList_mono hsub xs h2)
  | .literal _, h | .var _, h | .global _ _, h | .control _ _, h => by cases h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h => callsAnyList_mono hsub xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h => callsAny_mono hsub x h
  | .letValue _ x b, h | .binary _ x b, h => by
    simp only [callsAny, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (callsAny_mono hsub x h1)
    · exact Or.inr (callsAny_mono hsub b h2)
  | .matchValue x arms, h => by
    simp only [callsAny, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (callsAny_mono hsub x h1)
    · exact Or.inr (callsAnyArms_mono hsub arms h2)

private theorem callsAnyList_mono {ns1 ns2 : List String} (hsub : ∀ s ∈ ns1, s ∈ ns2) :
    ∀ xs : List Expr, callsAnyList ns1 xs = true → callsAnyList ns2 xs = true
  | [], h => by cases h
  | x :: xs, h => by
    simp only [callsAnyList, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (callsAny_mono hsub x h1)
    · exact Or.inr (callsAnyList_mono hsub xs h2)

private theorem callsAnyArms_mono {ns1 ns2 : List String} (hsub : ∀ s ∈ ns1, s ∈ ns2) :
    ∀ arms : List (Pat × Expr), callsAnyArms ns1 arms = true → callsAnyArms ns2 arms = true
  | [], h => by cases h
  | (_, b) :: rest, h => by
    simp only [callsAnyArms, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (callsAny_mono hsub b h1)
    · exact Or.inr (callsAnyArms_mono hsub rest h2)

end

/-- End-to-end constructive builder of `Arith56WorldSpec fns w` from demand-guarded
`WorldProvidesFn` bindings, `ByteCheckProvides`, `Arith56HintsTyped`, and `FieldCompatible64 F`. -/
theorem arith56WorldSpec_of_world (fc : FieldCompatible64 F) {fns : List Fn} {w : World F}
    {usePair : Bool}
    (hbc : ByteCheckProvides w usePair) (hhints : Arith56HintsTyped w)
    (hU8 : (∃ f ∈ fns, callsAny ["check_u8"] f.body = true) →
      WorldProvidesFn w (qualified "check_u8") ["x"] (qualifyExprF F (checkU8Fn usePair).body))
    (hU16 : (∃ f ∈ fns, callsAny ["check_u16"] f.body = true) →
      WorldProvidesFn w (qualified "check_u16") ["x"] (qualifyExprF F (checkU16Fn usePair).body))
    (hU24 : (∃ f ∈ fns, callsAny ["check_u24", "mul_56", "divmod_56"] f.body = true) →
      WorldProvidesFn w (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hU56 : (∃ f ∈ fns, callsAny ["check_u56", "mul_56", "divmod_56"] f.body = true) →
      WorldProvidesFn w (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hSub : (∃ f ∈ fns, callsAny ["sub_borrow_56", "divmod_56"] f.body = true) →
      WorldProvidesFn w (qualified "sub_borrow_56") ["x", "y"]
        (qualifyExprF F (subBorrow56Fn usePair).body))
    (hSplit : (∃ f ∈ fns, callsAny ["split_32_24", "mul_56", "divmod_56"] f.body = true) →
      WorldProvidesFn w (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hMul : (∃ f ∈ fns, callsAny ["mul_56", "divmod_56"] f.body = true) →
      WorldProvidesFn w (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hDiv : (∃ f ∈ fns, callsAny ["divmod_56"] f.body = true) →
      WorldProvidesFn w (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hIsZero : (∃ f ∈ fns, callsAny ["Fields::is_zero"] f.body = true) →
      WorldProvidesFn w "Fields::is_zero" ["x"]
        (Aiur.Generic.Expr.matchValue (.var "x")
          [(.literal (0 : F), .literal (1 : F)), (.wildcard, .literal (0 : F))])) :
    Arith56WorldSpec fns w where
  check_u8 hc k h hk := evalFn_check_u8_mk hbc (hU8 hc) k h hk
  check_u16 hc k h hk := evalFn_check_u16_mk hbc hhints (hU16 hc) k h hk
  check_u24 hc k h hk :=
    evalFn_check_u24_mk hbc hhints
      (hU24 (let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩)) k h hk
  check_u56 hc k h hk :=
    evalFn_check_u56_mk hbc hhints
      (hU56 (let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩)) k h hk
  sub_borrow_56 hc a b h ha hb :=
    evalFn_sub_borrow_56_mk hbc hhints
      (hSub (let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩)) a b h ha hb
  split_32_24 hc k h hk :=
    evalFn_split_32_24_mk hbc hhints
      (hSplit (let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩)) k h hk
  mul_56 hc a b h ha hb hab :=
    let hc3 : ∃ f ∈ fns, callsAny ["check_u24", "mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hc56 : ∃ f ∈ fns, callsAny ["check_u56", "mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hcSp : ∃ f ∈ fns, callsAny ["split_32_24", "mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hcM : ∃ f ∈ fns, callsAny ["mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    evalFn_mul_56_mk
      (fun k hk hh => evalFn_split_32_24_mk hbc hhints (hSplit hcSp) k hh hk)
      (fun k hk hh => evalFn_check_u24_mk hbc hhints (hU24 hc3) k hh hk)
      (fun k hk hh => evalFn_check_u56_mk hbc hhints (hU56 hc56) k hh hk)
      (hMul hcM) a b h ha hb hab
  divmod_56 hc a b h ha hbPos hb :=
    let hc3 : ∃ f ∈ fns, callsAny ["check_u24", "mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hc56 : ∃ f ∈ fns, callsAny ["check_u56", "mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hcSp : ∃ f ∈ fns, callsAny ["split_32_24", "mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hcSub : ∃ f ∈ fns, callsAny ["sub_borrow_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    let hcM : ∃ f ∈ fns, callsAny ["mul_56", "divmod_56"] f.body = true :=
      let ⟨f, hf, hcf⟩ := hc; ⟨f, hf, callsAny_mono (by simp) _ hcf⟩
    evalFn_divmod_56_mk hhints
      (fun x y hx hy hxy hh =>
        evalFn_mul_56_mk
          (fun k hk h0 => evalFn_split_32_24_mk hbc hhints (hSplit hcSp) k h0 hk)
          (fun k hk h0 => evalFn_check_u24_mk hbc hhints (hU24 hc3) k h0 hk)
          (fun k hk h0 => evalFn_check_u56_mk hbc hhints (hU56 hc56) k h0 hk)
          (hMul hcM) x y hh hx hy hxy)
      (fun k hk hh => evalFn_check_u56_mk hbc hhints (hU56 hc56) k hh hk)
      (fun x y hx hy hh => evalFn_sub_borrow_56_mk hbc hhints (hSub hcSub) x y hh hx hy)
      (hDiv hc) a b h ha hbPos hb
  fields_is_zero hc k h hk := evalFn_fields_is_zero_mk fc (hIsZero hc) k h hk

end Arith56Helpers


end IxCC.AiurBackend.PartialEvalProof

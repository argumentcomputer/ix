import IxCCAiur.Blake3Core
import IxCCAiur.WitnessIODefs
import IxCCAiur.Backward
import IxCCAiur.TypedWorld
import Aiur.HeapMono
import Aiur.Generic.TypeFacts
import Aiur.Library.U64
import Aiur.Library.U64.Correctness
import Aiur.Library.U32
import Aiur.Library.U32.Correctness
import Aiur.Library.List
import Aiur.Library.List.Correctness
import Aiur.Library.Bytes
import Aiur.Library.Bytes.Correctness
import Aiur.Library.Field.BN254
import Aiur.Library.Field.BLS12381.Prime
import IxCK.Kernel.Verify.PrimOps

/-! # Standalone Operational `EvalFn` Contracts for Verified Kernel Primitive Chips (`IxCCAiur.KernelPrimSpec`)

Certified Tier-1 compiler-intrinsic contracts for the hand-tuned, multi-limb `Nat`, signed `Int`,
arbitrary-width `BitVec`, and UTF-8 / `Bytes::Stream` kernel primitive chips directly over
`Aiur.Generic.SourceSemantics.EvalFn`, with zero dependency on `IxVM` or `IxVMRefinement`.

This module provides:
1. **Field-polymorphic value representations and pure algebraic lemmas**:
   - `limbListEnum`, `limbsVal`, `CanonLimbs`, `LRep`, `RepLimbs`, `RepLimbsC` (little-endian
     lists of 64-bit limbs `Lists::List<UInt64::U64>`), with canonical uniqueness (`canonLimbs_inj`),
     bitwise limb-decomposition identities (`limbs_land_val`, `limbs_lor_val`, `limbs_xor_val`),
     doubling-division step (`div_mod_double`), exponentiation (`pow_even`, `pow_odd`), and GCD
     (`gcd_step`).
   - `intOfSignMag` & `RepInt` (canonical signed-magnitude `(Field, Lists::List<UInt64::U64>)`
     representation for `Int` arithmetic: `neg`, `natAbs`, `add`, `sub`, `mul`, `ediv`, `emod`,
     `bdiv`, `bmod`, `pow`).
   - `ValidUtf8Bytes` & `utf8LastCodepoint` (pure `String.fromUTF8?` / `String.utf8EncodeChar`
     equivalence and 1..4-byte UTF-8 encoder/decoder soundness).
2. **Standalone Formal Aiur module `KernelPrim` (`kernelPrimModule : Aiur.Modules.Program Nat`)**:
   - 62 strictly plain (`Lower.isPlainExpr = true`), self-contained chips covering:
     - Multi-limb `Nat`: `klimbs_{is_zero,normalize,succ,add_carry,add,sub_borrow,sub,dec,le,lt,
       eq_canon,beq,mul_single,mul,div_mod,div,mod,gcd,pow,land,lor,xor,shl,shr}` plus
       `divide_grow` and `ordinary_div_mod`.
     - `TypedRep` bridges: `u64_byte`, `klimbs_{of_u64,to_u64,of_u32,to_u32,of_field,to_field,
       low_u64,low_u32,low_u16,low_u8,nil,cons,step}` plus constant builder `natToLimbs` /
       `natToKlimbsExpr` with proved `EvalExprN` / `EvalExpr` soundness.
     - Signed `Int`: `int_{norm,neg,nat_abs,add,sub,mul,emod,ediv,bmod,bdiv,pow}`.
     - Arbitrary-width `BitVec`: `bitvec_{to_nat,ult}`.
     - `String` / `Bytes::Stream` & UTF-8: `bytestream_{eq,concat,len}`, `utf8_{cont,decode_one,
       validate,encode_prepend,last_go,last_codepoint}`.
3. **Decidably checkable world verification (`checkKernelPrimWorld`)**:
   - Checks base `UInt8` tables + `UInt8::from_field` (`checkKernelPrimBaseTables`),
     base `UInt64` + `UInt32` functions (`checkKernelPrimBaseFns`), and all 62 `KernelPrim::*`
     elaborated bodies (`checkKernelPrimFunctions`), over ANY prime field `[Field F] [DecidableEq F]`
     satisfying `Gadgets.FieldCompatible F` (`p ≥ 2^57`: Goldilocks, BN254 `Fr`, BLS12-381 `Fr`).
4. **Complete operational `EvalFn` contracts (`KernelPrimContracts`)**:
   - Discharged directly from `checkKernelPrimWorld` (`KernelPrimContracts.ofCheck`,
     `ofCheckGoldilocks`, `ofCheckBN254`, `ofCheckBLS12381`), fenced with
     `#guard_msgs in #print axioms`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.KernelPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE assertion
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible isU64Val
   WorldHasFn U8MapSpec U8TablesMatch U64LibraryWorld U64Contracts
   u8MapSpec_of_source checkU64Functions
   evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array8_inv evalExpr_let_wildcard_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable checkTables
   checkNoFunction_sound checkMap_sound checkTable_sound
   u8TablesMatch_of_check worldHasFn_of_check u64LibraryWorld_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_store_inv
   evalExprN_load_inv evalExprN_binary_inv)

private theorem evalFn_to_evalFnN {F : Type} [Field F] [DecidableEq F]
    {world : World F} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world name args h r h') : ∃ d, EvalFnN world d name args h r h' :=
  EvalFnN.ofEvalFn ev

private theorem evalFnN_to_evalFn {F : Type} [Field F] [DecidableEq F]
    {world : World F} {d : Nat} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d name args h r h') : EvalFn world name args h r h' :=
  ev.toEvalFn
open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl byteStreamEnum bv w4 wv u64v u64b
   u64b_toNat isU64Val_u64v byte_lt toNat_ofNat_lt bv_ofNat
   evalExpr_var_eq evalExpr_project_inv evalExpr_match_inv selectArm_nil_inv
   selectArm_cons_inv binop_add binop_sub binop_mul binop_div)
open IxCC.AiurBackend.WitnessIO
  (u8Ty u32Ty byteStreamTy ByteStreamRel)
open IxCC.AiurBackend.TypedRep (u64Ty)
open IxCC.AiurBackend.TypedWorld (isU32Word)

/-! ## Section 1: Value Representations, Pure Algebraic Lemmas & `EvalExprN` Toolkit -/

/-- Canonical monomorphized enum symbol for `Lists::Node<UInt64::U64>` (`Lists::Node<[Field; 8]>`). -/
def limbListEnum : String :=
  (Aiur.Generic.Instance.mk "Lists::Node" [.array .field 8]).symbol

/-- Source-level Formal Aiur type alias for multi-limb naturals (`Lists::List<UInt64::U64>`). -/
def limbsTy : Lower.Ty := .named "Lists::List" [u64Ty]

/-- Source-level Formal Aiur type alias for canonical signed integers `(Field, Lists::List<UInt64::U64>)`. -/
def intValTy : Lower.Ty := .tuple [.field, limbsTy]

/-- Value of a little-endian list of 64-bit limbs. -/
def limbsVal : List UInt64 → Nat
  | [] => 0
  | l :: ls => l.toNat + U64.base * limbsVal ls

/-- A canonical limb list has no trailing zero limb. -/
def CanonLimbs (ls : List UInt64) : Prop :=
  ls.getLast? ≠ some 0

theorem limbsVal_nil : limbsVal [] = 0 := rfl

theorem limbsVal_cons (l : UInt64) (ls : List UInt64) :
    limbsVal (l :: ls) = l.toNat + U64.base * limbsVal ls := rfl

theorem canonLimbs_nil : CanonLimbs [] := by simp [CanonLimbs]

theorem canonLimbs_cons {l : UInt64} {ls : List UInt64} :
    CanonLimbs (l :: ls) ↔ (ls = [] → l ≠ 0) ∧ CanonLimbs ls := by
  cases ls with
  | nil => simp [CanonLimbs]
  | cons m ms => simp [CanonLimbs, List.getLast?_cons_cons]

theorem canonLimbs_tail {l : UInt64} {ls : List UInt64} (h : CanonLimbs (l :: ls)) :
    CanonLimbs ls :=
  (canonLimbs_cons.mp h).2

theorem uint64_eq_zero_iff {l : UInt64} : l = 0 ↔ l.toNat = 0 := by
  rw [← UInt64.toNat_inj]; simp

theorem eq_nil_of_canonLimbs {ls : List UInt64} (hc : CanonLimbs ls) (h0 : limbsVal ls = 0) :
    ls = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    exfalso
    rw [limbsVal_cons] at h0
    have hl : l.toNat = 0 := by unfold U64.base at h0; omega
    have hls : limbsVal ls = 0 := by unfold U64.base at h0; omega
    have hnil := ih (canonLimbs_tail hc) hls
    exact (canonLimbs_cons.mp hc).1 hnil (uint64_eq_zero_iff.mpr hl)

/-- Canonical limb lists are uniquely determined by their natural value. -/
theorem canonLimbs_inj :
    ∀ {a b : List UInt64}, CanonLimbs a → CanonLimbs b → limbsVal a = limbsVal b → a = b
  | [], b, _, hb, h => (eq_nil_of_canonLimbs hb h.symm).symm
  | x :: xs, [], ha, _, h => eq_nil_of_canonLimbs ha h
  | x :: xs, y :: ys, ha, hb, h => by
    rw [limbsVal_cons, limbsVal_cons] at h
    have hx : x.toNat < U64.base := x.toNat_lt
    have hy : y.toNat < U64.base := y.toNat_lt
    have h1 : x.toNat = y.toNat := by unfold U64.base at *; omega
    have h2 : limbsVal xs = limbsVal ys := by unfold U64.base at *; omega
    rw [UInt64.toNat_inj.mp h1, canonLimbs_inj (canonLimbs_tail ha) (canonLimbs_tail hb) h2]

theorem canonLimbs_cons_of_pos {l : UInt64} {ls : List UInt64} (hc : CanonLimbs ls)
    (hpos : 0 < limbsVal (l :: ls)) : CanonLimbs (l :: ls) := by
  refine canonLimbs_cons.mpr ⟨fun hnil => ?_, hc⟩
  subst hnil
  intro hl
  subst hl
  simp [limbsVal_cons, limbsVal_nil] at hpos

theorem limbsVal_pos_of_ne_nil {ls : List UInt64} (hc : CanonLimbs ls) (hne : ls ≠ []) :
    0 < limbsVal ls := by
  rcases Nat.eq_zero_or_pos (limbsVal ls) with h | h
  · exact absurd (eq_nil_of_canonLimbs hc h) hne
  · exact h

/-- Decompose any arbitrary-precision `Nat` into canonical little-endian 64-bit limbs. -/
def natToLimbs (n : Nat) : List UInt64 :=
  if n = 0 then []
  else UInt64.ofNat (n % U64.base) :: natToLimbs (n / U64.base)
termination_by n
decreasing_by
  unfold U64.base; omega

theorem natToLimbs_zero : natToLimbs 0 = [] := by
  rw [natToLimbs]; rfl

theorem natToLimbs_pos {n : Nat} (hn : n ≠ 0) :
    natToLimbs n = UInt64.ofNat (n % U64.base) :: natToLimbs (n / U64.base) := by
  rw [natToLimbs]; simp [hn]

theorem limbsVal_natToLimbs (n : Nat) : limbsVal (natToLimbs n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [natToLimbs_zero, limbsVal_nil]
    · rw [natToLimbs_pos h0, limbsVal_cons]
      have hdivLt : n / U64.base < n := by unfold U64.base; omega
      rw [ih (n / U64.base) hdivLt]
      have htoNat : (UInt64.ofNat (n % U64.base)).toNat = n % U64.base := by
        rw [UInt64.toNat_ofNat']
        have hlt : n % U64.base < 2 ^ 64 := by
          have hmod := Nat.mod_lt n (show 0 < U64.base by unfold U64.base; omega)
          unfold U64.base at hmod; exact hmod
        exact Nat.mod_eq_of_lt hlt
      rw [htoNat]
      have := Nat.mod_add_div n U64.base
      omega

theorem canonLimbs_natToLimbs (n : Nat) : CanonLimbs (natToLimbs n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [natToLimbs_zero]; exact canonLimbs_nil
    · rw [natToLimbs_pos h0]
      have hdivLt : n / U64.base < n := by unfold U64.base; omega
      have hih := ih (n / U64.base) hdivLt
      refine canonLimbs_cons_of_pos hih ?_
      rw [← natToLimbs_pos h0, limbsVal_natToLimbs]
      omega

/-! ### Bitwise, Division, Exponentiation, and GCD Identities on Multi-Limb Values -/

theorem limbs_bitwise_cons {f : Bool → Bool → Bool} (hff : f false false = false)
    (a b : UInt64) (as bs : List UInt64) :
    Nat.bitwise f (limbsVal (a :: as)) (limbsVal (b :: bs)) =
      Nat.bitwise f a.toNat b.toNat + U64.base * Nat.bitwise f (limbsVal as) (limbsVal bs) := by
  have hbase : U64.base = 2 ^ 64 := by unfold U64.base; norm_num
  rw [limbsVal_cons, limbsVal_cons, hbase]
  exact U64.bitwise_add_mul_two_pow hff 64 (by simpa [hbase] using a.toNat_lt)
    (by simpa [hbase] using b.toNat_lt) (limbsVal as) (limbsVal bs)

theorem limbs_land_cons (a b : UInt64) (as bs : List UInt64) :
    Nat.land (limbsVal (a :: as)) (limbsVal (b :: bs)) =
      (a &&& b).toNat + U64.base * Nat.land (limbsVal as) (limbsVal bs) := by
  change Nat.bitwise and (limbsVal (a :: as)) (limbsVal (b :: bs)) =
    (a &&& b).toNat + U64.base * Nat.bitwise and (limbsVal as) (limbsVal bs)
  rw [limbs_bitwise_cons rfl, UInt64.toNat_and]
  rfl

theorem limbs_lor_cons (a b : UInt64) (as bs : List UInt64) :
    Nat.lor (limbsVal (a :: as)) (limbsVal (b :: bs)) =
      (a ||| b).toNat + U64.base * Nat.lor (limbsVal as) (limbsVal bs) := by
  change Nat.bitwise or (limbsVal (a :: as)) (limbsVal (b :: bs)) =
    (a ||| b).toNat + U64.base * Nat.bitwise or (limbsVal as) (limbsVal bs)
  rw [limbs_bitwise_cons rfl, UInt64.toNat_or]
  rfl

theorem limbs_xor_cons (a b : UInt64) (as bs : List UInt64) :
    Nat.xor (limbsVal (a :: as)) (limbsVal (b :: bs)) =
      (a ^^^ b).toNat + U64.base * Nat.xor (limbsVal as) (limbsVal bs) := by
  change Nat.bitwise bne (limbsVal (a :: as)) (limbsVal (b :: bs)) =
    (a ^^^ b).toNat + U64.base * Nat.bitwise bne (limbsVal as) (limbsVal bs)
  rw [limbs_bitwise_cons rfl, UInt64.toNat_xor]
  rfl

theorem pow_even {n m : Nat} (h : m % 2 = 0) : (n * n) ^ (m / 2) = n ^ m := by
  rw [← pow_two, ← pow_mul]
  congr 1
  omega

theorem pow_odd {n m : Nat} (h : m % 2 = 1) : n * (n * n) ^ (m / 2) = n ^ m := by
  rw [← pow_two, ← pow_mul, ← pow_succ']
  congr 1
  omega

theorem gcd_step (n m : Nat) : Nat.gcd m (n % m) = Nat.gcd n m := by
  rw [Nat.gcd_comm n m, Nat.gcd_rec m n, Nat.gcd_comm]

theorem div_mod_double {n m : Nat} (hm : 0 < m) :
    (n % (m + m) < m → n / m = n / (m + m) + n / (m + m) ∧ n % m = n % (m + m)) ∧
    (m ≤ n % (m + m) →
      n / m = n / (m + m) + n / (m + m) + 1 ∧ n % m = n % (m + m) - m) := by
  have hd := Nat.div_add_mod n (m + m)
  have hlt := Nat.mod_lt n (show 0 < m + m by omega)
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · refine (Nat.div_mod_unique hm).mpr ⟨?_, hr⟩
    nlinarith [hd]
  · refine (Nat.div_mod_unique hm).mpr ⟨?_, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, n % (m + m) = m + e := ⟨n % (m + m) - m, by omega⟩
    rw [he, show m + e - m = e by omega]
    rw [he] at hd
    nlinarith [hd]

/-! ### Signed-Magnitude `Int` Pure Lemmas (Field-Polymorphic) -/

/-- Denotation of a sign bit `s ∈ {0, 1}` and natural magnitude `n` as a Lean `Int`. -/
def intOfSignMag {F : Type} [Zero F] [DecidableEq F] (s : F) (n : Nat) : Int :=
  if n = 0 then 0 else if s = 0 then Int.ofNat n else -(Int.ofNat n)

section IntSignMagLemmas

variable {F : Type} [Field F] [DecidableEq F]

theorem intOfSignMag_zero (n : Nat) : intOfSignMag (0 : F) n = Int.ofNat n := by
  by_cases hn : n = 0 <;> simp [intOfSignMag, hn]

theorem intOfSignMag_one (n : Nat) : intOfSignMag (1 : F) n = -(Int.ofNat n) := by
  unfold intOfSignMag
  cases n with
  | zero => simp
  | succ k => simp [one_ne_zero]

theorem intOfSignMag_zero_mag (s : F) : intOfSignMag s 0 = 0 := by
  simp [intOfSignMag]

theorem intOfSignMag_norm_sign (s : F) (n : Nat) (hs : s = 0 ∨ s = 1) :
    intOfSignMag (s * (1 - if n = 0 then (1 : F) else 0)) n = intOfSignMag s n := by
  by_cases hn : n = 0
  · subst hn; simp [intOfSignMag_zero_mag]
  · rcases hs with rfl | rfl <;> simp [hn]

theorem intOfSignMag_neg (s : F) (n : Nat) (hs : s = 0 ∨ s = 1) :
    intOfSignMag ((1 - s) * (1 - if n = 0 then (1 : F) else 0)) n = -(intOfSignMag s n) := by
  by_cases hn : n = 0
  · subst hn; simp [intOfSignMag_zero_mag]
  · rcases hs with rfl | rfl <;> simp [hn, intOfSignMag_zero, intOfSignMag_one]

theorem intOfSignMag_natAbs (s : F) (n : Nat) (hs : s = 0 ∨ s = 1) :
    (intOfSignMag s n).natAbs = n := by
  rcases hs with rfl | rfl
  · rw [intOfSignMag_zero]; exact Int.natAbs_natCast n
  · rw [intOfSignMag_one, Int.natAbs_neg]; exact Int.natAbs_natCast n

theorem intOfSignMag_add_same (s : F) (na nb : Nat) (hs : s = 0 ∨ s = 1) :
    intOfSignMag s (na + nb) = intOfSignMag s na + intOfSignMag s nb := by
  rcases hs with rfl | rfl
  · simp [intOfSignMag_zero]
  · simp [intOfSignMag_one]; omega

theorem intOfSignMag_add_diff_le {sa sb : F} {na nb : Nat}
    (hsa : sa = 0 ∨ sa = 1) (hsb : sb = 0 ∨ sb = 1) (hne : sa ≠ sb) (hle : na ≤ nb) :
    intOfSignMag sb (nb - na) = intOfSignMag sa na + intOfSignMag sb nb := by
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · exact absurd rfl hne
  · simp [intOfSignMag_zero, intOfSignMag_one]; omega
  · simp [intOfSignMag_zero, intOfSignMag_one]; omega
  · exact absurd rfl hne

theorem intOfSignMag_add_diff_gt {sa sb : F} {na nb : Nat}
    (hsa : sa = 0 ∨ sa = 1) (hsb : sb = 0 ∨ sb = 1) (hne : sa ≠ sb) (hgt : ¬ na ≤ nb) :
    intOfSignMag sa (na - nb) = intOfSignMag sa na + intOfSignMag sb nb := by
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · exact absurd rfl hne
  · simp [intOfSignMag_zero, intOfSignMag_one]; omega
  · simp [intOfSignMag_zero, intOfSignMag_one]; omega
  · exact absurd rfl hne

omit [DecidableEq F] in
theorem bit_sub_one {s : F} (hs : s = 0 ∨ s = 1) : (1 - s = 0) ∨ (1 - s = 1) := by
  rcases hs with rfl | rfl <;> simp

omit [DecidableEq F] in
theorem bit_mul_bit {a b : F} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a * b = 0) ∨ (a * b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

omit [DecidableEq F] in
theorem bit_xor_bit {a b : F} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a + b - 2 * a * b = 0) ∨ (a + b - 2 * a * b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .inl (by ring)
  · exact .inr (by ring)
  · exact .inr (by ring)
  · exact .inl (by ring)

theorem intOfSignMag_mul (sa sb : F) (na nb : Nat)
    (hsa : sa = 0 ∨ sa = 1) (hsb : sb = 0 ∨ sb = 1) :
    intOfSignMag
        (((sa + sb - 2 * sa * sb) * (1 - if na = 0 then (1 : F) else 0)) *
          (1 - if nb = 0 then (1 : F) else 0)) (na * nb) =
      intOfSignMag sa na * intOfSignMag sb nb := by
  by_cases ha : na = 0
  · subst ha; simp [intOfSignMag_zero_mag]
  by_cases hb : nb = 0
  · subst hb; simp [intOfSignMag_zero_mag]
  rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
  · have h0 : (0 : F) + 0 - 2 * 0 * 0 = 0 := by ring
    rw [h0]
    simp only [zero_mul, intOfSignMag_zero, Int.ofNat_eq_natCast]
    push_cast; ring
  · have h1 : (0 : F) + 1 - 2 * 0 * 1 = 1 := by ring
    rw [h1]
    simp only [ha, hb, ↓reduceIte, sub_zero, mul_one,
      intOfSignMag_zero, intOfSignMag_one, Int.ofNat_eq_natCast]
    push_cast; ring
  · have h1 : (1 : F) + 0 - 2 * 1 * 0 = 1 := by ring
    rw [h1]
    simp only [ha, hb, ↓reduceIte, sub_zero, mul_one,
      intOfSignMag_zero, intOfSignMag_one, Int.ofNat_eq_natCast]
    push_cast; ring
  · have h2 : (1 : F) + 1 - 2 * 1 * 1 = 0 := by ring
    rw [h2]
    simp only [zero_mul, intOfSignMag_zero, intOfSignMag_one, Int.ofNat_eq_natCast]
    push_cast; ring

theorem intOfSignMag_pow (sa : F) (na nb : Nat) (hsa : sa = 0 ∨ sa = 1) :
    intOfSignMag (sa * (1 - if nb % 2 = 0 then (1 : F) else 0)) (na ^ nb) =
      (intOfSignMag sa na) ^ nb := by
  rcases hsa with rfl | rfl
  · simp [intOfSignMag_zero]
  · by_cases hev : nb % 2 = 0
    · simp only [hev, ↓reduceIte, sub_self, mul_zero, intOfSignMag_zero, intOfSignMag_one]
      obtain ⟨k, rfl⟩ : ∃ k, nb = 2 * k := ⟨nb / 2, by omega⟩
      clear hev
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h1, Int.pow_succ, Int.pow_succ, Nat.pow_succ, Nat.pow_succ, ← ih]
        simp only [Int.ofNat_eq_natCast]; push_cast; ring
    · simp only [hev, ↓reduceIte, sub_zero, mul_one, intOfSignMag_one]
      obtain ⟨k, rfl⟩ : ∃ k, nb = 2 * k + 1 := ⟨nb / 2, by omega⟩
      clear hev
      have heven : (-(Int.ofNat na)) ^ (2 * k) = Int.ofNat (na ^ (2 * k)) := by
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [h1, Int.pow_succ, Int.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
          simp only [Int.ofNat_eq_natCast]; push_cast; ring
      rw [Int.pow_succ, Nat.pow_succ, heven]
      simp only [Int.ofNat_eq_natCast]; push_cast; ring

private theorem int_divmod_unique {a b q r : Int} (h : a = b * q + r) (hr0 : 0 ≤ r) (hrb : r < b) :
    a / b = q ∧ a % b = r := by
  have hbnz : b ≠ 0 := by omega
  have hmod : a % b = r := by
    rw [h, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrb]
  have hdiv : a / b = q := by
    rw [h, Int.mul_add_ediv_left _ _ hbnz, Int.ediv_eq_zero_of_lt hr0 hrb, Int.add_zero]
  exact ⟨hdiv, hmod⟩

private theorem int_neg_divmod {na nb : Nat} (hb : nb ≠ 0) :
    let r : Nat := if na % nb = 0 then 0 else nb - na % nb
    let q : Int := if na % nb = 0 then -(Int.ofNat (na / nb)) else -(Int.ofNat (na / nb + 1))
    (-(Int.ofNat na)) / (Int.ofNat nb) = q ∧ (-(Int.ofNat na)) % (Int.ofNat nb) = Int.ofNat r := by
  intro r q
  simp only [Int.ofNat_eq_natCast]
  have hpos : 0 < nb := Nat.pos_of_ne_zero hb
  have hdm : na = nb * (na / nb) + na % nb := (Nat.div_add_mod na nb).symm
  have hlt : na % nb < nb := Nat.mod_lt na hpos
  have hdmZ : (na : Int) = (nb : Int) * ((na / nb : Nat) : Int) + ((na % nb : Nat) : Int) := by
    exact_mod_cast hdm
  by_cases hr : na % nb = 0
  · simp only [r, q, hr, ↓reduceIte, Int.ofNat_eq_natCast]
    have hmul : -(na : Int) = (nb : Int) * (-((na / nb : Nat) : Int)) + ((0 : Nat) : Int) := by
      rw [Int.mul_neg, hdmZ, hr]; omega
    exact int_divmod_unique hmul (by omega) (by omega)
  · simp only [r, q, hr, ↓reduceIte, Int.ofNat_eq_natCast]
    have hmul : -(na : Int) =
        (nb : Int) * (-(((na / nb + 1 : Nat) : Int))) + (((nb - na % nb : Nat) : Int)) := by
      rw [Int.mul_neg]
      have h1 : (nb : Int) * (((na / nb + 1 : Nat) : Int)) =
          (nb : Int) * ((na / nb : Nat) : Int) + (nb : Int) := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
    exact int_divmod_unique hmul (by omega) (by omega)

theorem intOfSignMag_emod_sign_indep (sa sb : F) (na nb : Nat) (hsb : sb = 0 ∨ sb = 1) :
    (intOfSignMag sa na).emod (intOfSignMag sb nb) = (intOfSignMag sa na).emod (Int.ofNat nb) := by
  rcases hsb with rfl | rfl
  · rw [intOfSignMag_zero]
  · rw [intOfSignMag_one]; exact Int.emod_neg _ _

theorem intOfSignMag_emod_pos_neg_nz {na nb : Nat} (hb : nb ≠ 0) (hr : na % nb ≠ 0) :
    (intOfSignMag (1 : F) na).emod (Int.ofNat nb) = Int.ofNat (nb - na % nb) := by
  rw [intOfSignMag_one]
  have h := (int_neg_divmod (na := na) hb).2
  simp only [hr, ↓reduceIte] at h
  exact h

theorem intOfSignMag_emod_pos_other {sa : F} {na nb : Nat} (hsa : sa = 0 ∨ sa = 1)
    (hb : nb ≠ 0) (hcond : sa = 0 ∨ na % nb = 0) :
    (intOfSignMag sa na).emod (Int.ofNat nb) = Int.ofNat (na % nb) := by
  rcases hcond with rfl | hr0
  · rw [intOfSignMag_zero]; rfl
  · rcases hsa with rfl | rfl
    · rw [intOfSignMag_zero]; rfl
    · rw [intOfSignMag_one]
      have h := (int_neg_divmod (na := na) hb).2
      simp only [hr0, ↓reduceIte] at h
      rw [hr0]; exact h

theorem intOfSignMag_ediv_pos {sa sb : F} {na nb : Nat}
    (hsa : sa = 0 ∨ sa = 1) (hsb : sb = 0 ∨ sb = 1) (hb : nb ≠ 0) :
    let q := if sa = 1 ∧ na % nb ≠ 0 then na / nb + 1 else na / nb
    intOfSignMag ((sa + sb - 2 * sa * sb) * (1 - if q = 0 then (1 : F) else 0)) q =
      (intOfSignMag sa na).ediv (intOfSignMag sb nb) := by
  intro q
  have heq_pos : (intOfSignMag sa na).ediv (Int.ofNat nb) =
      if sa = 0 then Int.ofNat (na / nb)
      else if na % nb = 0 then -(Int.ofNat (na / nb))
      else -(Int.ofNat (na / nb + 1)) := by
    rcases hsa with rfl | rfl
    · simp [intOfSignMag_zero]; rfl
    · simp only [one_ne_zero, ↓reduceIte, intOfSignMag_one]
      exact (int_neg_divmod (na := na) hb).1
  have h2 : (1 : F) + 1 - 2 * 1 * 1 = 0 := by ring
  rcases hsb with rfl | rfl
  · rw [intOfSignMag_zero, heq_pos]
    rcases hsa with rfl | rfl
    · by_cases hq : na / nb = 0 <;> simp [q, hq, intOfSignMag_zero]
    · by_cases hr : na % nb = 0
      · by_cases hq : na / nb = 0 <;> simp [q, hr, hq, intOfSignMag_zero, intOfSignMag_one]
      · simp [q, hr, intOfSignMag_one]
  · rw [intOfSignMag_one]
    have hneg : (intOfSignMag sa na).ediv (-Int.ofNat nb) =
        -((intOfSignMag sa na).ediv (Int.ofNat nb)) := Int.ediv_neg _ _
    rw [hneg, heq_pos]
    rcases hsa with rfl | rfl
    · by_cases hq : na / nb = 0 <;> simp [q, hq, intOfSignMag_zero, intOfSignMag_one]
    · by_cases hr : na % nb = 0
      · simp only [q, hr, h2, zero_mul, intOfSignMag_zero, one_ne_zero, ↓reduceIte,
          ne_eq, not_true_eq_false, and_false, neg_neg]
      · simp only [q, hr, h2, zero_mul, intOfSignMag_zero, one_ne_zero, ↓reduceIte,
          ne_eq, not_false_eq_true, and_self, neg_neg]

private theorem int_bmod_bdiv_of_emod (x : Int) (nm r : Nat) (hm : nm ≠ 0)
    (hr_eq : x % (nm : Int) = (r : Int)) (hr_lt : r < nm) :
    (x.bmod nm = if (nm + 1) / 2 ≤ r then -(Int.ofNat (nm - r)) else Int.ofNat r) ∧
    (x.bdiv nm = if (nm + 1) / 2 ≤ r then x / (nm : Int) + 1 else x / (nm : Int)) := by
  have hdiv : ((nm : Int) + 1) / 2 = (((nm + 1) / 2 : Nat) : Int) := by omega
  constructor
  · simp only [Int.bmod, hr_eq, hdiv, Int.ofNat_eq_natCast]
    by_cases hle : (nm + 1) / 2 ≤ r
    · rw [ite_eq_right (by omega), ite_eq_left hle]; omega
    · rw [ite_eq_left (by omega), ite_eq_right hle]
  · simp only [Int.bdiv, hm, ↓reduceIte, hr_eq, hdiv]
    by_cases hle : (nm + 1) / 2 ≤ r
    · rw [ite_eq_right (by omega), ite_eq_left hle]
    · rw [ite_eq_left (by omega), ite_eq_right hle]

theorem intOfSignMag_bmod_pos {sa : F} {na nm : Nat} (hsa : sa = 0 ∨ sa = 1) (hm : nm ≠ 0) :
    let r := if sa = 1 ∧ na % nm ≠ 0 then nm - na % nm else na % nm
    (intOfSignMag sa na).bmod nm =
      if (nm + 1) / 2 ≤ r then intOfSignMag (1 : F) (nm - r)
      else intOfSignMag (0 : F) r := by
  intro r
  have hr_eq : (intOfSignMag sa na) % (nm : Int) = (r : Int) := by
    by_cases hc : sa = 1 ∧ na % nm ≠ 0
    · obtain ⟨rfl, hrnz⟩ := hc
      have h := intOfSignMag_emod_pos_neg_nz (F := F) (na := na) hm hrnz
      change (intOfSignMag (1 : F) na) % (nm : Int) = Int.ofNat (nm - na % nm) at h
      simpa [r, hrnz] using h
    · have hcond : sa = 0 ∨ na % nm = 0 := by
        rcases hsa with rfl | rfl
        · exact .inl rfl
        · by_cases hz : na % nm = 0
          · exact .inr hz
          · exact absurd ⟨rfl, hz⟩ hc
      have h := intOfSignMag_emod_pos_other (F := F) (na := na) hsa hm hcond
      change (intOfSignMag sa na) % (nm : Int) = Int.ofNat (na % nm) at h
      simpa [r, hc] using h
  have hr_lt : r < nm := by
    have hlt := Nat.mod_lt na (Nat.pos_of_ne_zero hm)
    by_cases hc : sa = 1 ∧ na % nm ≠ 0 <;> simp [r, hc] <;> omega
  have h := (int_bmod_bdiv_of_emod (intOfSignMag sa na) nm r hm hr_eq hr_lt).1
  rw [h, intOfSignMag_one, intOfSignMag_zero]

theorem intOfSignMag_bdiv_pos {sa : F} {na nm : Nat} (hsa : sa = 0 ∨ sa = 1) (hm : nm ≠ 0) :
    let r := if sa = 1 ∧ na % nm ≠ 0 then nm - na % nm else na % nm
    let q := if sa = 1 ∧ na % nm ≠ 0 then na / nm + 1 else na / nm
    let qs := sa * (1 - if q = 0 then (1 : F) else 0)
    (intOfSignMag sa na).bdiv nm =
      if (nm + 1) / 2 ≤ r then intOfSignMag qs q + 1
      else intOfSignMag qs q := by
  intro r q qs
  have hq_eq : intOfSignMag qs q = (intOfSignMag sa na) / (nm : Int) := by
    have h := intOfSignMag_ediv_pos (sa := sa) (sb := (0 : F)) (na := na) (nb := nm) hsa (.inl rfl) hm
    rw [intOfSignMag_zero] at h
    change _ = (intOfSignMag sa na) / (nm : Int) at h
    simpa [q, qs] using h
  have hr_eq : (intOfSignMag sa na) % (nm : Int) = (r : Int) := by
    by_cases hc : sa = 1 ∧ na % nm ≠ 0
    · obtain ⟨rfl, hrnz⟩ := hc
      have h := intOfSignMag_emod_pos_neg_nz (F := F) (na := na) hm hrnz
      change (intOfSignMag (1 : F) na) % (nm : Int) = Int.ofNat (nm - na % nm) at h
      simpa [r, hrnz] using h
    · have hcond : sa = 0 ∨ na % nm = 0 := by
        rcases hsa with rfl | rfl
        · exact .inl rfl
        · by_cases hz : na % nm = 0
          · exact .inr hz
          · exact absurd ⟨rfl, hz⟩ hc
      have h := intOfSignMag_emod_pos_other (F := F) (na := na) hsa hm hcond
      change (intOfSignMag sa na) % (nm : Int) = Int.ofNat (na % nm) at h
      simpa [r, hc] using h
  have hr_lt : r < nm := by
    have hlt := Nat.mod_lt na (Nat.pos_of_ne_zero hm)
    by_cases hc : sa = 1 ∧ na % nm ≠ 0 <;> simp [r, hc] <;> omega
  have h := (int_bmod_bdiv_of_emod (intOfSignMag sa na) nm r hm hr_eq hr_lt).2
  rw [h, ← hq_eq]

end IntSignMagLemmas

/-! ### Pure UTF-8 Lemmas -/

/-- A byte list is valid UTF-8 iff it is the concatenated UTF-8 encoding of a list of `Char`s. -/
def ValidUtf8Bytes (bs : List UInt8) : Prop :=
  ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs

/-- Last Unicode codepoint of a character list, defaulting to `'A'` (`65`) when empty
(matching Lean's `String.back`). -/
def utf8LastCodepoint (cs : List Char) : Nat :=
  match cs.getLast? with
  | some c => c.toNat
  | none => 65

theorem utf8EncodeChar_eq (c : Char) : String.utf8EncodeChar c =
    if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
    else if c.toNat ≤ 2047 then
      [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
    else if c.toNat ≤ 65535 then
      [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
        UInt8.ofNat (c.toNat % 64 + 128)]
    else
      [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
        UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl

theorem char_toNat_lt (ch : Char) : ch.toNat < 1114112 := by
  have hv : ch.val.toNat.isValidChar := ch.valid
  show ch.val.toNat < 1114112
  rcases hv with hv | ⟨-, hv⟩ <;> omega

theorem encode_one {b0 : UInt8} (h0 : b0.toNat < 128) :
    ∃ ch : Char, ch.toNat = b0.toNat ∧ String.utf8EncodeChar ch = [b0] := by
  refine ⟨Char.ofNatAux b0.toNat (Or.inl (by omega)), rfl, ?_⟩
  rw [utf8EncodeChar_eq]
  change (if b0.toNat ≤ 127 then [UInt8.ofNat b0.toNat] else _) = [b0]
  rw [ite_eq_left (by omega), UInt8.ofNat_toNat]

theorem encode_two {b0 b1 : UInt8} (h0 : 194 ≤ b0.toNat) (h0' : b0.toNat < 224)
    (h1 : 128 ≤ b1.toNat) (h1' : b1.toNat < 192) :
    ∃ ch : Char, ch.toNat = (b0.toNat - 192) * 64 + (b1.toNat - 128) ∧
      String.utf8EncodeChar ch = [b0, b1] := by
  generalize hn : (b0.toNat - 192) * 64 + (b1.toNat - 128) = n
  refine ⟨Char.ofNatAux n (Or.inl (by omega)), rfl, ?_⟩
  rw [utf8EncodeChar_eq]
  change (if n ≤ 127 then _ else if n ≤ 2047 then
    [UInt8.ofNat (n / 64 % 32 + 192), UInt8.ofNat (n % 64 + 128)] else _) = [b0, b1]
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show n / 64 % 32 + 192 = b0.toNat by omega,
    show n % 64 + 128 = b1.toNat by omega, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

theorem encode_three {b0 b1 b2 : UInt8} (h0 : 224 ≤ b0.toNat) (h0' : b0.toNat < 240)
    (h1 : 128 ≤ b1.toNat) (h1' : b1.toNat < 192) (h2 : 128 ≤ b2.toNat) (h2' : b2.toNat < 192)
    (hlo : 2048 ≤ (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128))
    (hs : (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128) < 55296 ∨
      57344 ≤ (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) :
    ∃ ch : Char, ch.toNat = (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128) ∧
      String.utf8EncodeChar ch = [b0, b1, b2] := by
  generalize hn : (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128) = n
    at hlo hs ⊢
  have hv : n.isValidChar := by
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨Char.ofNatAux n hv, rfl, ?_⟩
  rw [utf8EncodeChar_eq]
  change (if n ≤ 127 then _ else if n ≤ 2047 then _ else if n ≤ 65535 then
    [UInt8.ofNat (n / 4096 % 16 + 224), UInt8.ofNat (n / 64 % 64 + 128),
     UInt8.ofNat (n % 64 + 128)] else _) = [b0, b1, b2]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show n / 4096 % 16 + 224 = b0.toNat by omega,
    show n / 64 % 64 + 128 = b1.toNat by omega,
    show n % 64 + 128 = b2.toNat by omega,
    UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

theorem encode_four {b0 b1 b2 b3 : UInt8} (h0 : 240 ≤ b0.toNat)
    (h1 : 128 ≤ b1.toNat) (h1' : b1.toNat < 192) (h2 : 128 ≤ b2.toNat) (h2' : b2.toNat < 192)
    (h3 : 128 ≤ b3.toNat) (h3' : b3.toNat < 192)
    (hlo : 65536 ≤ (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 +
      (b3.toNat - 128))
    (hhi : (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 +
      (b3.toNat - 128) < 1114112) :
    ∃ ch : Char, ch.toNat = (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
        (b2.toNat - 128) * 64 + (b3.toNat - 128) ∧
      String.utf8EncodeChar ch = [b0, b1, b2, b3] := by
  generalize hn : (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 +
    (b3.toNat - 128) = n at hlo hhi ⊢
  refine ⟨Char.ofNatAux n (Or.inr ⟨by omega, hhi⟩), rfl, ?_⟩
  rw [utf8EncodeChar_eq]
  change (if n ≤ 127 then _ else if n ≤ 2047 then _ else if n ≤ 65535 then _ else
    [UInt8.ofNat (n / 262144 % 8 + 240), UInt8.ofNat (n / 4096 % 64 + 128),
     UInt8.ofNat (n / 64 % 64 + 128), UInt8.ofNat (n % 64 + 128)]) = [b0, b1, b2, b3]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show n / 262144 % 8 + 240 = b0.toNat by omega,
    show n / 4096 % 64 + 128 = b1.toNat by omega,
    show n / 64 % 64 + 128 = b2.toNat by omega,
    show n % 64 + 128 = b3.toNat by omega,
    UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]

theorem validUtf8Bytes_iff_fromUTF8 (bs : List UInt8) :
    ValidUtf8Bytes bs ↔ (String.fromUTF8? ⟨bs.toArray⟩).isSome := by
  constructor
  · rintro ⟨cs, rfl⟩
    have e : (⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) = List.utf8Encode cs := by
      rw [List.utf8Encode]
    have hv : ByteArray.IsValidUTF8 ⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ := ⟨cs, e⟩
    simp [String.fromUTF8?, hv]
  · intro hs
    unfold String.fromUTF8? at hs
    by_cases hv : ByteArray.IsValidUTF8 ⟨bs.toArray⟩
    · obtain ⟨cs, hcs⟩ := hv
      refine ⟨cs, ?_⟩
      have hba : (cs.flatMap String.utf8EncodeChar).toByteArray = bs.toByteArray := by
        exact ByteArray.ext (by have := congrArg ByteArray.data hcs; simpa [List.utf8Encode, List.data_toByteArray] using this.symm)
      exact List.toByteArray_inj.mp hba
    · simp [hv] at hs

/-- Every Unicode scalar encodes to at most 4 UTF-8 bytes. -/
theorem utf8EncodeChar_length_le_four (c : Char) : (String.utf8EncodeChar c).length ≤ 4 := by
  rw [utf8EncodeChar_eq]
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- A UTF-8 byte stream of `cs` characters has byte length at most `4 * cs.length`. -/
theorem flatMap_utf8EncodeChar_length_le :
    ∀ cs : List Char, (cs.flatMap String.utf8EncodeChar).length ≤ 4 * cs.length
  | [] => by simp
  | c :: cs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := utf8EncodeChar_length_le_four c
    have h2 := flatMap_utf8EncodeChar_length_le cs
    omega

/-- Number of matching leading bytes shared by two byte lists (the exact recursion count of
`KernelPrim::bytestream_eq` and `Ix.Kernel.primBytesEq` / `uint8ListEq`). -/
def bytesCommonPrefixLen : List UInt8 → List UInt8 → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => if a = b then bytesCommonPrefixLen as bs + 1 else 0

theorem bytesCommonPrefixLen_le_left :
    ∀ (sa sb : List UInt8), bytesCommonPrefixLen sa sb ≤ sa.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    unfold bytesCommonPrefixLen
    split
    · have ih := bytesCommonPrefixLen_le_left as bs
      simp only [List.length_cons]
      omega
    · exact Nat.zero_le _

theorem bytesCommonPrefixLen_le_right :
    ∀ (sa sb : List UInt8), bytesCommonPrefixLen sa sb ≤ sb.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    unfold bytesCommonPrefixLen
    split
    · have ih := bytesCommonPrefixLen_le_right as bs
      simp only [List.length_cons]
      omega
    · exact Nat.zero_le _

/-! ### Heap Representation Predicates & Bridges -/

section HeapReps

variable {F : Type} [Field F]

/-- Limb list relation on heap `h`: `Lists::List<UInt64::U64>` representing `ls : List UInt64`. -/
abbrev LRep (h : Heap F) (ls : List UInt64) (p : SourceValue F) : Prop :=
  Aiur.Library.List.RepList limbListEnum RepU64 h ls p

/-- Multi-limb `Nat` relation (possibly with trailing zero limbs). -/
def RepLimbs (h : Heap F) (n : Nat) (p : SourceValue F) : Prop :=
  ∃ ls : List UInt64, LRep h ls p ∧ limbsVal ls = n

/-- Canonical multi-limb `Nat` relation (no trailing zero limb). -/
def RepLimbsC (h : Heap F) (n : Nat) (p : SourceValue F) : Prop :=
  ∃ ls : List UInt64, LRep h ls p ∧ limbsVal ls = n ∧ CanonLimbs ls

/-- Canonical signed-magnitude `Int` relation `(sign : Field, mag : Limbs)` on heap `h`. -/
def RepInt [DecidableEq F] (h : Heap F) (z : Int) (v : SourceValue F) : Prop :=
  ∃ (s : F) (p : SourceValue F) (n : Nat),
    (s = 0 ∨ s = 1) ∧ v = .tuple [.field s, p] ∧ RepLimbsC h n p ∧
    (n = 0 → s = 0) ∧ intOfSignMag s n = z

theorem RepLimbsC.toRepLimbs {h : Heap F} {n : Nat} {p : SourceValue F}
    (r : RepLimbsC h n p) : RepLimbs h n p :=
  let ⟨ls, hl, hv, _⟩ := r; ⟨ls, hl, hv⟩

theorem lrep_mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {ls : List UInt64} {p : SourceValue F} (r : LRep h₁ ls p) : LRep h₂ ls p :=
  Aiur.Library.List.repList_heapMono₂ limbListEnum repU64_heapMono₂ ext r

theorem repLimbs_mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {n : Nat} {p : SourceValue F} (r : RepLimbs h₁ n p) : RepLimbs h₂ n p :=
  let ⟨ls, hl, hv⟩ := r; ⟨ls, lrep_mono ext hl, hv⟩

theorem repLimbsC_mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {n : Nat} {p : SourceValue F} (r : RepLimbsC h₁ n p) : RepLimbsC h₂ n p :=
  let ⟨ls, hl, hv, hc⟩ := r; ⟨ls, lrep_mono ext hl, hv, hc⟩

theorem repInt_mono [DecidableEq F] {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {z : Int} {v : SourceValue F} (r : RepInt h₁ z v) : RepInt h₂ z v := by
  obtain ⟨s, p, n, hs, rfl, hrc, hz, heq⟩ := r
  exact ⟨s, p, n, hs, rfl, repLimbsC_mono ext hrc, hz, heq⟩

/-- Relaxed signed-magnitude `Int` relation `(sign : Field, mag : Limbs)` on heap `h`
(allowing non-canonical limbs and unnormalized negative zero `s = 1, n = 0`, matching `BTVR`
on a lowered 2-field `SignedNat` struct). Every `KernelPrim::int_*` chip accepts `RepIntRaw`
inputs and normalizes its output to canonical `RepInt`. -/
def RepIntRaw [DecidableEq F] (h : Heap F) (z : Int) (v : SourceValue F) : Prop :=
  ∃ (s : F) (p : SourceValue F) (n : Nat),
    (s = 0 ∨ s = 1) ∧ v = .tuple [.field s, p] ∧ RepLimbs h n p ∧ intOfSignMag s n = z

theorem RepInt.toRaw [DecidableEq F] {h : Heap F} {z : Int} {v : SourceValue F}
    (r : RepInt h z v) : RepIntRaw h z v :=
  let ⟨s, p, n, hs, hv, hrc, _, heq⟩ := r
  ⟨s, p, n, hs, hv, hrc.toRepLimbs, heq⟩

theorem repIntRaw_mono [DecidableEq F] {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {z : Int} {v : SourceValue F} (r : RepIntRaw h₁ z v) : RepIntRaw h₂ z v := by
  obtain ⟨s, p, n, hs, rfl, hm, heq⟩ := r
  exact ⟨s, p, n, hs, rfl, repLimbs_mono ext hm, heq⟩

theorem repU64_eq_u64v (h : Heap F) (w : UInt64) :
    RepU64 h w (u64v w : SourceValue F) := by
  rw [RepU64, Blake3Spec.u64v_eq]
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, bv, u64b_toNat]

theorem repU64_iff_isU64Val (h : Heap F) (w : UInt64) (v : SourceValue F) :
    RepU64 h w v ↔ isU64Val w.toNat v := by
  constructor
  · intro hr
    have heq : v = u64v w := hr.trans (repU64_eq_u64v h w).symm
    rw [heq]
    exact isU64Val_u64v w
  · intro hv
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩ := hv
    rw [RepU64]
    have hb0 : w.toNat / 256 ^ 0 % 256 = b0 := by rw [hpack]; unfold U64.pack; omega
    have hb1 : w.toNat / 256 ^ 1 % 256 = b1 := by rw [hpack]; unfold U64.pack; omega
    have hb2 : w.toNat / 256 ^ 2 % 256 = b2 := by rw [hpack]; unfold U64.pack; omega
    have hb3 : w.toNat / 256 ^ 3 % 256 = b3 := by rw [hpack]; unfold U64.pack; omega
    have hb4 : w.toNat / 256 ^ 4 % 256 = b4 := by rw [hpack]; unfold U64.pack; omega
    have hb5 : w.toNat / 256 ^ 5 % 256 = b5 := by rw [hpack]; unfold U64.pack; omega
    have hb6 : w.toNat / 256 ^ 6 % 256 = b6 := by rw [hpack]; unfold U64.pack; omega
    have hb7 : w.toNat / 256 ^ 7 % 256 = b7 := by rw [hpack]; unfold U64.pack; omega
    have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr]
    simp only [List.map_cons, List.map_nil, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

def u64Mk (n : Nat) (_h : n < U64.base) : UInt64 := UInt64.ofNat n

theorem u64Mk_toNat {n : Nat} {h : n < U64.base} : (u64Mk n h).toNat = n := by
  unfold u64Mk
  rw [UInt64.toNat_ofNat']
  unfold U64.base at h
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_toNat_lt_base (w : UInt64) : w.toNat < U64.base := by
  have := w.toNat_lt
  unfold U64.base
  omega

theorem isU64Val_to_repU64 (h : Heap F) {n : Nat} {v : SourceValue F} (hv : isU64Val n v) :
    ∃ w : UInt64, w.toNat = n ∧ RepU64 h w v := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩ := hv
  have hlt : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 < U64.base := U64.pack_lt h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨u64Mk _ hlt, u64Mk_toNat, ?_⟩
  rw [repU64_iff_isU64Val, u64Mk_toNat]
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩

theorem repU64_of_u8_byte (h : Heap F) {b : Nat} (hb : b < 256) :
    RepU64 h (u64Mk b (by unfold U64.base; omega))
      (.tuple [.field (b : F), .field 0, .field 0, .field 0,
               .field 0, .field 0, .field 0, .field 0]) := by
  rw [repU64_iff_isU64Val, u64Mk_toNat]
  refine ⟨b, 0, 0, 0, 0, 0, 0, 0, hb, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, ?_, by simp⟩
  unfold U64.pack; omega

theorem lrep_allocNil (h : Heap F) :
    LRep (h ++ [.construct limbListEnum "Nil" []]) [] (.ptr (.enum limbListEnum) h.length) :=
  .nil (by simp)

theorem lrep_allocCons {h h₀ : Heap F} {l : UInt64} {ls : List UInt64} {v p : SourceValue F}
    (hv : RepU64 h₀ l v) (hl : LRep h ls p) :
    LRep (h ++ [.construct limbListEnum "Cons" [v, p]]) (l :: ls)
      (.ptr (.enum limbListEnum) h.length) :=
  .cons (by simp) hv (lrep_mono (Heap.Extends.snoc _ _) hl)

end HeapReps

/-! ### Reusable `EvalExprN` / `EvalFnN` Inversion Helpers -/

section EvalNHelpers

variable {F : Type} [Field F] [DecidableEq F]

theorem evalFnN_heap_extends {world : World F} {d : Nat} {nm : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d nm args h r h') : Heap.Extends h h' :=
  (evalFnN_to_evalFn ev).heap_extends

theorem evalExprN_var_eq {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {v r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (ev : EvalExprN world d types locals (.var name) h r h') :
    v = r ∧ h = h' := by
  obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev
  have heq := Option.some.inj (hlook.symm.trans hl)
  exact ⟨(Prod.mk.inj heq).2, rfl⟩

theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {idx : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e idx) h r h') :
    ∃ v, EvalExprN world d types locals e h v h' ∧ projectValue v idx = .ok r := by
  cases ev with
  | index hv hp => exact ⟨_, hv, hp⟩

theorem evalExprN_project_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {idx : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.project e idx) h r h') :
    ∃ v, EvalExprN world d types locals e h v h' ∧ projectValue v idx = .ok r := by
  cases ev with
  | project hv hp => exact ⟨_, hv, hp⟩

theorem evalExprN_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {a b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [a, b]) h r h') :
    ∃ va vb h1,
      EvalExprN world d types locals a h va h1 ∧
      EvalExprN world d types locals b h1 vb h' ∧
      r = .tuple [va, vb] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons ha t1 =>
    cases t1 with | cons hb t2 =>
    cases t2
    exact ⟨_, _, _, ha, hb, rfl⟩

theorem evalExprN_tuple3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {a b c : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [a, b, c]) h r h') :
    ∃ va vb vc h1 h2,
      EvalExprN world d types locals a h va h1 ∧
      EvalExprN world d types locals b h1 vb h2 ∧
      EvalExprN world d types locals c h2 vc h' ∧
      r = .tuple [va, vb, vc] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons ha t1 =>
    cases t1 with | cons hb t2 =>
    cases t2 with | cons hc t3 =>
    cases t3
    exact ⟨_, _, _, _, _, ha, hb, hc, rfl⟩

theorem evalExprN_array4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, rfl⟩

theorem evalExprN_array8_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h4 ∧
      EvalExprN world d types locals e4 h4 v4 h5 ∧
      EvalExprN world d types locals e5 h5 v5 h6 ∧
      EvalExprN world d types locals e6 h6 v6 h7 ∧
      EvalExprN world d types locals e7 h7 v7 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3 with | cons h4 t4 =>
    cases t4 with | cons h5 t5 =>
    cases t5 with | cons h6 t6 =>
    cases t6 with | cons h7 t7 =>
    cases t7
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩

theorem evalExprN_assertEq_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {a : Aiur.Assertion} {lhs rhs : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.builtin (.assertEq a) [lhs, rhs]) h r h') :
    ∃ vl vr hm,
      EvalExprN world d types locals lhs h vl hm ∧
      EvalExprN world d types locals rhs hm vr h' ∧
      vl = vr ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons hl t1 =>
    cases t1 with | cons hr t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, hlr, rfl⟩ := evalAssertEq_ok.mp happ
    exact ⟨_, _, _, hl, hr, hlr, rfl⟩

theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x y : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x, .bind y]) e b) h r h') :
    ∃ vx vy hm,
      EvalExprN world d types locals e h (.tuple [vx, vy]) hm ∧
      EvalExprN world d types ((x, vx) :: (y, vy) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

theorem evalExprN_let_tuple2_wild_right_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x, .wildcard]) e b) h r h') :
    ∃ vx vy hm,
      EvalExprN world d types locals e h (.tuple [vx, vy]) hm ∧
      EvalExprN world d types ((x, vx) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

theorem evalExprN_let_tuple2_wild_left_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {y : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.wildcard, .bind y]) e b) h r h') :
    ∃ vx vy hm,
      EvalExprN world d types locals e h (.tuple [vx, vy]) hm ∧
      EvalExprN world d types ((y, vy) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

theorem evalExprN_let_array4_wild1_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x1 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.wildcard, .bind x1, .wildcard, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExprN world d types ((x1, v1) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

theorem evalExprN_let_array4_wild12_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x1 x2 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.wildcard, .bind x1, .bind x2, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExprN world d types ((x1, v1) :: (x2, v2) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

theorem evalExprN_call0_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

theorem evalExprN_call1_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 hm ∧
      EvalFnN world d' name [v0] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, hm, hlt, h0, hcal⟩

theorem evalExprN_call2_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 hm ∧
      EvalFnN world d' name [v0, v1] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1
  exact ⟨d', _, _, _, hm, hlt, h0, h1, hcal⟩

theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 hm ∧
      EvalFnN world d' name [v0, v1, v2] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  exact ⟨d', _, _, _, _, _, hm, hlt, h0, h1, h2, hcal⟩

theorem evalExprN_match_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.matchValue scr arms) h r h') :
    ∃ v hm bs body,
      EvalExprN world d types locals scr h v hm ∧
      selectArm world types hm v arms = .ok (some (bs, body)) ∧
      EvalExprN world d types (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue hv hsel hb => exact ⟨_, _, _, _, hv, hsel, hb⟩

theorem evalExprN_match_lit_wild_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr b1 b2 : Aiur.Generic.Expr F} {c : F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.matchValue scr [(.literal c, b1), (.wildcard, b2)]) h r h') :
    ∃ v hm, EvalExprN world d types locals scr h v hm ∧
      ((v = .field c ∧ EvalExprN world d types locals b1 hm r h') ∨
       (v ≠ .field c ∧ EvalExprN world d types locals b2 hm r h')) := by
  obtain ⟨v, hm, bs, body, hscr, hsel, hbody⟩ := evalExprN_match_inv ev
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, hsel2⟩
  · cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
      split at hmatch
      · next hcx =>
        simp only [Except.ok.injEq, Option.some.injEq] at hmatch
        subst hmatch
        exact ⟨.field x, hm, hscr, .inl ⟨by rw [hcx], by simpa using hbody⟩⟩
      · simp at hmatch
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
  · have hne : v ≠ .field c := by
      intro hveq; subst hveq
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hnomatch
    rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨_, hsel3⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hmatch2
      subst hmatch2
      exact ⟨v, hm, hscr, .inr ⟨hne, by simpa using hbody⟩⟩
    · exact False.elim (selectArm_nil_inv hsel3)

theorem evalExprN_match_lit_lit_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr b1 b2 : Aiur.Generic.Expr F} {c1 c2 : F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.matchValue scr [(.literal c1, b1), (.literal c2, b2)]) h r h') :
    ∃ v hm, EvalExprN world d types locals scr h v hm ∧
      ((v = .field c1 ∧ EvalExprN world d types locals b1 hm r h') ∨
       (v = .field c2 ∧ c2 ≠ c1 ∧ EvalExprN world d types locals b2 hm r h')) := by
  obtain ⟨v, hm, bs, body, hscr, hsel, hbody⟩ := evalExprN_match_inv ev
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, hsel2⟩
  · cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
      split at hmatch
      · next hcx =>
        simp only [Except.ok.injEq, Option.some.injEq] at hmatch
        subst hmatch
        exact ⟨.field x, hm, hscr, .inl ⟨by rw [hcx], by simpa using hbody⟩⟩
      · simp at hmatch
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
  · have hne : v ≠ .field c1 := by
      intro hveq; subst hveq
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hnomatch
    rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨_, hsel3⟩
    · cases v with
      | field x =>
        simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch2
        split at hmatch2
        · next hcx =>
          simp only [Except.ok.injEq, Option.some.injEq] at hmatch2
          subst hmatch2
          have hne' : c2 ≠ c1 := fun heq => hne (by rw [← hcx, heq])
          exact ⟨.field x, hm, hscr, .inr ⟨by rw [← hcx], hne', by simpa using hbody⟩⟩
        · simp at hmatch2
      | tuple _ | ptr _ _ | construct _ _ _ =>
        simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch2
    · exact False.elim (selectArm_nil_inv hsel3)

theorem evalExprN_match_lit_only_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr b1 : Aiur.Generic.Expr F} {c1 : F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.matchValue scr [(.literal c1, b1)]) h r h') :
    ∃ hm, EvalExprN world d types locals scr h (.field c1) hm ∧
      EvalExprN world d types locals b1 hm r h' := by
  obtain ⟨v, hm, bs, body, hscr, hsel, hbody⟩ := evalExprN_match_inv ev
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨_, hsel2⟩
  · cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
      split at hmatch
      · next hcx =>
        simp only [Except.ok.injEq, Option.some.injEq] at hmatch
        subst hmatch
        rw [← hcx] at hscr
        exact ⟨hm, hscr, by simpa using hbody⟩
      · simp at hmatch
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmatch
  · exact False.elim (selectArm_nil_inv hsel2)

theorem ty_subst_nil_arr8 : (Generic.Ty.array .field 8).subst [] = .array .field 8 := by simp
theorem ty_subst_nil_field : (Generic.Ty.field).subst [] = .field := by simp

theorem evalExprN_store_listNil_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty} (hsub : elemTy.subst [] = elemTy)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [elemTy]) "Nil" [])) h r h') :
    let en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
    r = .ptr (.enum en) h.length ∧ h' = h ++ [.construct en "Nil" []] := by
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExprN_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs
    simp [instanceName, hsub]

theorem evalExprN_store_listCons_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty} (hsub : elemTy.subst [] = elemTy)
    {ehd etl : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [elemTy]) "Cons" [ehd, etl])) h r h') :
    let en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
    ∃ vhd vtl h1 hm,
      EvalExprN world d [] locals ehd h vhd h1 ∧
      EvalExprN world d [] locals etl h1 vtl hm ∧
      r = .ptr (.enum en) hm.length ∧
      h' = hm ++ [.construct en "Cons" [vhd, vtl]] := by
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExprN_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs with | cons hhd t1 =>
    cases t1 with | cons htl t2 =>
    cases t2
    exact ⟨_, _, _, _, hhd, htl, by simp [instanceName, hsub], by simp [instanceName, hsub]⟩

/-- Generic `Lists::Node<elemTy>` pattern-match inversion against `RepList`:
handles BOTH `LRep` (`Limbs`) and `ByteStreamRel` (`Bytes::Stream`) uniformly. -/
theorem evalExprN_match_list_inv {α : Type} {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty}
    {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {ptr : SourceValue F} {scr bNil bCons : Aiur.Generic.Expr F}
    {hdv tlv : String} {h hm h' : Heap F} {r : SourceValue F}
    (hscr : EvalExprN world d [] locals scr h ptr hm)
    (hrep : Aiur.Library.List.RepList
      (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R hm xs ptr)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load scr)
        [(.construct (.named "Lists::Node" [elemTy]) "Nil" [], bNil),
         (.construct (.named "Lists::Node" [elemTy]) "Cons" [.bind hdv, .bind tlv], bCons)])
      h r h')
    (hdet : ∀ hm' ptr', EvalExprN world d [] locals scr h ptr' hm' → ptr' = ptr ∧ hm' = hm) :
    (xs = [] ∧ EvalExprN world d [] locals bNil hm r h') ∨
    (∃ hd tl vhd vtl, xs = hd :: tl ∧ R hm hd vhd ∧
      Aiur.Library.List.RepList
        (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R hm tl vtl ∧
      EvalExprN world d [] ((hdv, vhd) :: (tlv, vtl) :: locals) bCons hm r h') := by
  set en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
  have hctor : constructorName [] (.named "Lists::Node" [elemTy]) = en := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, en]
  obtain ⟨v, hm', bs, body, evLoad, hsel, evBody⟩ := evalExprN_match_inv ev
  obtain ⟨ptr', evScr, hload⟩ := evalExprN_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := hdet hm' ptr' evScr
  cases hrep with
  | @nil addr hcell =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hmatch
      subst hmatch
      exact .inl ⟨rfl, by simpa using evBody⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hnomatch
  | @cons hd tl addr vhd vtl hcell hhd htl =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
    · rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨hnomatch2, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hmatch2
        subst hmatch2
        exact .inr ⟨hd, tl, vhd, vtl, rfl, hhd, htl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hnomatch2

/-- Specialization of `evalExprN_match_list_inv` when the scrutinee is a local variable `varName`. -/
theorem evalExprN_match_list_var_inv {α : Type} {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty}
    {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {ptr : SourceValue F} {varName hdv tlv : String}
    {bNil bCons : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == varName) = some (varName, ptr))
    (hrep : Aiur.Library.List.RepList
      (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R h xs ptr)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load (.var varName))
        [(.construct (.named "Lists::Node" [elemTy]) "Nil" [], bNil),
         (.construct (.named "Lists::Node" [elemTy]) "Cons" [.bind hdv, .bind tlv], bCons)])
      h r h') :
    (xs = [] ∧ EvalExprN world d [] locals bNil h r h') ∨
    (∃ hd tl vhd vtl, xs = hd :: tl ∧ R h hd vhd ∧
      Aiur.Library.List.RepList
        (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R h tl vtl ∧
      EvalExprN world d [] ((hdv, vhd) :: (tlv, vtl) :: locals) bCons h r h') :=
  evalExprN_match_list_inv (.var hlook) hrep ev
    (fun _ _ evv => (evalExprN_var_eq hlook evv).imp Eq.symm Eq.symm)

/-- `Lists::Node` Nil-vs-wildcard match inversion on a local variable `varName`. -/
theorem evalExprN_match_list_nil_wild_var_inv {α : Type} {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty}
    {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {ptr : SourceValue F} {varName : String}
    {bNil bWild : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == varName) = some (varName, ptr))
    (hrep : Aiur.Library.List.RepList
      (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R h xs ptr)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load (.var varName))
        [(.construct (.named "Lists::Node" [elemTy]) "Nil" [], bNil),
         (.wildcard, bWild)])
      h r h') :
    (xs = [] ∧ EvalExprN world d [] locals bNil h r h') ∨
    (xs ≠ [] ∧ EvalExprN world d [] locals bWild h r h') := by
  set en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
  have hctor : constructorName [] (.named "Lists::Node" [elemTy]) = en := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, en]
  obtain ⟨v, hm', bs, body, evLoad, hsel, evBody⟩ := evalExprN_match_inv ev
  obtain ⟨ptr', evVar, hload⟩ := evalExprN_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hlook evVar
  cases hrep with
  | @nil addr hcell =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hmatch
      subst hmatch
      exact .inl ⟨rfl, by simpa using evBody⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hnomatch
  | @cons hd tl addr vhd vtl hcell _ _ =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
    · rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨_, hsel3⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at hmatch2
        subst hmatch2
        exact .inr ⟨List.cons_ne_nil _ _, by simpa using evBody⟩
      · exact False.elim (selectArm_nil_inv hsel3)

/-- `Lists::Node` Cons-only match inversion on a local variable `varName`. -/
theorem evalExprN_match_list_cons_only_var_inv {α : Type} {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty}
    {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {ptr : SourceValue F} {varName hdv tlv : String}
    {bCons : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == varName) = some (varName, ptr))
    (hrep : Aiur.Library.List.RepList
      (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R h xs ptr)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load (.var varName))
        [(.construct (.named "Lists::Node" [elemTy]) "Cons" [.bind hdv, .bind tlv], bCons)])
      h r h') :
    ∃ hd tl vhd vtl, xs = hd :: tl ∧ R h hd vhd ∧
      Aiur.Library.List.RepList
        (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R h tl vtl ∧
      EvalExprN world d [] ((hdv, vhd) :: (tlv, vtl) :: locals) bCons h r h' := by
  set en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
  have hctor : constructorName [] (.named "Lists::Node" [elemTy]) = en := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, en]
  obtain ⟨v, hm', bs, body, evLoad, hsel, evBody⟩ := evalExprN_match_inv ev
  obtain ⟨ptr', evVar, hload⟩ := evalExprN_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hlook evVar
  cases hrep with
  | @nil addr hcell =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
    · exact False.elim (selectArm_nil_inv hsel2)
  | @cons hd tl addr vhd vtl hcell hhd htl =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hmatch
      subst hmatch
      exact ⟨hd, tl, vhd, vtl, rfl, hhd, htl, by simpa using evBody⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hnomatch

/-- `Lists::Node` Nil-only match inversion on a local variable `varName`. -/
theorem evalExprN_match_list_nil_only_var_inv {α : Type} {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty}
    {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {ptr : SourceValue F} {varName : String}
    {bNil : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == varName) = some (varName, ptr))
    (hrep : Aiur.Library.List.RepList
      (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol R h xs ptr)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load (.var varName))
        [(.construct (.named "Lists::Node" [elemTy]) "Nil" [], bNil)])
      h r h') :
    xs = [] ∧ EvalExprN world d [] locals bNil h r h' := by
  set en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
  have hctor : constructorName [] (.named "Lists::Node" [elemTy]) = en := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, en]
  obtain ⟨v, hm', bs, body, evLoad, hsel, evBody⟩ := evalExprN_match_inv ev
  obtain ⟨ptr', evVar, hload⟩ := evalExprN_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hlook evVar
  cases hrep with
  | @nil addr hcell =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hmatch
      subst hmatch
      exact ⟨rfl, by simpa using evBody⟩
    · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind, pure, Except.pure] at hnomatch
  | @cons _ _ addr _ _ hcell _ _ =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
    · exact False.elim (selectArm_nil_inv hsel2)

end EvalNHelpers

/-! ## Section 2: Standalone Formal Aiur Module `KernelPrim` (`kernelPrimModule`) -/

section KernelPrimBodies

private def mulE (a b : Expr) : Expr := .binary .mul a b

private def listNilE (elemTy : Lower.Ty) : Expr :=
  .store (.construct "Lists::Node" (some [elemTy]) "Nil" [])

private def listConsE (elemTy : Lower.Ty) (hd tl : Expr) : Expr :=
  .store (.construct "Lists::Node" (some [elemTy]) "Cons" [hd, tl])

private def listNilP (elemTy : Lower.Ty) : Pat :=
  .construct (.named "Lists::Node" [elemTy]) "Nil" []

private def listConsP (elemTy : Lower.Ty) (hd tl : String) : Pat :=
  .construct (.named "Lists::Node" [elemTy]) "Cons" [.bind hd, .bind tl]

private def listConsWildP (elemTy : Lower.Ty) : Pat :=
  .construct (.named "Lists::Node" [elemTy]) "Cons" [.wildcard, .wildcard]

/-- `KernelPrim::u64_byte(b: Field) -> UInt64::U64`: checked small 64-bit word `[b, 0, ..., 0]`. -/
def kpU64ByteBody : Expr :=
  letE "z" (callE "UInt8::from_field" [litE 0]) <|
  .array [callE "UInt8::from_field" [vE "b"], vE "z", vE "z", vE "z", vE "z", vE "z", vE "z", vE "z"]

/-- `KernelPrim::klimbs_nil() -> Limbs`. -/
def kpKlimbsNilBody (limbTy : Lower.Ty) : Expr := listNilE limbTy

/-- `KernelPrim::klimbs_cons(w: UInt64::U64, rest: Limbs) -> Limbs`. -/
def kpKlimbsConsBody (limbTy : Lower.Ty) : Expr := listConsE limbTy (vE "w") (vE "rest")

/-- `KernelPrim::klimbs_step(x: Limbs) -> (Field, UInt64::U64, Limbs)`. -/
def kpKlimbsStepBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "x"))
    [(listNilP limbTy, .tuple [litE 0, callE (qual "u64_byte") [litE 0], vE "x"]),
     (listConsP limbTy "w" "rest", .tuple [litE 1, vE "w", vE "rest"])]

/-- `KernelPrim::klimbs_is_zero(x: Limbs) -> Field`. -/
def kpKlimbsIsZeroBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "x"))
    [(listNilP limbTy, litE 1),
     (listConsP limbTy "limb" "rest",
      matchE (callE "UInt64::is_zero" [vE "limb"])
        [(.literal 1, callE (qual "klimbs_is_zero") [vE "rest"]),
         (.literal 0, litE 0)])]

/-- `KernelPrim::klimbs_normalize(n: Limbs) -> Limbs`. -/
def kpKlimbsNormalizeBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "n"))
    [(listNilP limbTy, listNilE limbTy),
     (listConsP limbTy "limb" "rest",
      letE "nr" (callE (qual "klimbs_normalize") [vE "rest"]) <|
      matchE (.load (vE "nr"))
        [(listNilP limbTy,
          matchE (callE "UInt64::is_zero" [vE "limb"])
            [(.literal 1, listNilE limbTy),
             (.literal 0, listConsE limbTy (vE "limb") (listNilE limbTy))]),
         (.wildcard, listConsE limbTy (vE "limb") (vE "nr"))])]

/-- `KernelPrim::klimbs_succ(n: Limbs) -> Limbs`. -/
def kpKlimbsSuccBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "n"))
    [(listNilP limbTy, listConsE limbTy (callE (qual "u64_byte") [litE 1]) (listNilE limbTy)),
     (listConsP limbTy "limb" "rest",
      .letValue (.tuple [.bind "sum", .bind "carry"])
        (callE "UInt64::add" [vE "limb", callE (qual "u64_byte") [litE 1]]) <|
      matchE (callE "UInt8::to_field" [vE "carry"])
        [(.literal 0, listConsE limbTy (vE "sum") (vE "rest")),
         (.wildcard, listConsE limbTy (vE "sum") (callE (qual "klimbs_succ") [vE "rest"]))])]

/-- `KernelPrim::klimbs_add_carry(a b: Limbs, carry: Field) -> Limbs`. -/
def kpKlimbsAddCarryBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy,
      matchE (vE "carry")
        [(.literal 0, vE "b"),
         (.wildcard, callE (qual "klimbs_succ") [vE "b"])]),
     (listConsP limbTy "la" "ra",
      matchE (.load (vE "b"))
        [(listNilP limbTy,
          matchE (vE "carry")
            [(.literal 0, vE "a"),
             (.wildcard, callE (qual "klimbs_succ") [vE "a"])]),
         (listConsP limbTy "lb" "rb",
          .letValue (.tuple [.bind "sum1", .bind "c1"]) (callE "UInt64::add" [vE "la", vE "lb"]) <|
          matchE (vE "carry")
            [(.literal 0,
              listConsE limbTy (vE "sum1")
                (callE (qual "klimbs_add_carry")
                  [vE "ra", vE "rb", callE "UInt8::to_field" [vE "c1"]])),
             (.wildcard,
              .letValue (.tuple [.bind "sum2", .bind "c2"])
                (callE "UInt64::add" [vE "sum1", callE (qual "u64_byte") [litE 1]]) <|
              letE "tc" (addE (callE "UInt8::to_field" [vE "c1"]) (callE "UInt8::to_field" [vE "c2"])) <|
              listConsE limbTy (vE "sum2")
                (callE (qual "klimbs_add_carry") [vE "ra", vE "rb", vE "tc"]))])])]

/-- `KernelPrim::klimbs_add(a b: Limbs) -> Limbs`. -/
def kpKlimbsAddBody (qual : String → String) : Expr :=
  callE (qual "klimbs_add_carry") [vE "a", vE "b", litE 0]

/-- `KernelPrim::klimbs_sub_borrow(a b: Limbs, borrow: Field) -> (Limbs, Field)`. -/
def kpKlimbsSubBorrowBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy,
      matchE (.load (vE "b"))
        [(listNilP limbTy, .tuple [listNilE limbTy, vE "borrow"]),
         (listConsP limbTy "_lb" "_rb",
          matchE (callE (qual "klimbs_is_zero") [vE "b"])
            [(.literal 1, .tuple [listNilE limbTy, vE "borrow"]),
             (.wildcard, .tuple [listNilE limbTy, litE 1])])]),
     (listConsP limbTy "la" "ra",
      matchE (.load (vE "b"))
        [(listNilP limbTy,
          matchE (vE "borrow")
            [(.literal 0, .tuple [vE "a", litE 0]),
             (.wildcard,
              .letValue (.tuple [.bind "diff", .bind "br"])
                (callE "UInt64::sub_with_borrow" [vE "la", callE (qual "u64_byte") [litE 1]]) <|
              .letValue (.tuple [.bind "rr", .bind "br2"])
                (callE (qual "klimbs_sub_borrow") [vE "ra", listNilE limbTy, vE "br"]) <|
              .tuple [listConsE limbTy (vE "diff") (vE "rr"), vE "br2"])]),
         (listConsP limbTy "lb" "rb",
          .letValue (.tuple [.bind "d1", .bind "br1"])
            (callE "UInt64::sub_with_borrow" [vE "la", vE "lb"]) <|
          matchE (vE "borrow")
            [(.literal 0,
              .letValue (.tuple [.bind "rr", .bind "bf"])
                (callE (qual "klimbs_sub_borrow") [vE "ra", vE "rb", vE "br1"]) <|
              .tuple [listConsE limbTy (vE "d1") (vE "rr"), vE "bf"]),
             (.wildcard,
              .letValue (.tuple [.bind "d2", .bind "br2"])
                (callE "UInt64::sub_with_borrow" [vE "d1", callE (qual "u64_byte") [litE 1]]) <|
              letE "tot" (addE (vE "br1") (vE "br2")) <|
              .letValue (.tuple [.bind "rr", .bind "bf"])
                (callE (qual "klimbs_sub_borrow") [vE "ra", vE "rb", vE "tot"]) <|
              .tuple [listConsE limbTy (vE "d2") (vE "rr"), vE "bf"])])])]

/-- `KernelPrim::klimbs_sub(a b: Limbs) -> Limbs`. -/
def kpKlimbsSubBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "res", .bind "br"])
    (callE (qual "klimbs_sub_borrow") [vE "a", vE "b", litE 0]) <|
  matchE (vE "br")
    [(.literal 1, listNilE limbTy),
     (.literal 0, callE (qual "klimbs_normalize") [vE "res"])]

/-- `KernelPrim::klimbs_dec(a: Limbs) -> Limbs`. -/
def kpKlimbsDecBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "one" (listConsE limbTy (callE (qual "u64_byte") [litE 1]) (listNilE limbTy)) <|
  callE (qual "klimbs_sub") [vE "a", vE "one"]

/-- `KernelPrim::klimbs_le(a b: Limbs) -> Field`. -/
def kpKlimbsLeBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "res", .bind "br"])
    (callE (qual "klimbs_sub_borrow") [vE "a", vE "b", litE 0]) <|
  matchE (vE "br")
    [(.literal 1, litE 1),
     (.wildcard, callE (qual "klimbs_is_zero") [vE "res"])]

/-- `KernelPrim::klimbs_lt(a b: Limbs) -> Field`: returns `1` iff `a < b`, else `0`. -/
def kpKlimbsLtBody (qual : String → String) : Expr :=
  subE (litE 1) (callE (qual "klimbs_le") [vE "b", vE "a"])

/-- `KernelPrim::klimbs_eq_canon(a b: Limbs) -> Field`: structural equality on canonical limbs. -/
def kpKlimbsEqCanonBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy,
      matchE (.load (vE "b"))
        [(listNilP limbTy, litE 1),
         (.wildcard, litE 0)]),
     (listConsP limbTy "la" "ra",
      matchE (.load (vE "b"))
        [(listNilP limbTy, litE 0),
         (listConsP limbTy "lb" "rb",
          matchE (callE "UInt64::eq" [vE "la", vE "lb"])
            [(.literal 1, callE (qual "klimbs_eq_canon") [vE "ra", vE "rb"]),
             (.literal 0, litE 0)])])]

/-- `KernelPrim::klimbs_beq(a b: Limbs) -> Field`: value equality on arbitrary limbs. -/
def kpKlimbsBeqBody (qual : String → String) : Expr :=
  callE (qual "klimbs_eq_canon")
    [callE (qual "klimbs_normalize") [vE "a"], callE (qual "klimbs_normalize") [vE "b"]]

/-- `KernelPrim::klimbs_mul_single(a_limb: U64, b: Limbs, carry: U64) -> Limbs`. -/
def kpKlimbsMulSingleBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "b"))
    [(listNilP limbTy,
      matchE (callE "UInt64::is_zero" [vE "carry"])
        [(.literal 1, listNilE limbTy),
         (.literal 0, listConsE limbTy (vE "carry") (listNilE limbTy))]),
     (listConsP limbTy "b_limb" "rest",
      .letValue (.tuple [.bind "lo", .bind "hi"])
        (callE "UInt64::mul" [vE "a_limb", vE "b_limb"]) <|
      .letValue (.tuple [.bind "sum", .bind "cout"])
        (callE "UInt64::add" [vE "lo", vE "carry"]) <|
      matchE (callE "UInt8::to_field" [vE "cout"])
        [(.literal 0,
          listConsE limbTy (vE "sum")
            (callE (qual "klimbs_mul_single") [vE "a_limb", vE "rest", vE "hi"])),
         (.wildcard,
          .letValue (.tuple [.bind "hi1", .wildcard])
            (callE "UInt64::add" [vE "hi", callE (qual "u64_byte") [litE 1]]) <|
          listConsE limbTy (vE "sum")
            (callE (qual "klimbs_mul_single") [vE "a_limb", vE "rest", vE "hi1"]))])]

/-- `KernelPrim::klimbs_mul(a b: Limbs) -> Limbs`: strips leading zero limbs on BOTH `b` and `a`
so shifting or multiplying by `2^(64k)` skips `O(k)` redundant `mul_single` + `klimbs_add` work. -/
def kpKlimbsMulBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "b"))
    [(listNilP limbTy, vE "b"),
     (listConsP limbTy "b_limb" "b_rest",
      matchE (callE "UInt64::is_zero" [vE "b_limb"])
        [(.literal 1,
          letE "hi" (callE (qual "klimbs_mul") [vE "a", vE "b_rest"]) <|
          matchE (.load (vE "hi"))
            [(listNilP limbTy, vE "hi"),
             (.wildcard, listConsE limbTy (callE (qual "u64_byte") [litE 0]) (vE "hi"))]),
         (.literal 0,
          matchE (.load (vE "a"))
            [(listNilP limbTy, vE "a"),
             (listConsP limbTy "a_limb" "rest",
              letE "hi" (callE (qual "klimbs_mul") [vE "rest", vE "b"]) <|
              matchE (callE "UInt64::is_zero" [vE "a_limb"])
                [(.literal 1,
                  matchE (.load (vE "hi"))
                    [(listNilP limbTy, vE "hi"),
                     (.wildcard, listConsE limbTy (callE (qual "u64_byte") [litE 0]) (vE "hi"))]),
                 (.literal 0,
                  letE "prod"
                    (matchE (callE "UInt64::eq" [vE "a_limb", callE (qual "u64_byte") [litE 1]])
                      [(.literal 1, vE "b"),
                       (.literal 0,
                        callE (qual "klimbs_mul_single") [vE "a_limb", vE "b", callE (qual "u64_byte") [litE 0]])]) <|
                  matchE (.load (vE "hi"))
                    [(listNilP limbTy, vE "prod"),
                     (.wildcard,
                      letE "shifted" (listConsE limbTy (callE (qual "u64_byte") [litE 0]) (vE "hi")) <|
                      callE (qual "klimbs_add") [vE "prod", vE "shifted"])])])])])]

/-- `KernelPrim::divide_grow(a b: Limbs) -> (Limbs, Limbs)` (for `b > 0`). -/
def kpDivideGrowBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (callE (qual "klimbs_le") [vE "b", vE "a"])
    [(.literal 0, .tuple [listNilE limbTy, vE "a"]),
     (.wildcard,
      .letValue (.tuple [.bind "q", .bind "r"])
        (callE (qual "divide_grow") [vE "a", callE (qual "klimbs_add") [vE "b", vE "b"]]) <|
      letE "q2" (callE (qual "klimbs_add") [vE "q", vE "q"]) <|
      matchE (callE (qual "klimbs_le") [vE "b", vE "r"])
        [(.literal 0, .tuple [vE "q2", vE "r"]),
         (.wildcard, .tuple [callE (qual "klimbs_succ") [vE "q2"], callE (qual "klimbs_sub") [vE "r", vE "b"]])])]

/-- `KernelPrim::ordinary_div_mod(a b: Limbs) -> (Limbs, Limbs)`. -/
def kpOrdinaryDivModBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "an" (callE (qual "klimbs_normalize") [vE "a"]) <|
  letE "bn" (callE (qual "klimbs_normalize") [vE "b"]) <|
  matchE (callE (qual "klimbs_is_zero") [vE "bn"])
    [(.literal 1, .tuple [listNilE limbTy, vE "an"]),
     (.wildcard, callE (qual "divide_grow") [vE "an", vE "bn"])]

/-- `KernelPrim::klimbs_div_mod(a b: Limbs) -> (Limbs, Limbs)`: canonical Euclidean division. -/
def kpKlimbsDivModBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "qh", .bind "rh"]) (callE (qual "ordinary_div_mod") [vE "a", vE "b"]) <|
  letE "q" (callE (qual "klimbs_normalize") [vE "qh"]) <|
  letE "r" (callE (qual "klimbs_normalize") [vE "rh"]) <|
  letE "qb" (callE (qual "klimbs_mul") [vE "q", vE "b"]) <|
  letE "lhs" (callE (qual "klimbs_normalize") [callE (qual "klimbs_add") [vE "qb", vE "r"]]) <|
  letE "rhs" (callE (qual "klimbs_normalize") [vE "a"]) <|
  seqE (.builtin (.assertEq (assertion "klimbs_div_mod: q*b + r != a"))
    [callE (qual "klimbs_eq_canon") [vE "lhs", vE "rhs"], litE 1]) <|
  matchE (callE (qual "klimbs_is_zero") [vE "b"])
    [(.literal 1,
      seqE (.builtin (.assertEq (assertion "klimbs_div_mod: div by zero quotient != 0"))
        [callE (qual "klimbs_is_zero") [vE "q"], litE 1]) <|
      .tuple [vE "q", vE "r"]),
     (.literal 0,
      seqE (.builtin (.assertEq (assertion "klimbs_div_mod: remainder >= divisor"))
        [callE (qual "klimbs_le") [callE (qual "klimbs_succ") [vE "r"], vE "b"], litE 1]) <|
      .tuple [vE "q", vE "r"])]

/-- `KernelPrim::klimbs_div(a b: Limbs) -> Limbs`. -/
def kpKlimbsDivBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "q", .wildcard]) (callE (qual "klimbs_div_mod") [vE "a", vE "b"]) (vE "q")

/-- `KernelPrim::klimbs_mod(a b: Limbs) -> Limbs`. -/
def kpKlimbsModBody (qual : String → String) : Expr :=
  .letValue (.tuple [.wildcard, .bind "r"]) (callE (qual "klimbs_div_mod") [vE "a", vE "b"]) (vE "r")

/-- `KernelPrim::klimbs_gcd(a b: Limbs) -> Limbs`. -/
def kpKlimbsGcdBody (qual : String → String) : Expr :=
  matchE (callE (qual "klimbs_is_zero") [vE "b"])
    [(.literal 1, vE "a"),
     (.literal 0, callE (qual "klimbs_gcd") [vE "b", callE (qual "klimbs_mod") [vE "a", vE "b"]])]

/-- `KernelPrim::klimbs_pow(base exp: Limbs) -> Limbs`: short-circuits `exp == 1` (`half == 0`)
to avoid a wasted final `base * base` squaring at double limb width. -/
def kpKlimbsPowBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (callE (qual "klimbs_is_zero") [vE "exp"])
    [(.literal 1, listConsE limbTy (callE (qual "u64_byte") [litE 1]) (listNilE limbTy)),
     (.literal 0,
      letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
      .letValue (.tuple [.bind "half", .bind "r"]) (callE (qual "klimbs_div_mod") [vE "exp", vE "two"]) <|
      matchE (callE (qual "klimbs_is_zero") [vE "half"])
        [(.literal 1, vE "base"),
         (.literal 0,
          letE "sq" (callE (qual "klimbs_pow")
            [callE (qual "klimbs_normalize") [callE (qual "klimbs_mul") [vE "base", vE "base"]],
             callE (qual "klimbs_normalize") [vE "half"]]) <|
          matchE (callE (qual "klimbs_is_zero") [vE "r"])
            [(.literal 1, vE "sq"),
             (.literal 0, callE (qual "klimbs_mul") [vE "base", vE "sq"])])])]

/-- `KernelPrim::klimbs_land(a b: Limbs) -> Limbs`. -/
def kpKlimbsLandBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy, listNilE limbTy),
     (listConsP limbTy "la" "ra",
      matchE (.load (vE "b"))
        [(listNilP limbTy, listNilE limbTy),
         (listConsP limbTy "lb" "rb",
          listConsE limbTy (callE "UInt64::and" [vE "la", vE "lb"])
            (callE (qual "klimbs_land") [vE "ra", vE "rb"]))])]

/-- `KernelPrim::klimbs_lor(a b: Limbs) -> Limbs`. -/
def kpKlimbsLorBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy, vE "b"),
     (listConsP limbTy "la" "ra",
      matchE (.load (vE "b"))
        [(listNilP limbTy, vE "a"),
         (listConsP limbTy "lb" "rb",
          listConsE limbTy (callE "UInt64::or" [vE "la", vE "lb"])
            (callE (qual "klimbs_lor") [vE "ra", vE "rb"]))])]

/-- `KernelPrim::klimbs_xor(a b: Limbs) -> Limbs`. -/
def kpKlimbsXorBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy, vE "b"),
     (listConsP limbTy "la" "ra",
      matchE (.load (vE "b"))
        [(listNilP limbTy, vE "a"),
         (listConsP limbTy "lb" "rb",
          listConsE limbTy (callE "UInt64::xor" [vE "la", vE "lb"])
            (callE (qual "klimbs_xor") [vE "ra", vE "rb"]))])]

/-- `KernelPrim::klimbs_shl(a n: Limbs) -> Limbs`. -/
def kpKlimbsShlBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
  callE (qual "klimbs_mul") [callE (qual "klimbs_pow") [vE "two", vE "n"], vE "a"]

/-- `KernelPrim::klimbs_shr(a n: Limbs) -> Limbs`. -/
def kpKlimbsShrBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
  callE (qual "klimbs_div") [vE "a", callE (qual "klimbs_pow") [vE "two", vE "n"]]

/-- `KernelPrim::klimbs_of_u64(w: UInt64::U64) -> Limbs`. -/
def kpKlimbsOfU64Body (limbTy : Lower.Ty) : Expr :=
  matchE (callE "UInt64::is_zero" [vE "w"])
    [(.literal 1, listNilE limbTy),
     (.literal 0, listConsE limbTy (vE "w") (listNilE limbTy))]

/-- `KernelPrim::klimbs_to_u64(x: Limbs) -> UInt64::U64` (requires `x < 2^64`). -/
def kpKlimbsToU64Body (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "n" (callE (qual "klimbs_normalize") [vE "x"]) <|
  matchE (.load (vE "n"))
    [(listNilP limbTy, callE (qual "u64_byte") [litE 0]),
     (listConsP limbTy "limb" "rest",
      matchE (.load (vE "rest"))
        [(listNilP limbTy, vE "limb")])]

/-- `KernelPrim::klimbs_of_field(x: Field) -> Limbs` (enforces `x < 2^56`). -/
def kpKlimbsOfFieldBody (qual : String → String) : Expr :=
  callE (qual "klimbs_of_u64") [callE "UInt64::from_field" [vE "x"]]

/-- `KernelPrim::klimbs_to_field(x: Limbs) -> Field` (enforces `x < 2^56`). -/
def kpKlimbsToFieldBody (qual : String → String) : Expr :=
  callE "UInt64::to_field" [callE (qual "klimbs_to_u64") [vE "x"]]

/-- `KernelPrim::klimbs_of_u32(w: UInt32::U32) -> Limbs`: zero-hint `UInt32 → Limbs`. -/
def kpKlimbsOfU32Body (qual : String → String) : Expr :=
  letE "b" (callE "UInt32::to_bytes" [vE "w"]) <|
  letE "z" (callE "UInt8::from_field" [litE 0]) <|
  callE (qual "klimbs_of_u64")
    [.array [.index (vE "b") 0, .index (vE "b") 1, .index (vE "b") 2, .index (vE "b") 3,
             vE "z", vE "z", vE "z", vE "z"]]

/-- `KernelPrim::klimbs_to_u32(x: Limbs) -> UInt32::U32` (enforces `x < 2^32`). -/
def kpKlimbsToU32Body (qual : String → String) : Expr :=
  letE "w" (callE (qual "klimbs_to_u64") [vE "x"]) <|
  seqE (.builtin (.assertEq (assertion "klimbs_to_u32: byte 4 nonzero"))
    [callE "UInt8::to_field" [.index (vE "w") 4], litE 0]) <|
  seqE (.builtin (.assertEq (assertion "klimbs_to_u32: byte 5 nonzero"))
    [callE "UInt8::to_field" [.index (vE "w") 5], litE 0]) <|
  seqE (.builtin (.assertEq (assertion "klimbs_to_u32: byte 6 nonzero"))
    [callE "UInt8::to_field" [.index (vE "w") 6], litE 0]) <|
  seqE (.builtin (.assertEq (assertion "klimbs_to_u32: byte 7 nonzero"))
    [callE "UInt8::to_field" [.index (vE "w") 7], litE 0]) <|
  callE "UInt32::from_bytes"
    [.array [.index (vE "w") 0, .index (vE "w") 1, .index (vE "w") 2, .index (vE "w") 3]]

/-- `KernelPrim::klimbs_low_u64(x: Limbs) -> UInt64::U64`: O(1) modular `x % 2^64`. -/
def kpKlimbsLowU64Body (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "x"))
    [(listNilP limbTy, callE (qual "u64_byte") [litE 0]),
     (listConsP limbTy "limb" "rest", vE "limb")]

/-- `KernelPrim::klimbs_low_u32(x: Limbs) -> UInt32::U32`: O(1) modular `x % 2^32`. -/
def kpKlimbsLowU32Body (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "x"))
    [(listNilP limbTy,
      letE "z" (callE "UInt8::from_field" [litE 0]) <|
      callE "UInt32::from_bytes" [.array [vE "z", vE "z", vE "z", vE "z"]]),
     (listConsP limbTy "limb" "rest",
      callE "UInt32::from_bytes"
        [.array [.index (vE "limb") 0, .index (vE "limb") 1,
                 .index (vE "limb") 2, .index (vE "limb") 3]])]

/-- `KernelPrim::klimbs_low_u16(x: Limbs) -> Field`: O(1) modular `x % 2^16`. -/
def kpKlimbsLowU16Body (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "x"))
    [(listNilP limbTy, litE 0),
     (listConsP limbTy "limb" "rest",
      addE (callE "UInt8::to_field" [.index (vE "limb") 0])
        (mulE (litE 256) (callE "UInt8::to_field" [.index (vE "limb") 1])))]

/-- `KernelPrim::klimbs_low_u8(x: Limbs) -> Field`: O(1) modular `x % 256`. -/
def kpKlimbsLowU8Body (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "x"))
    [(listNilP limbTy, litE 0),
     (listConsP limbTy "limb" "rest",
      callE "UInt8::to_field" [.index (vE "limb") 0])]

/-! ### Signed `Int` Multi-Limb Chip Bodies (`(Field, Limbs)`) -/

/-- `KernelPrim::int_norm(s: Field, m: Limbs) -> (Field, Limbs)`. -/
def kpIntNormBody (qual : String → String) : Expr :=
  letE "mag" (callE (qual "klimbs_normalize") [vE "m"]) <|
  letE "neg" (mulE (vE "s") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "mag"]))) <|
  .tuple [vE "neg", vE "mag"]

/-- `KernelPrim::int_neg(a: (Field, Limbs)) -> (Field, Limbs)`. -/
def kpIntNegBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "s", .bind "m"]) (vE "a") <|
  callE (qual "int_norm") [subE (litE 1) (vE "s"), vE "m"]

/-- `KernelPrim::int_nat_abs(a: (Field, Limbs)) -> Limbs`. -/
def kpIntNatAbsBody (qual : String → String) : Expr :=
  .letValue (.tuple [.wildcard, .bind "m"]) (vE "a") <|
  callE (qual "klimbs_normalize") [vE "m"]

/-- `KernelPrim::int_add(a b: (Field, Limbs)) -> (Field, Limbs)`. -/
def kpIntAddBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  .letValue (.tuple [.bind "sb", .bind "mb"]) (vE "b") <|
  matchE (subE (vE "sa") (vE "sb"))
    [(.literal 0, callE (qual "int_norm") [vE "sa", callE (qual "klimbs_add") [vE "ma", vE "mb"]]),
     (.wildcard,
      matchE (callE (qual "klimbs_le") [vE "ma", vE "mb"])
        [(.literal 1, callE (qual "int_norm") [vE "sb", callE (qual "klimbs_sub") [vE "mb", vE "ma"]]),
         (.wildcard, callE (qual "int_norm") [vE "sa", callE (qual "klimbs_sub") [vE "ma", vE "mb"]])])]

/-- `KernelPrim::int_sub(a b: (Field, Limbs)) -> (Field, Limbs)`. -/
def kpIntSubBody (qual : String → String) : Expr :=
  callE (qual "int_add") [vE "a", callE (qual "int_neg") [vE "b"]]

/-- `KernelPrim::int_mul(a b: (Field, Limbs)) -> (Field, Limbs)`. -/
def kpIntMulBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  .letValue (.tuple [.bind "sb", .bind "mb"]) (vE "b") <|
  letE "sx" (subE (addE (vE "sa") (vE "sb")) (mulE (mulE (litE 2) (vE "sa")) (vE "sb"))) <|
  letE "s1" (mulE (vE "sx") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "ma"]))) <|
  letE "s2" (mulE (vE "s1") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "mb"]))) <|
  callE (qual "int_norm") [vE "s2", callE (qual "klimbs_mul") [vE "ma", vE "mb"]]

/-- `KernelPrim::int_emod(a b: (Field, Limbs)) -> (Field, Limbs)`. -/
def kpIntEmodBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  .letValue (.tuple [.wildcard, .bind "mb"]) (vE "b") <|
  matchE (callE (qual "klimbs_is_zero") [vE "mb"])
    [(.literal 1, callE (qual "int_norm") [vE "sa", vE "ma"]),
     (.wildcard,
      letE "r0" (callE (qual "klimbs_mod") [vE "ma", vE "mb"]) <|
      matchE (mulE (vE "sa") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "r0"])))
        [(.literal 1, callE (qual "int_norm") [litE 0, callE (qual "klimbs_sub") [vE "mb", vE "r0"]]),
         (.wildcard, callE (qual "int_norm") [litE 0, vE "r0"])])]

/-- `KernelPrim::int_ediv(a b: (Field, Limbs)) -> (Field, Limbs)`. -/
def kpIntEdivBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  .letValue (.tuple [.bind "sb", .bind "mb"]) (vE "b") <|
  matchE (callE (qual "klimbs_is_zero") [vE "mb"])
    [(.literal 1, callE (qual "int_norm") [litE 0, listNilE limbTy]),
     (.wildcard,
      letE "q0" (callE (qual "klimbs_div") [vE "ma", vE "mb"]) <|
      letE "r0" (callE (qual "klimbs_mod") [vE "ma", vE "mb"]) <|
      letE "q"
        (matchE (mulE (vE "sa") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "r0"])))
          [(.literal 1, callE (qual "klimbs_succ") [vE "q0"]),
           (.wildcard, vE "q0")]) <|
      letE "sx" (subE (addE (vE "sa") (vE "sb")) (mulE (mulE (litE 2) (vE "sa")) (vE "sb"))) <|
      callE (qual "int_norm")
        [mulE (vE "sx") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "q"])), vE "q"])]

/-- `KernelPrim::int_bmod(a: (Field, Limbs), m: Limbs) -> (Field, Limbs)`. -/
def kpIntBmodBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  matchE (callE (qual "klimbs_is_zero") [vE "m"])
    [(.literal 1, callE (qual "int_norm") [vE "sa", vE "ma"]),
     (.wildcard,
      letE "r0" (callE (qual "klimbs_mod") [vE "ma", vE "m"]) <|
      letE "r"
        (matchE (mulE (vE "sa") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "r0"])))
          [(.literal 1, callE (qual "klimbs_sub") [vE "m", vE "r0"]),
           (.wildcard, vE "r0")]) <|
      letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
      letE "half" (callE (qual "klimbs_div") [callE (qual "klimbs_succ") [vE "m"], vE "two"]) <|
      matchE (callE (qual "klimbs_le") [vE "half", vE "r"])
        [(.literal 1, callE (qual "int_norm") [litE 1, callE (qual "klimbs_sub") [vE "m", vE "r"]]),
         (.wildcard, callE (qual "int_norm") [litE 0, vE "r"])])]

/-- `KernelPrim::int_bdiv(a: (Field, Limbs), m: Limbs) -> (Field, Limbs)`. -/
def kpIntBdivBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  matchE (callE (qual "klimbs_is_zero") [vE "m"])
    [(.literal 1, callE (qual "int_norm") [litE 0, listNilE limbTy]),
     (.wildcard,
      letE "r0" (callE (qual "klimbs_mod") [vE "ma", vE "m"]) <|
      letE "r"
        (matchE (mulE (vE "sa") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "r0"])))
          [(.literal 1, callE (qual "klimbs_sub") [vE "m", vE "r0"]),
           (.wildcard, vE "r0")]) <|
      letE "q0" (callE (qual "klimbs_div") [vE "ma", vE "m"]) <|
      letE "qmag"
        (matchE (mulE (vE "sa") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "r0"])))
          [(.literal 1, callE (qual "klimbs_succ") [vE "q0"]),
           (.wildcard, vE "q0")]) <|
      letE "qsign" (mulE (vE "sa") (subE (litE 1) (callE (qual "klimbs_is_zero") [vE "qmag"]))) <|
      letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
      letE "half" (callE (qual "klimbs_div") [callE (qual "klimbs_succ") [vE "m"], vE "two"]) <|
      matchE (callE (qual "klimbs_le") [vE "half", vE "r"])
        [(.literal 0, callE (qual "int_norm") [vE "qsign", vE "qmag"]),
         (.wildcard,
          letE "one" (listConsE limbTy (callE (qual "u64_byte") [litE 1]) (listNilE limbTy)) <|
          callE (qual "int_add") [.tuple [vE "qsign", vE "qmag"], .tuple [litE 0, vE "one"]])])]

/-- `KernelPrim::int_pow(a: (Field, Limbs), e: Limbs) -> (Field, Limbs)`. -/
def kpIntPowBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "sa", .bind "ma"]) (vE "a") <|
  letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
  letE "odd" (subE (litE 1) (callE (qual "klimbs_is_zero") [callE (qual "klimbs_mod") [vE "e", vE "two"]])) <|
  callE (qual "int_norm") [mulE (vE "sa") (vE "odd"), callE (qual "klimbs_pow") [vE "ma", vE "e"]]

/-! ### Arbitrary-Width `BitVec` Chip Bodies -/

/-- `KernelPrim::bitvec_to_nat(w n: Limbs) -> Limbs`: `n % 2^w`. -/
def kpBitvecToNatBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
  letE "modulus" (callE (qual "klimbs_pow") [vE "two", vE "w"]) <|
  callE (qual "klimbs_mod") [vE "n", vE "modulus"]

/-- `KernelPrim::bitvec_ult(w lhs rhs: Limbs) -> Field`: `(lhs % 2^w < rhs % 2^w)`. -/
def kpBitvecUltBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
  letE "modulus" (callE (qual "klimbs_pow") [vE "two", vE "w"]) <|
  letE "ln" (callE (qual "klimbs_mod") [vE "lhs", vE "modulus"]) <|
  letE "rn" (callE (qual "klimbs_mod") [vE "rhs", vE "modulus"]) <|
  subE (litE 1) (callE (qual "klimbs_le") [vE "rn", vE "ln"])

/-! ### `String` / `Bytes::Stream` & UTF-8 Chip Bodies -/

/-- `KernelPrim::bytestream_eq(a b: Bytes::Stream) -> Field`. -/
def kpBytestreamEqBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP byteTy,
      matchE (.load (vE "b"))
        [(listNilP byteTy, litE 1),
         (.wildcard, litE 0)]),
     (listConsP byteTy "ba" "ra",
      matchE (.load (vE "b"))
        [(listNilP byteTy, litE 0),
         (listConsP byteTy "bb" "rb",
          matchE (subE (callE "UInt8::to_field" [vE "ba"]) (callE "UInt8::to_field" [vE "bb"]))
            [(.literal 0, callE (qual "bytestream_eq") [vE "ra", vE "rb"]),
             (.wildcard, litE 0)])])]

/-- `KernelPrim::bytestream_concat(a b: Bytes::Stream) -> Bytes::Stream`. -/
def kpBytestreamConcatBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP byteTy, vE "b"),
     (listConsP byteTy "hd" "tl",
      listConsE byteTy (vE "hd") (callE (qual "bytestream_concat") [vE "tl", vE "b"]))]

/-- `KernelPrim::bytestream_len(a: Bytes::Stream) -> Field`. -/
def kpBytestreamLenBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP byteTy, litE 0),
     (listConsP byteTy "_hd" "tl",
      addE (callE (qual "bytestream_len") [vE "tl"]) (litE 1))]

/-- `KernelPrim::utf8_cont(b: UInt8::U8) -> Field`: validates `128 ≤ b < 192`, returns `b - 128`. -/
def kpUtf8ContBody : Expr :=
  letE "bf" (callE "UInt8::to_field" [vE "b"]) <|
  matchE (callE "UInt32::less_than_fields" [vE "bf", litE 128])
    [(.literal 0,
      matchE (callE "UInt32::less_than_fields" [vE "bf", litE 192])
        [(.literal 1, subE (vE "bf") (litE 128))])]

/-- `KernelPrim::utf8_decode_one(b0: UInt8::U8, rest: Bytes::Stream) -> (Field, Bytes::Stream)`. -/
def kpUtf8DecodeOneBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  letE "bf0" (callE "UInt8::to_field" [vE "b0"]) <|
  matchE (callE "UInt32::less_than_fields" [vE "bf0", litE 128])
    [(.literal 1, .tuple [vE "bf0", vE "rest"]),
     (.wildcard,
      matchE (callE "UInt32::less_than_fields" [vE "bf0", litE 194])
        [(.literal 0,
          matchE (callE "UInt32::less_than_fields" [vE "bf0", litE 224])
            [(.literal 1,
              matchE (.load (vE "rest"))
                [(listConsP byteTy "b1" "r1",
                  letE "cp" (addE (mulE (subE (vE "bf0") (litE 192)) (litE 64))
                    (callE (qual "utf8_cont") [vE "b1"])) <|
                  .tuple [vE "cp", vE "r1"])]),
             (.wildcard,
              matchE (callE "UInt32::less_than_fields" [vE "bf0", litE 240])
                [(.literal 1,
                  matchE (.load (vE "rest"))
                    [(listConsP byteTy "b1" "r1",
                      matchE (.load (vE "r1"))
                        [(listConsP byteTy "b2" "r2",
                          letE "cp"
                            (addE
                              (addE (mulE (subE (vE "bf0") (litE 224)) (litE 4096))
                                (mulE (callE (qual "utf8_cont") [vE "b1"]) (litE 64)))
                              (callE (qual "utf8_cont") [vE "b2"])) <|
                          matchE (callE "UInt32::less_than_fields" [vE "cp", litE 2048])
                            [(.literal 0,
                              matchE (callE "UInt32::less_than_fields" [vE "cp", litE 55296])
                                [(.literal 1, .tuple [vE "cp", vE "r2"]),
                                 (.literal 0,
                                  matchE (callE "UInt32::less_than_fields" [vE "cp", litE 57344])
                                    [(.literal 0, .tuple [vE "cp", vE "r2"])])])])])]),
                 (.wildcard,
                  matchE (.load (vE "rest"))
                    [(listConsP byteTy "b1" "r1",
                      matchE (.load (vE "r1"))
                        [(listConsP byteTy "b2" "r2",
                          matchE (.load (vE "r2"))
                            [(listConsP byteTy "b3" "r3",
                              letE "cp"
                                (addE
                                  (addE
                                    (addE (mulE (subE (vE "bf0") (litE 240)) (litE 262144))
                                      (mulE (callE (qual "utf8_cont") [vE "b1"]) (litE 4096)))
                                    (mulE (callE (qual "utf8_cont") [vE "b2"]) (litE 64)))
                                  (callE (qual "utf8_cont") [vE "b3"])) <|
                              matchE (callE "UInt32::less_than_fields" [vE "cp", litE 65536])
                                [(.literal 0,
                                  matchE (callE "UInt32::less_than_fields" [vE "cp", litE 1114112])
                                    [(.literal 1, .tuple [vE "cp", vE "r3"])])])])])])])])])]

/-- `KernelPrim::utf8_validate(bs: Bytes::Stream) -> ()`. -/
def kpUtf8ValidateBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  matchE (.load (vE "bs"))
    [(listNilP byteTy, .tuple []),
     (listConsP byteTy "b0" "rest",
      .letValue (.tuple [.wildcard, .bind "rem"]) (callE (qual "utf8_decode_one") [vE "b0", vE "rest"]) <|
      callE (qual "utf8_validate") [vE "rem"])]

/-- `KernelPrim::utf8_encode_prepend(cp: Field, tail: Bytes::Stream) -> Bytes::Stream`. -/
def kpUtf8EncodePrependBody (byteTy : Lower.Ty) : Expr :=
  matchE (callE "UInt32::less_than_fields" [vE "cp", litE 128])
    [(.literal 1, listConsE byteTy (callE "UInt8::from_field" [vE "cp"]) (vE "tail")),
     (.wildcard,
      matchE (callE "UInt32::less_than_fields" [vE "cp", litE 2048])
        [(.literal 1,
          .letValue (.array [.wildcard, .bind "x1", .wildcard, .wildcard])
            (callE "UInt32::to_bytes" [callE "UInt32::from_field" [mulE (vE "cp") (litE 4)]]) <|
          letE "q1" (callE "UInt8::to_field" [vE "x1"]) <|
          letE "g0" (subE (vE "cp") (mulE (litE 64) (vE "q1"))) <|
          letE "l1" (callE "UInt8::from_field" [addE (vE "q1") (litE 192)]) <|
          letE "t1" (callE "UInt8::from_field" [addE (vE "g0") (litE 128)]) <|
          listConsE byteTy (vE "l1") (listConsE byteTy (vE "t1") (vE "tail"))),
         (.wildcard,
          matchE (callE "UInt32::less_than_fields" [vE "cp", litE 65536])
            [(.literal 1,
              .letValue (.array [.wildcard, .bind "x1", .bind "x2", .wildcard])
                (callE "UInt32::to_bytes" [callE "UInt32::from_field" [mulE (vE "cp") (litE 4)]]) <|
              letE "q1" (addE (callE "UInt8::to_field" [vE "x1"]) (mulE (litE 256) (callE "UInt8::to_field" [vE "x2"]))) <|
              letE "g0" (subE (vE "cp") (mulE (litE 64) (vE "q1"))) <|
              .letValue (.array [.wildcard, .bind "y1", .wildcard, .wildcard])
                (callE "UInt32::to_bytes" [callE "UInt32::from_field" [mulE (vE "q1") (litE 4)]]) <|
              letE "q2" (callE "UInt8::to_field" [vE "y1"]) <|
              letE "g1" (subE (vE "q1") (mulE (litE 64) (vE "q2"))) <|
              letE "l2" (callE "UInt8::from_field" [addE (vE "q2") (litE 224)]) <|
              letE "t1" (callE "UInt8::from_field" [addE (vE "g1") (litE 128)]) <|
              letE "t2" (callE "UInt8::from_field" [addE (vE "g0") (litE 128)]) <|
              listConsE byteTy (vE "l2") (listConsE byteTy (vE "t1") (listConsE byteTy (vE "t2") (vE "tail")))),
             (.wildcard,
              .letValue (.array [.wildcard, .bind "x1", .bind "x2", .wildcard])
                (callE "UInt32::to_bytes" [callE "UInt32::from_field" [mulE (vE "cp") (litE 4)]]) <|
              letE "q1" (addE (callE "UInt8::to_field" [vE "x1"]) (mulE (litE 256) (callE "UInt8::to_field" [vE "x2"]))) <|
              letE "g0" (subE (vE "cp") (mulE (litE 64) (vE "q1"))) <|
              .letValue (.array [.wildcard, .bind "y1", .bind "y2", .wildcard])
                (callE "UInt32::to_bytes" [callE "UInt32::from_field" [mulE (vE "q1") (litE 4)]]) <|
              letE "q2" (addE (callE "UInt8::to_field" [vE "y1"]) (mulE (litE 256) (callE "UInt8::to_field" [vE "y2"]))) <|
              letE "g1" (subE (vE "q1") (mulE (litE 64) (vE "q2"))) <|
              .letValue (.array [.wildcard, .bind "z1", .wildcard, .wildcard])
                (callE "UInt32::to_bytes" [callE "UInt32::from_field" [mulE (vE "q2") (litE 4)]]) <|
              letE "q3" (callE "UInt8::to_field" [vE "z1"]) <|
              letE "g2" (subE (vE "q2") (mulE (litE 64) (vE "q3"))) <|
              letE "l3" (callE "UInt8::from_field" [addE (vE "q3") (litE 240)]) <|
              letE "t1" (callE "UInt8::from_field" [addE (vE "g2") (litE 128)]) <|
              letE "t2" (callE "UInt8::from_field" [addE (vE "g1") (litE 128)]) <|
              letE "t3" (callE "UInt8::from_field" [addE (vE "g0") (litE 128)]) <|
              listConsE byteTy (vE "l3")
                (listConsE byteTy (vE "t1")
                  (listConsE byteTy (vE "t2") (listConsE byteTy (vE "t3") (vE "tail")))))])])]

/-- `KernelPrim::utf8_last_go(bs: Bytes::Stream, prev: Field) -> Field`. -/
def kpUtf8LastGoBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  matchE (.load (vE "bs"))
    [(listNilP byteTy, vE "prev"),
     (listConsP byteTy "b0" "rest",
      .letValue (.tuple [.bind "cp", .bind "rem"]) (callE (qual "utf8_decode_one") [vE "b0", vE "rest"]) <|
      callE (qual "utf8_last_go") [vE "rem", vE "cp"])]

/-- `KernelPrim::utf8_last_codepoint(bs: Bytes::Stream) -> Field`. -/
def kpUtf8LastCodepointBody (qual : String → String) : Expr :=
  callE (qual "utf8_last_go") [vE "bs", litE 65]

/-! ### Complete `KernelPrim` Function List & `Aiur.Modules.Program Nat` -/

/-- All 62 functions of the standalone `KernelPrim` Formal Aiur module. -/
def kernelPrimFunctions : List Fn :=
  [ { name := "u64_byte", params := [("b", .field)], result := u64Ty, isInline := true,
      body := kpU64ByteBody }
  , { name := "klimbs_nil", params := [], result := limbsTy, isInline := true,
      body := kpKlimbsNilBody u64Ty }
  , { name := "klimbs_cons", params := [("w", u64Ty), ("rest", limbsTy)], result := limbsTy, isInline := true,
      body := kpKlimbsConsBody u64Ty }
  , { name := "klimbs_step", params := [("x", limbsTy)], result := .tuple [.field, u64Ty, limbsTy], isInline := true,
      body := kpKlimbsStepBody id u64Ty }
  , { name := "klimbs_is_zero", params := [("x", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsIsZeroBody id u64Ty }
  , { name := "klimbs_normalize", params := [("n", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsNormalizeBody id u64Ty }
  , { name := "klimbs_succ", params := [("n", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsSuccBody id u64Ty }
  , { name := "klimbs_add_carry", params := [("a", limbsTy), ("b", limbsTy), ("carry", .field)], result := limbsTy,
      isInline := false, body := kpKlimbsAddCarryBody id u64Ty }
  , { name := "klimbs_add", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsAddBody id }
  , { name := "klimbs_sub_borrow", params := [("a", limbsTy), ("b", limbsTy), ("borrow", .field)],
      result := .tuple [limbsTy, .field], isInline := false, body := kpKlimbsSubBorrowBody id u64Ty }
  , { name := "klimbs_sub", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsSubBody id u64Ty }
  , { name := "klimbs_dec", params := [("a", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsDecBody id u64Ty }
  , { name := "klimbs_le", params := [("a", limbsTy), ("b", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsLeBody id }
  , { name := "klimbs_lt", params := [("a", limbsTy), ("b", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsLtBody id }
  , { name := "klimbs_eq_canon", params := [("a", limbsTy), ("b", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsEqCanonBody id u64Ty }
  , { name := "klimbs_beq", params := [("a", limbsTy), ("b", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsBeqBody id }
  , { name := "klimbs_mul_single", params := [("a_limb", u64Ty), ("b", limbsTy), ("carry", u64Ty)],
      result := limbsTy, isInline := false, body := kpKlimbsMulSingleBody id u64Ty }
  , { name := "klimbs_mul", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsMulBody id u64Ty }
  , { name := "divide_grow", params := [("a", limbsTy), ("b", limbsTy)], result := .tuple [limbsTy, limbsTy],
      isInline := false, body := kpDivideGrowBody id u64Ty }
  , { name := "ordinary_div_mod", params := [("a", limbsTy), ("b", limbsTy)], result := .tuple [limbsTy, limbsTy],
      isInline := false, body := kpOrdinaryDivModBody id u64Ty }
  , { name := "klimbs_div_mod", params := [("a", limbsTy), ("b", limbsTy)], result := .tuple [limbsTy, limbsTy],
      isInline := false, body := kpKlimbsDivModBody id }
  , { name := "klimbs_div", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsDivBody id }
  , { name := "klimbs_mod", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsModBody id }
  , { name := "klimbs_gcd", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsGcdBody id }
  , { name := "klimbs_pow", params := [("base", limbsTy), ("exp", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsPowBody id u64Ty }
  , { name := "klimbs_land", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsLandBody id u64Ty }
  , { name := "klimbs_lor", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsLorBody id u64Ty }
  , { name := "klimbs_xor", params := [("a", limbsTy), ("b", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsXorBody id u64Ty }
  , { name := "klimbs_shl", params := [("a", limbsTy), ("n", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsShlBody id u64Ty }
  , { name := "klimbs_shr", params := [("a", limbsTy), ("n", limbsTy)], result := limbsTy, isInline := false,
      body := kpKlimbsShrBody id u64Ty }
  , { name := "klimbs_of_u64", params := [("w", u64Ty)], result := limbsTy, isInline := false,
      body := kpKlimbsOfU64Body u64Ty }
  , { name := "klimbs_to_u64", params := [("x", limbsTy)], result := u64Ty, isInline := false,
      body := kpKlimbsToU64Body id u64Ty }
  , { name := "klimbs_of_field", params := [("x", .field)], result := limbsTy, isInline := false,
      body := kpKlimbsOfFieldBody id }
  , { name := "klimbs_to_field", params := [("x", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsToFieldBody id }
  , { name := "klimbs_of_u32", params := [("w", u32Ty)], result := limbsTy, isInline := false,
      body := kpKlimbsOfU32Body id }
  , { name := "klimbs_to_u32", params := [("x", limbsTy)], result := u32Ty, isInline := false,
      body := kpKlimbsToU32Body id }
  , { name := "klimbs_low_u64", params := [("x", limbsTy)], result := u64Ty, isInline := false,
      body := kpKlimbsLowU64Body id u64Ty }
  , { name := "klimbs_low_u32", params := [("x", limbsTy)], result := u32Ty, isInline := false,
      body := kpKlimbsLowU32Body u64Ty }
  , { name := "klimbs_low_u16", params := [("x", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsLowU16Body u64Ty }
  , { name := "klimbs_low_u8", params := [("x", limbsTy)], result := .field, isInline := false,
      body := kpKlimbsLowU8Body u64Ty }
  , { name := "int_norm", params := [("s", .field), ("m", limbsTy)], result := intValTy, isInline := false,
      body := kpIntNormBody id }
  , { name := "int_neg", params := [("a", intValTy)], result := intValTy, isInline := false,
      body := kpIntNegBody id }
  , { name := "int_nat_abs", params := [("a", intValTy)], result := limbsTy, isInline := false,
      body := kpIntNatAbsBody id }
  , { name := "int_add", params := [("a", intValTy), ("b", intValTy)], result := intValTy, isInline := false,
      body := kpIntAddBody id }
  , { name := "int_sub", params := [("a", intValTy), ("b", intValTy)], result := intValTy, isInline := false,
      body := kpIntSubBody id }
  , { name := "int_mul", params := [("a", intValTy), ("b", intValTy)], result := intValTy, isInline := false,
      body := kpIntMulBody id }
  , { name := "int_emod", params := [("a", intValTy), ("b", intValTy)], result := intValTy, isInline := false,
      body := kpIntEmodBody id }
  , { name := "int_ediv", params := [("a", intValTy), ("b", intValTy)], result := intValTy, isInline := false,
      body := kpIntEdivBody id u64Ty }
  , { name := "int_bmod", params := [("a", intValTy), ("m", limbsTy)], result := intValTy, isInline := false,
      body := kpIntBmodBody id u64Ty }
  , { name := "int_bdiv", params := [("a", intValTy), ("m", limbsTy)], result := intValTy, isInline := false,
      body := kpIntBdivBody id u64Ty }
  , { name := "int_pow", params := [("a", intValTy), ("e", limbsTy)], result := intValTy, isInline := false,
      body := kpIntPowBody id u64Ty }
  , { name := "bitvec_to_nat", params := [("w", limbsTy), ("n", limbsTy)], result := limbsTy, isInline := false,
      body := kpBitvecToNatBody id u64Ty }
  , { name := "bitvec_ult", params := [("w", limbsTy), ("lhs", limbsTy), ("rhs", limbsTy)], result := .field,
      isInline := false, body := kpBitvecUltBody id u64Ty }
  , { name := "bytestream_eq", params := [("a", byteStreamTy), ("b", byteStreamTy)], result := .field,
      isInline := false, body := kpBytestreamEqBody id u8Ty }
  , { name := "bytestream_concat", params := [("a", byteStreamTy), ("b", byteStreamTy)], result := byteStreamTy,
      isInline := false, body := kpBytestreamConcatBody id u8Ty }
  , { name := "bytestream_len", params := [("a", byteStreamTy)], result := .field, isInline := false,
      body := kpBytestreamLenBody id u8Ty }
  , { name := "utf8_cont", params := [("b", u8Ty)], result := .field, isInline := false,
      body := kpUtf8ContBody }
  , { name := "utf8_decode_one", params := [("b0", u8Ty), ("rest", byteStreamTy)],
      result := .tuple [.field, byteStreamTy], isInline := false, body := kpUtf8DecodeOneBody id u8Ty }
  , { name := "utf8_validate", params := [("bs", byteStreamTy)], result := .tuple [], isInline := false,
      body := kpUtf8ValidateBody id u8Ty }
  , { name := "utf8_encode_prepend", params := [("cp", .field), ("tail", byteStreamTy)], result := byteStreamTy,
      isInline := false, body := kpUtf8EncodePrependBody u8Ty }
  , { name := "utf8_last_go", params := [("bs", byteStreamTy), ("prev", .field)], result := .field,
      isInline := false, body := kpUtf8LastGoBody id u8Ty }
  , { name := "utf8_last_codepoint", params := [("bs", byteStreamTy)], result := .field, isInline := false,
      body := kpUtf8LastCodepointBody id }
  ]

/-- Standalone Formal Aiur module `KernelPrim` exporting all 62 verified primitive chips. -/
def kernelPrimModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "KernelPrim"
      body := .definitions { program := { functions := kernelPrimFunctions } }
    }] }

/-- Every function emitted in `kernelPrimModule` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem kernelPrimFunctions_plain : ∀ f ∈ kernelPrimFunctions, isPlainExpr f.body = true := by
  intro f hf
  simp only [kernelPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> rfl

end KernelPrimBodies

/-! ## Section 3: Elaborated Base & `KernelPrim` ASTs, World Hypotheses & Executable Checkers -/

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

private def kpQual (nm : String) : String := "KernelPrim::" ++ nm

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private def u64AddStepExpr (i : Nat) (cin : String) : Aiur.Generic.Expr F :=
  .call "UInt8::split_sum" (some [])
    [.binary .add
      (.binary .add (u8f (.index (.var "a") i)) (u8f (.index (.var "b") i)))
      (u8f (.var cin))]

/-- Expected elaborated body of `UInt64::from_fields(raw)`. -/
def u64FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 0, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 2, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "b4", .bind "b5"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 4, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "b6", .bind "b7"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 6, .index (.var "raw") 7]) <|
  .array [.var "b0", .var "b1", .var "b2", .var "b3",
          .var "b4", .var "b5", .var "b6", .var "b7"]

/-- Expected elaborated body of `UInt64::add(a, b)`. -/
def u64AddBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "s0", .bind "c1"])
    (.call "UInt8::split_sum" (some [])
      [.binary .add (u8f (.index (.var "a") 0)) (u8f (.index (.var "b") 0))]) <|
  .letValue (.tuple [.bind "s1", .bind "c2"]) (u64AddStepExpr 1 "c1") <|
  .letValue (.tuple [.bind "s2", .bind "c3"]) (u64AddStepExpr 2 "c2") <|
  .letValue (.tuple [.bind "s3", .bind "c4"]) (u64AddStepExpr 3 "c3") <|
  .letValue (.tuple [.bind "s4", .bind "c5"]) (u64AddStepExpr 4 "c4") <|
  .letValue (.tuple [.bind "s5", .bind "c6"]) (u64AddStepExpr 5 "c5") <|
  .letValue (.tuple [.bind "s6", .bind "c7"]) (u64AddStepExpr 6 "c6") <|
  .letValue (.tuple [.bind "s7", .bind "c8"]) (u64AddStepExpr 7 "c7") <|
  .tuple [.array [.var "s0", .var "s1", .var "s2", .var "s3",
                  .var "s4", .var "s5", .var "s6", .var "s7"], .var "c8"]

/-- Expected elaborated body of `UInt64::eq(a, b)`. -/
def u64EqBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                     .bind "a4", .bind "a5", .bind "a6", .bind "a7"]) (.var "a") <|
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "b") <|
  .matchValue
    (.array
      [.binary .sub (u8f (.var "a0")) (u8f (.var "b0")),
       .binary .sub (u8f (.var "a1")) (u8f (.var "b1")),
       .binary .sub (u8f (.var "a2")) (u8f (.var "b2")),
       .binary .sub (u8f (.var "a3")) (u8f (.var "b3")),
       .binary .sub (u8f (.var "a4")) (u8f (.var "b4")),
       .binary .sub (u8f (.var "a5")) (u8f (.var "b5")),
       .binary .sub (u8f (.var "a6")) (u8f (.var "b6")),
       .binary .sub (u8f (.var "a7")) (u8f (.var "b7"))])
    [(.array (List.replicate 8 (.literal (0 : F))), .literal (1 : F)),
     (.wildcard, .literal (0 : F))]

/-- Expected elaborated body of `UInt32::less_than_fields(a, b)`. -/
def u32LessThanFieldsBody : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.tuple [.array .field 4, .array .field 4, .array .field 4])
      (.tuple [.var "a", .var "b"]) "u32.lt") <|
  .letValue (.bind "left") (.call "UInt32::from_fields" (some []) [.project (.var "raw") 0]) <|
  .letValue (.bind "difference") (.call "UInt32::from_fields" (some []) [.project (.var "raw") 1]) <|
  .letValue (.bind "right") (.call "UInt32::from_fields" (some []) [.project (.var "raw") 2]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 comparison left", runtimeCheck := false })
      [.var "a", .call "UInt32::compact" (some []) [.var "left"]]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 comparison right", runtimeCheck := false })
      [.var "b", .call "UInt32::compact" (some []) [.var "right"]]) <|
  .letValue (.bind "borrow")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "difference"]) (.var "b"))
        (.var "a"))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 comparison borrow", runtimeCheck := false })
      [.binary .mul (.var "borrow") (.binary .sub (.var "borrow") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .var "borrow"

/-- Helper converting a `KernelPrim` body expression into its elaborated `Aiur.Generic.Expr F`. -/
private abbrev elabBody (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

private abbrev limbTyF : Lower.Ty := .array .field 8
private abbrev byteTyF : Lower.Ty := .field

def expectedKernelPrimFnsNat : List (String × List String × Expr) :=
  [ ("KernelPrim::u64_byte", ["b"], kpU64ByteBody)
  , ("KernelPrim::klimbs_nil", [], kpKlimbsNilBody limbTyF)
  , ("KernelPrim::klimbs_cons", ["w", "rest"], kpKlimbsConsBody limbTyF)
  , ("KernelPrim::klimbs_step", ["x"], kpKlimbsStepBody kpQual limbTyF)
  , ("KernelPrim::klimbs_is_zero", ["x"], kpKlimbsIsZeroBody kpQual limbTyF)
  , ("KernelPrim::klimbs_normalize", ["n"], kpKlimbsNormalizeBody kpQual limbTyF)
  , ("KernelPrim::klimbs_succ", ["n"], kpKlimbsSuccBody kpQual limbTyF)
  , ("KernelPrim::klimbs_add_carry", ["a", "b", "carry"], kpKlimbsAddCarryBody kpQual limbTyF)
  , ("KernelPrim::klimbs_add", ["a", "b"], kpKlimbsAddBody kpQual)
  , ("KernelPrim::klimbs_sub_borrow", ["a", "b", "borrow"], kpKlimbsSubBorrowBody kpQual limbTyF)
  , ("KernelPrim::klimbs_sub", ["a", "b"], kpKlimbsSubBody kpQual limbTyF)
  , ("KernelPrim::klimbs_dec", ["a"], kpKlimbsDecBody kpQual limbTyF)
  , ("KernelPrim::klimbs_le", ["a", "b"], kpKlimbsLeBody kpQual)
  , ("KernelPrim::klimbs_lt", ["a", "b"], kpKlimbsLtBody kpQual)
  , ("KernelPrim::klimbs_eq_canon", ["a", "b"], kpKlimbsEqCanonBody kpQual limbTyF)
  , ("KernelPrim::klimbs_beq", ["a", "b"], kpKlimbsBeqBody kpQual)
  , ("KernelPrim::klimbs_mul_single", ["a_limb", "b", "carry"], kpKlimbsMulSingleBody kpQual limbTyF)
  , ("KernelPrim::klimbs_mul", ["a", "b"], kpKlimbsMulBody kpQual limbTyF)
  , ("KernelPrim::divide_grow", ["a", "b"], kpDivideGrowBody kpQual limbTyF)
  , ("KernelPrim::ordinary_div_mod", ["a", "b"], kpOrdinaryDivModBody kpQual limbTyF)
  , ("KernelPrim::klimbs_div_mod", ["a", "b"], kpKlimbsDivModBody kpQual)
  , ("KernelPrim::klimbs_div", ["a", "b"], kpKlimbsDivBody kpQual)
  , ("KernelPrim::klimbs_mod", ["a", "b"], kpKlimbsModBody kpQual)
  , ("KernelPrim::klimbs_gcd", ["a", "b"], kpKlimbsGcdBody kpQual)
  , ("KernelPrim::klimbs_pow", ["base", "exp"], kpKlimbsPowBody kpQual limbTyF)
  , ("KernelPrim::klimbs_land", ["a", "b"], kpKlimbsLandBody kpQual limbTyF)
  , ("KernelPrim::klimbs_lor", ["a", "b"], kpKlimbsLorBody kpQual limbTyF)
  , ("KernelPrim::klimbs_xor", ["a", "b"], kpKlimbsXorBody kpQual limbTyF)
  , ("KernelPrim::klimbs_shl", ["a", "n"], kpKlimbsShlBody kpQual limbTyF)
  , ("KernelPrim::klimbs_shr", ["a", "n"], kpKlimbsShrBody kpQual limbTyF)
  , ("KernelPrim::klimbs_of_u64", ["w"], kpKlimbsOfU64Body limbTyF)
  , ("KernelPrim::klimbs_to_u64", ["x"], kpKlimbsToU64Body kpQual limbTyF)
  , ("KernelPrim::klimbs_of_field", ["x"], kpKlimbsOfFieldBody kpQual)
  , ("KernelPrim::klimbs_to_field", ["x"], kpKlimbsToFieldBody kpQual)
  , ("KernelPrim::klimbs_of_u32", ["w"], kpKlimbsOfU32Body kpQual)
  , ("KernelPrim::klimbs_to_u32", ["x"], kpKlimbsToU32Body kpQual)
  , ("KernelPrim::klimbs_low_u64", ["x"], kpKlimbsLowU64Body kpQual limbTyF)
  , ("KernelPrim::klimbs_low_u32", ["x"], kpKlimbsLowU32Body limbTyF)
  , ("KernelPrim::klimbs_low_u16", ["x"], kpKlimbsLowU16Body limbTyF)
  , ("KernelPrim::klimbs_low_u8", ["x"], kpKlimbsLowU8Body limbTyF)
  , ("KernelPrim::int_norm", ["s", "m"], kpIntNormBody kpQual)
  , ("KernelPrim::int_neg", ["a"], kpIntNegBody kpQual)
  , ("KernelPrim::int_nat_abs", ["a"], kpIntNatAbsBody kpQual)
  , ("KernelPrim::int_add", ["a", "b"], kpIntAddBody kpQual)
  , ("KernelPrim::int_sub", ["a", "b"], kpIntSubBody kpQual)
  , ("KernelPrim::int_mul", ["a", "b"], kpIntMulBody kpQual)
  , ("KernelPrim::int_emod", ["a", "b"], kpIntEmodBody kpQual)
  , ("KernelPrim::int_ediv", ["a", "b"], kpIntEdivBody kpQual limbTyF)
  , ("KernelPrim::int_bmod", ["a", "m"], kpIntBmodBody kpQual limbTyF)
  , ("KernelPrim::int_bdiv", ["a", "m"], kpIntBdivBody kpQual limbTyF)
  , ("KernelPrim::int_pow", ["a", "e"], kpIntPowBody kpQual limbTyF)
  , ("KernelPrim::bitvec_to_nat", ["w", "n"], kpBitvecToNatBody kpQual limbTyF)
  , ("KernelPrim::bitvec_ult", ["w", "lhs", "rhs"], kpBitvecUltBody kpQual limbTyF)
  , ("KernelPrim::bytestream_eq", ["a", "b"], kpBytestreamEqBody kpQual byteTyF)
  , ("KernelPrim::bytestream_concat", ["a", "b"], kpBytestreamConcatBody kpQual byteTyF)
  , ("KernelPrim::bytestream_len", ["a"], kpBytestreamLenBody kpQual byteTyF)
  , ("KernelPrim::utf8_cont", ["b"], kpUtf8ContBody)
  , ("KernelPrim::utf8_decode_one", ["b0", "rest"], kpUtf8DecodeOneBody kpQual byteTyF)
  , ("KernelPrim::utf8_validate", ["bs"], kpUtf8ValidateBody kpQual byteTyF)
  , ("KernelPrim::utf8_encode_prepend", ["cp", "tail"], kpUtf8EncodePrependBody byteTyF)
  , ("KernelPrim::utf8_last_go", ["bs", "prev"], kpUtf8LastGoBody kpQual byteTyF)
  , ("KernelPrim::utf8_last_codepoint", ["bs"], kpUtf8LastCodepointBody kpQual)
  ]

/-- Expected elaborated `(name, params, body)` table for all 62 `KernelPrim::*` functions. -/
def expectedKernelPrimFns : List (String × List String × Aiur.Generic.Expr F) :=
  expectedKernelPrimFnsNat.map fun entry => (entry.1, entry.2.1, elabBody entry.2.2)

/-- Base operational contracts needed by `KernelPrim` (all discharged from `checkKernelPrimBaseTables`
and `checkKernelPrimBaseFns`). -/
structure KernelPrimBaseContracts (world : World F) : Prop where
  u64 : U64Contracts world
  u8_to_field : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  u8_from_field : ∀ v h r h', EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u64_from_fields : ∀ v0 v1 v2 v3 v4 v5 v6 v7 h r h',
    EvalFn world "UInt64::from_fields" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
      v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
      v4 = .field (b4 : F) ∧ v5 = .field (b5 : F) ∧
      v6 = .field (b6 : F) ∧ v7 = .field (b7 : F) ∧
      isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7) r ∧ h' = h
  u64_add : ∀ a b wa wb h r h', isU64Val a wa → isU64Val b wb →
    EvalFn world "UInt64::add" [wa, wb] h r h' →
    ∃ ws, isU64Val ((a + b) % U64.base) ws ∧
      r = .tuple [ws, .field (((a + b) / U64.base : Nat) : F)] ∧ h' = h
  u64_eq : ∀ a b wa wb h r h', isU64Val a wa → isU64Val b wb →
    EvalFn world "UInt64::eq" [wa, wb] h r h' →
    r = .field (if a = b then 1 else 0) ∧ h' = h
  u32_from_bytes : ∀ v h r h',
    EvalFn world "UInt32::from_bytes" [v] h r h' → r = v ∧ h' = h
  u32_to_bytes : ∀ n w h r h', isU32Word n w →
    EvalFn world "UInt32::to_bytes" [w] h r h' → r = w ∧ h' = h
  u32_from_field : ∀ v h r h',
    EvalFn world "UInt32::from_field" [v] h r h' →
    ∃ n, n < U32.base ∧ v = .field (n : F) ∧ isU32Word n r ∧ h' = h
  u32_less_than_fields : ∀ va vb h r h',
    EvalFn world "UInt32::less_than_fields" [va, vb] h r h' →
    ∃ a b : Nat, a < U32.base ∧ b < U32.base ∧
      va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .field (if a < b then 1 else 0) ∧ h' = h

/-- Complete world hypothesis for `KernelPrim`: base contracts plus all 62 elaborated functions. -/
structure KernelPrimWorld (world : World F) : Prop where
  base : KernelPrimBaseContracts world
  hasFn : ∀ entry ∈ expectedKernelPrimFns (F := F),
    WorldHasFn world entry.1 entry.2.1 entry.2.2

private def checkFnBody (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Check `World.checkTables` plus the 256-row `UInt8::from_field` table map. -/
def checkKernelPrimBaseTables (s : Generic.Source F) : Bool :=
  checkTables s &&
  checkNoFunction s "UInt8::from_field" &&
  checkMap s "UInt8::from_field" "UInt8::byte_inputs" "UInt8::byte_values" &&
  checkTable s "UInt8::byte_inputs" ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_values" ((List.range 256).map fun (x : Nat) => .field (x : F))

/-- Check `Gadgets.checkU64Functions` plus `UInt64::{from_fields,add,eq}` and the 6 `UInt32`
functions used by `KernelPrim`. -/
def checkKernelPrimBaseFns (s : Generic.Source F) : Bool :=
  checkU64Functions s &&
  checkFnBody s "UInt64::from_fields" ["raw"] u64FromFieldsBody &&
  checkFnBody s "UInt64::add" ["a", "b"] u64AddBody &&
  checkFnBody s "UInt64::eq" ["a", "b"] u64EqBody &&
  checkFnBody s "UInt32::from_bytes" ["bytes"] TypedWorld.u32FromBytesBody &&
  checkFnBody s "UInt32::to_bytes" ["word"] TypedWorld.u32ToBytesBody &&
  checkFnBody s "UInt32::compact" ["word"] TypedWorld.u32CompactBody &&
  checkFnBody s "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody &&
  checkFnBody s "UInt32::from_field" ["value"] TypedWorld.u32FromFieldBody &&
  checkFnBody s "UInt32::less_than_fields" ["a", "b"] u32LessThanFieldsBody

/-- Check all 62 elaborated `KernelPrim::*` functions in `s`. -/
def checkKernelPrimFunctions (s : Generic.Source F) : Bool :=
  (expectedKernelPrimFns (F := F)).all fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkFnBody s entry.1 entry.2.1 entry.2.2

/-- Complete computable world check for `KernelPrim`. -/
def checkKernelPrimWorld (s : Generic.Source F) : Bool :=
  checkKernelPrimBaseTables s && checkKernelPrimBaseFns s && checkKernelPrimFunctions s


end WorldAndChecker

/-! ## Section 5: Bundled `KernelPrimContracts` & Concrete Multi-Field Instantiations -/

section BundledContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- Bundled operational `EvalFn` contracts for all verified `KernelPrim` chips over any
prime field `[Field F] [DecidableEq F]` satisfying `FieldCompatible F` (`p ≥ 2^57`). -/
structure KernelPrimContracts (world : World F) : Prop where
  u64 : U64Contracts world
  u8_to_field : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  u8_from_field : ∀ v h r h', EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u64_from_fields : ∀ v0 v1 v2 v3 v4 v5 v6 v7 h r h',
    EvalFn world "UInt64::from_fields" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
      v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
      v4 = .field (b4 : F) ∧ v5 = .field (b5 : F) ∧
      v6 = .field (b6 : F) ∧ v7 = .field (b7 : F) ∧
      isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7) r ∧ h' = h
  u32_from_bytes : ∀ v h r h',
    EvalFn world "UInt32::from_bytes" [v] h r h' → r = v ∧ h' = h
  -- Helper / adapter primitives
  u64_byte : ∀ (b : Nat) h r h', b < 256 →
    EvalFn world "KernelPrim::u64_byte" [.field (b : F)] h r h' →
    h' = h ∧ isU64Val b r
  klimbs_nil : ∀ h r h', EvalFn world "KernelPrim::klimbs_nil" [] h r h' →
    Heap.Extends h h' ∧ LRep h' [] r
  klimbs_cons : ∀ l ls vw vp h r h', RepU64 h l vw → LRep h ls vp →
    EvalFn world "KernelPrim::klimbs_cons" [vw, vp] h r h' →
    Heap.Extends h h' ∧ LRep h' (l :: ls) r
  klimbs_step : ∀ ls p h r h', LRep h ls p →
    EvalFn world "KernelPrim::klimbs_step" [p] h r h' →
    h' = h ∧
    ((ls = [] ∧ ∃ wz, RepU64 h 0 wz ∧ r = .tuple [.field 0, wz, p]) ∨
     (∃ l rest vl vr, ls = l :: rest ∧ RepU64 h l vl ∧ LRep h rest vr ∧
       r = .tuple [.field 1, vl, vr]))
  klimbs_of_u64 : ∀ n vw h r h', isU64Val n vw →
    EvalFn world "KernelPrim::klimbs_of_u64" [vw] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' n r
  klimbs_to_u64 : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_to_u64" [px] h r h' →
    Heap.Extends h h' ∧ n < U64.base ∧ isU64Val n r
  klimbs_of_field : ∀ vx h r h',
    EvalFn world "KernelPrim::klimbs_of_field" [vx] h r h' →
    Heap.Extends h h' ∧ ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧ RepLimbsC h' n r
  klimbs_to_field : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_to_field" [px] h r h' →
    Heap.Extends h h' ∧ n < natLimit ∧ r = .field (n : F)
  klimbs_of_u32 : ∀ n vw h r h', isU32Word n vw →
    EvalFn world "KernelPrim::klimbs_of_u32" [vw] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' n r
  klimbs_to_u32 : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_to_u32" [px] h r h' →
    Heap.Extends h h' ∧ n < U32.base ∧ isU32Word n r
  klimbs_low_u64 : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_low_u64" [px] h r h' →
    h' = h ∧ isU64Val (n % U64.base) r
  klimbs_low_u32 : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_low_u32" [px] h r h' →
    h' = h ∧ isU32Word (n % U32.base) r
  klimbs_low_u16 : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_low_u16" [px] h r h' →
    h' = h ∧ r = .field ((n % 65536 : Nat) : F)
  klimbs_low_u8 : ∀ n px h r h', RepLimbs h n px →
    EvalFn world "KernelPrim::klimbs_low_u8" [px] h r h' →
    h' = h ∧ r = .field ((n % 256 : Nat) : F)
  -- Multi-limb Nat arithmetic
  nat_is_zero : ∀ n p h r h', RepLimbs h n p →
    EvalFn world "KernelPrim::klimbs_is_zero" [p] h r h' →
    r = .field (if n = 0 then 1 else 0) ∧ h' = h
  nat_normalize : ∀ n p h r h', RepLimbs h n p →
    EvalFn world "KernelPrim::klimbs_normalize" [p] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' n r
  nat_succ : ∀ n p h r h', RepLimbs h n p →
    EvalFn world "KernelPrim::klimbs_succ" [p] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (n + 1) r
  nat_pred : ∀ n p h r h', RepLimbs h n p →
    EvalFn world "KernelPrim::klimbs_dec" [p] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (n - 1) r
  nat_add : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_add" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (a + b) r
  nat_sub : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_sub" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (a - b) r
  nat_mul : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_mul" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (a * b) r
  nat_div_mod : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_div_mod" [pa, pb] h r h' →
    Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
      RepLimbsC h' (a / b) vq ∧ RepLimbsC h' (a % b) vr
  nat_div : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_div" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (a / b) r
  nat_mod : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_mod" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (a % b) r
  nat_gcd : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_gcd" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (Nat.gcd a b) r
  nat_pow : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_pow" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (a ^ b) r
  nat_beq : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_beq" [pa, pb] h r h' →
    Heap.Extends h h' ∧ r = .field (if a = b then 1 else 0)
  nat_ble : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_le" [pa, pb] h r h' →
    Heap.Extends h h' ∧ r = .field (if a ≤ b then 1 else 0)
  nat_blt : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_lt" [pa, pb] h r h' →
    Heap.Extends h h' ∧ r = .field (if a < b then 1 else 0)
  nat_land : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_land" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (Nat.land a b) r
  nat_lor : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_lor" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (Nat.lor a b) r
  nat_xor : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_xor" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (Nat.xor a b) r
  nat_shl : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_shl" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbs h' (Nat.shiftLeft a b) r
  nat_shr : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
    EvalFn world "KernelPrim::klimbs_shr" [pa, pb] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Nat.shiftRight a b) r
  -- Signed Int multi-limb arithmetic
  int_neg : ∀ za va h r h', RepInt h za va →
    EvalFn world "KernelPrim::int_neg" [va] h r h' →
    Heap.Extends h h' ∧ RepInt h' (-za) r
  int_nat_abs : ∀ za va h r h', RepInt h za va →
    EvalFn world "KernelPrim::int_nat_abs" [va] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' za.natAbs r
  int_add : ∀ za zb va vb h r h', RepInt h za va → RepInt h zb vb →
    EvalFn world "KernelPrim::int_add" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za + zb) r
  int_sub : ∀ za zb va vb h r h', RepInt h za va → RepInt h zb vb →
    EvalFn world "KernelPrim::int_sub" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za - zb) r
  int_mul : ∀ za zb va vb h r h', RepInt h za va → RepInt h zb vb →
    EvalFn world "KernelPrim::int_mul" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za * zb) r
  int_emod : ∀ za zb va vb h r h', RepInt h za va → RepInt h zb vb →
    EvalFn world "KernelPrim::int_emod" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za.emod zb) r
  int_ediv : ∀ za zb va vb h r h', RepInt h za va → RepInt h zb vb →
    EvalFn world "KernelPrim::int_ediv" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za.ediv zb) r
  int_bmod : ∀ za nm va pm h r h', RepInt h za va → RepLimbs h nm pm →
    EvalFn world "KernelPrim::int_bmod" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za.bmod nm) r
  int_bdiv : ∀ za nm va pm h r h', RepInt h za va → RepLimbs h nm pm →
    EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za.bdiv nm) r
  int_pow : ∀ za ne va pe h r h', RepInt h za va → RepLimbs h ne pe →
    EvalFn world "KernelPrim::int_pow" [va, pe] h r h' →
    Heap.Extends h h' ∧ RepInt h' (za ^ ne) r
  -- BitVec arbitrary-width primitives
  bitvec_to_nat : ∀ nw nn pw pn h r h', RepLimbs h nw pw → RepLimbs h nn pn →
    EvalFn world "KernelPrim::bitvec_to_nat" [pw, pn] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (nn % 2 ^ nw) r
  bitvec_ult : ∀ nw nl nr pw pl pr h r h', RepLimbs h nw pw → RepLimbs h nl pl → RepLimbs h nr pr →
    EvalFn world "KernelPrim::bitvec_ult" [pw, pl, pr] h r h' →
    Heap.Extends h h' ∧ r = .field (if nl % 2 ^ nw < nr % 2 ^ nw then 1 else 0)
  -- String / Bytes::Stream & UTF-8 primitives
  str_eq : ∀ sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFn world "KernelPrim::bytestream_eq" [pa, pb] h r h' →
    r = .field (if sa = sb then 1 else 0) ∧ h' = h
  str_append : ∀ sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFn world "KernelPrim::bytestream_concat" [pa, pb] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (sa ++ sb) r
  str_byte_size : ∀ sa pa h r h', ByteStreamRel h sa pa →
    EvalFn world "KernelPrim::bytestream_len" [pa] h r h' →
    r = .field (sa.length : F) ∧ h' = h
  str_utf8_valid : ∀ bs p h r h', ByteStreamRel h bs p →
    EvalFn world "KernelPrim::utf8_validate" [p] h r h' →
    r = .tuple [] ∧ h' = h ∧ ValidUtf8Bytes bs
  str_utf8_encode : ∀ (ch : Char) bs ptail h r h', ByteStreamRel h bs ptail →
    EvalFn world "KernelPrim::utf8_encode_prepend" [.field (ch.toNat : F), ptail] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (String.utf8EncodeChar ch ++ bs) r
  str_last_char : ∀ bs p h r h', ByteStreamRel h bs p →
    EvalFn world "KernelPrim::utf8_last_codepoint" [p] h r h' →
    h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
      r = .field (utf8LastCodepoint cs : F)

/-! ### `Rep.bigNat` Constant Builder, `qualifyName` Helpers & Operational Soundness -/

/-- Build a plain Formal Aiur expression constructing a `KernelPrim` `Limbs` list
(`Lists::List<UInt64::U64>`) from concrete `UInt64` limbs using `TypedLower.u64LitExpr`. -/
def limbsToKlimbsExpr : List UInt64 → Expr
  | [] => callE "KernelPrim::klimbs_nil" []
  | w :: rest =>
    callE "KernelPrim::klimbs_cons" [TypedLower.u64LitExpr w.toNat, limbsToKlimbsExpr rest]

/-- Build a plain Formal Aiur constant expression constructing any arbitrary-precision `n : Nat`
(including `n ≥ 2^56`, e.g. `UInt64.size = 2^64`) as canonical `KernelPrim` `Limbs`. -/
def natToKlimbsExpr (n : Nat) : Expr :=
  limbsToKlimbsExpr (natToLimbs n)

theorem isPlainExpr_limbsToKlimbsExpr (ls : List UInt64) :
    isPlainExpr (limbsToKlimbsExpr ls) = true := by
  induction ls with
  | nil => rfl
  | cons w rest ih =>
    show (true && (isPlainExpr (limbsToKlimbsExpr rest) && true)) = true
    rw [ih]; rfl

theorem isPlainExpr_natToKlimbsExpr (n : Nat) :
    isPlainExpr (natToKlimbsExpr n) = true :=
  isPlainExpr_limbsToKlimbsExpr (natToLimbs n)

theorem hasDoubleColon_kernelPrim (suffix : String) :
    Lower.hasDoubleColon ("KernelPrim::" ++ suffix).toList = true := by
  rw [String.toList_append]
  change Lower.hasDoubleColon
    ('K' :: 'e' :: 'r' :: 'n' :: 'e' :: 'l' :: 'P' :: 'r' :: 'i' :: 'm' :: ':' :: ':' :: suffix.toList) = true
  simp [Lower.hasDoubleColon]

theorem qualifyName_kernelPrim (suffix : String) :
    Lower.qualifyName ("KernelPrim::" ++ suffix) = "KernelPrim::" ++ suffix := by
  unfold Lower.qualifyName
  rw [hasDoubleColon_kernelPrim]
  rfl

theorem qualifyName_u64_from_fields :
    Lower.qualifyName "UInt64::from_fields" = "UInt64::from_fields" := by
  simp [Lower.qualifyName, Lower.hasDoubleColon]

/-- Convenience projection for `TypedBackward`: `KernelPrim::klimbs_of_field` applied to a known
`< 2^56` `Nat` field value produces canonical `RepLimbsC h' a r`. -/
theorem KernelPrimContracts.klimbs_of_field_nat (fc : FieldCompatible F)
    {world : World F} (c : KernelPrimContracts world)
    {a : Nat} (ha : a < natLimit) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_of_field" [.field (a : F)] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' a r := by
  obtain ⟨ext, n, hn, heq, hrc⟩ := c.klimbs_of_field _ _ _ _ ev
  have hna : n = a := fc.natCast_inj56 hn ha (Value.field.inj heq).symm
  subst hna
  exact ⟨ext, hrc⟩

/-- Convenience projection: `KernelPrim::klimbs_nil()` produces canonical `RepLimbsC h' 0 r`. -/
theorem KernelPrimContracts.nat_zero_of_nil {world : World F} (c : KernelPrimContracts world)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_nil" [] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' 0 r := by
  obtain ⟨ext, hl⟩ := c.klimbs_nil _ _ _ ev
  exact ⟨ext, [], hl, limbsVal_nil, canonLimbs_nil⟩

/-- Depth-indexed soundness of `TypedLower.u64LitExpr n` for arbitrary `n : Nat`. -/
theorem evalExprN_u64LitExpr_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {d : Nat} {locals : Environment F Nat}
    (n : Nat) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (Lower.qualifyExprF F (TypedLower.u64LitExpr n)) h r h') :
    h' = h ∧ isU64Val (n % U64.base) r := by
  simp only [TypedLower.u64LitExpr, callE, litE, Lower.qualifyExprF, Lower.qualifyExpr,
    Aiur.Generic.Expr.map, List.map, Option.map_some, qualifyName_u64_from_fields] at ev
  obtain ⟨_, va, _, _, eva, cal⟩ := evalExprN_call1_inv ev
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExprN_array8_inv eva
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e3
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e4
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e5
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e6
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    h0, h1, h2, h3, h4, h5, h6, h7, hwu, rfl⟩ :=
    c.u64_from_fields _ _ _ _ _ _ _ _ _ _ _ (evalFnN_to_evalFn cal)
  have e0' : b0 = (n % 2 ^ 64) % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h0).symm
  have e1' : b1 = (n % 2 ^ 64) / 256 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h1).symm
  have e2' : b2 = (n % 2 ^ 64) / 65536 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h2).symm
  have e3' : b3 = (n % 2 ^ 64) / 16777216 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h3).symm
  have e4' : b4 = (n % 2 ^ 64) / 4294967296 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h4).symm
  have e5' : b5 = (n % 2 ^ 64) / 1099511627776 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h5).symm
  have e6' : b6 = (n % 2 ^ 64) / 281474976710656 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h6).symm
  have e7' : b7 = (n % 2 ^ 64) / 72057594037927936 % 256 :=
    fc.natCast_inj (by omega) (by omega) (Value.field.inj h7).symm
  have hpack : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 = n % U64.base := by
    rw [e0', e1', e2', e3', e4', e5', e6', e7']
    unfold U64.pack U64.base
    omega
  rw [hpack] at hwu
  exact ⟨rfl, hwu⟩

theorem evalExpr_u64LitExpr_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {locals : Environment F Nat}
    (n : Nat) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (Lower.qualifyExprF F (TypedLower.u64LitExpr n)) h r h') :
    h' = h ∧ isU64Val (n % U64.base) r := by
  obtain ⟨_, evN⟩ := EvalExprN.ofEvalExpr ev
  exact evalExprN_u64LitExpr_sound fc c n evN

/-- Depth-indexed soundness of `limbsToKlimbsExpr ls`. -/
theorem evalExprN_limbsToKlimbsExpr_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {locals : Environment F Nat} :
    ∀ (ls : List UInt64) {d : Nat} {h h' : Heap F} {r : SourceValue F},
      EvalExprN world d [] locals (Lower.qualifyExprF F (limbsToKlimbsExpr ls)) h r h' →
      Heap.Extends h h' ∧ LRep h' ls r
  | [], _, _, _, _, ev => by
    have hqNil : Lower.qualifyName "KernelPrim::klimbs_nil" = "KernelPrim::klimbs_nil" :=
      qualifyName_kernelPrim "klimbs_nil"
    have hq : Lower.qualifyExprF F (limbsToKlimbsExpr []) =
        .call "KernelPrim::klimbs_nil" (some []) [] := by
      simp only [limbsToKlimbsExpr, callE, Lower.qualifyExprF, Lower.qualifyExpr,
        Aiur.Generic.Expr.map, List.map, Option.map_some, hqNil]
    rw [hq] at ev
    obtain ⟨_, _, cal⟩ := evalExprN_call0_inv ev
    exact c.klimbs_nil _ _ _ (evalFnN_to_evalFn cal)
  | w :: rest, _, _, _, _, ev => by
    have hqCons : Lower.qualifyName "KernelPrim::klimbs_cons" = "KernelPrim::klimbs_cons" :=
      qualifyName_kernelPrim "klimbs_cons"
    have hq : Lower.qualifyExprF F (limbsToKlimbsExpr (w :: rest)) =
        .call "KernelPrim::klimbs_cons" (some [])
          [Lower.qualifyExprF F (TypedLower.u64LitExpr w.toNat),
           Lower.qualifyExprF F (limbsToKlimbsExpr rest)] := by
      simp only [limbsToKlimbsExpr, callE, Lower.qualifyExprF, Lower.qualifyExpr,
        Aiur.Generic.Expr.map, List.map, Option.map_some, hqCons]
    rw [hq] at ev
    obtain ⟨_, vw, vrest, _, hm, _, evw, evrest, calCons⟩ := evalExprN_call2_inv ev
    obtain ⟨rfl, hwu⟩ := evalExprN_u64LitExpr_sound fc c w.toNat evw
    obtain ⟨ext1, hrest⟩ := evalExprN_limbsToKlimbsExpr_sound fc c rest evrest
    rw [Nat.mod_eq_of_lt (u64_toNat_lt_base w)] at hwu
    obtain ⟨ext2, hcons⟩ := c.klimbs_cons w rest vw vrest hm _ _
      ((repU64_iff_isU64Val hm w vw).mpr hwu) hrest (evalFnN_to_evalFn calCons)
    exact ⟨ext1.trans ext2, hcons⟩

/-- Depth-indexed soundness of `natToKlimbsExpr n` for ANY `n : Nat` (including `n ≥ 2^56`):
directly usable inside `TypedBackward`'s `EvalExprN` strong induction! -/
theorem evalExprN_natToKlimbsExpr_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {d : Nat} {locals : Environment F Nat}
    (n : Nat) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (Lower.qualifyExprF F (natToKlimbsExpr n)) h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨ext, hls⟩ := evalExprN_limbsToKlimbsExpr_sound fc c (natToLimbs n) ev
  exact ⟨ext, natToLimbs n, hls, limbsVal_natToLimbs n, canonLimbs_natToLimbs n⟩

/-- `EvalExpr` soundness of `natToKlimbsExpr n` for ANY `n : Nat`. -/
theorem evalExpr_natToKlimbsExpr_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {locals : Environment F Nat}
    (n : Nat) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (Lower.qualifyExprF F (natToKlimbsExpr n)) h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨_, evN⟩ := EvalExprN.ofEvalExpr ev
  exact evalExprN_natToKlimbsExpr_sound fc c n evN


end BundledContracts

end IxCC.AiurBackend.KernelPrimSpec

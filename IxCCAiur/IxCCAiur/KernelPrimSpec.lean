import IxCCAiur.Blake3Spec
import IxCCAiur.WitnessIO
import IxCCAiur.TypedWorld
import IxCCAiur.FieldLowerProof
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
    have e : (⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) = List.utf8Encode cs :=
      (ByteArray.ext (by simp) :
        (⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) =
          (cs.flatMap String.utf8EncodeChar).toByteArray).trans rfl
    have hv : ByteArray.IsValidUTF8 ⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ := ⟨cs, e⟩
    simp [String.fromUTF8?, hv]
  · intro hs
    unfold String.fromUTF8? at hs
    by_cases hv : ByteArray.IsValidUTF8 ⟨bs.toArray⟩
    · obtain ⟨cs, hcs⟩ := hv
      refine ⟨cs, ?_⟩
      have hba : (cs.flatMap String.utf8EncodeChar).toByteArray = bs.toByteArray := by
        exact hcs.symm.trans (ByteArray.ext (by simp))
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

/-- `KernelPrim::klimbs_mul(a b: Limbs) -> Limbs`. -/
def kpKlimbsMulBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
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
              callE (qual "klimbs_add") [vE "prod", vE "shifted"])])])]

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

/-- `KernelPrim::klimbs_pow(base exp: Limbs) -> Limbs`. -/
def kpKlimbsPowBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (callE (qual "klimbs_is_zero") [vE "exp"])
    [(.literal 1, listConsE limbTy (callE (qual "u64_byte") [litE 1]) (listNilE limbTy)),
     (.literal 0,
      letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
      .letValue (.tuple [.bind "half", .bind "r"]) (callE (qual "klimbs_div_mod") [vE "exp", vE "two"]) <|
      letE "sq" (callE (qual "klimbs_pow")
        [callE (qual "klimbs_normalize") [callE (qual "klimbs_mul") [vE "base", vE "base"]],
         callE (qual "klimbs_normalize") [vE "half"]]) <|
      matchE (callE (qual "klimbs_is_zero") [vE "r"])
        [(.literal 1, vE "sq"),
         (.literal 0, callE (qual "klimbs_mul") [vE "base", vE "sq"])])]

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
  callE (qual "klimbs_mul") [vE "a", callE (qual "klimbs_pow") [vE "two", vE "n"]]

/-- `KernelPrim::klimbs_shr(a n: Limbs) -> Limbs`. -/
def kpKlimbsShrBody (qual : String → String) (limbTy : Lower.Ty) : Expr :=
  matchE (.load (vE "a"))
    [(listNilP limbTy, vE "a"),
     (listConsP limbTy "_la" "ra",
      letE "s64" (listConsE limbTy (callE (qual "u64_byte") [litE 64]) (listNilE limbTy)) <|
      matchE (callE (qual "klimbs_le") [vE "s64", vE "n"])
        [(.literal 1,
          callE (qual "klimbs_shr") [vE "ra", callE (qual "klimbs_sub") [vE "n", vE "s64"]]),
         (.literal 0,
          letE "two" (listConsE limbTy (callE (qual "u64_byte") [litE 2]) (listNilE limbTy)) <|
          callE (qual "klimbs_div") [vE "a", callE (qual "klimbs_pow") [vE "two", vE "n"]])])]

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

/-! ### Base Library Contract Proofs (`UInt8::from_field`, `UInt64::{add,eq}`, `UInt32::less_than_fields`) -/

private theorem mem_zip_map_iff {α β γ : Type*} {f : α → β} {g : α → γ}
    {l : List α} {b : β} {c : γ} :
    (b, c) ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, f x = b ∧ g x = c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨a, .inl rfl, rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl, rfl⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨x, hx, rfl, rfl⟩

private theorem u8_from_field_of_check {s : Generic.Source F}
    (hNoFn : checkNoFunction s "UInt8::from_field" = true)
    (hMap : checkMap s "UInt8::from_field" "UInt8::byte_inputs" "UInt8::byte_values" = true)
    (hIn : checkTable s "UInt8::byte_inputs"
      ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) = true)
    (hOut : checkTable s "UInt8::byte_values"
      ((List.range 256).map fun (x : Nat) => .field (x : F)) = true) :
    ∀ v h r h', EvalFn s.world "UInt8::from_field" [v] h r h' →
      r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) := by
  have hNoFn' := checkNoFunction_sound hNoFn
  obtain ⟨m0, hm0, hin, hout⟩ := checkMap_sound hMap
  obtain ⟨ti, hti, hti_rows⟩ := checkTable_sound hIn
  obtain ⟨to_, hto, hto_rows⟩ := checkTable_sound hOut
  intro v h r h' ev
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::from_field" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨x, hx, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      have hxlt : x < 256 := List.mem_range.mp hx
      subst hkeq hreq
      simp only [Generic.constantExpr] at body
      cases body
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, and_true] at hv
      exact ⟨hv, rfl, x, hxlt, hv.symm⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::from_field" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, _, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨x, _, _, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      subst hreq
      simp only [Generic.constantExpr] at body
      cases body

private theorem eval_u64_add_of_lib {world : World F} (fc : FieldCompatible F)
    (lib : U64LibraryWorld world)
    (hAdd : WorldHasFn world "UInt64::add" ["a", "b"] u64AddBody)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : isU64Val a wa) (hb : isU64Val b wb)
    (ev : EvalFn world "UInt64::add" [wa, wb] h r h') :
    ∃ ws, isU64Val ((a + b) % U64.base) ws ∧
      r = .tuple [ws, .field (((a + b) / U64.base : Nat) : F)] ∧ h' = h := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hb
  obtain ⟨_, body⟩ := evalFn_plain_inv hAdd rfl ev
  set va : SourceValue F := .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
    .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]
  set vb : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
    .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]
  have hstep : ∀ {locals : Environment F Nat} (i ai bi ci : Nat) (cin : String)
      {h1 h2 : Heap F} {rv : SourceValue F},
      ai < 256 → bi < 256 → ci < 2 →
      locals.find? (·.1 == "a") = some ("a", va) →
      locals.find? (·.1 == "b") = some ("b", vb) →
      locals.find? (·.1 == cin) = some (cin, .field (ci : F)) →
      projectValue va i = .ok (.field (ai : F)) →
      projectValue vb i = .ok (.field (bi : F)) →
      EvalExpr world [] locals (u64AddStepExpr i cin) h1 rv h2 →
      rv = .tuple [.field (((ai + bi + ci) % 256 : Nat) : F),
                   .field (((ai + bi + ci) / 256 : Nat) : F)] ∧ h2 = h1 := by
    intro locals i ai bi ci cin h1 h2 rv hai hbi hci hla hlb hlc hpa hpb e
    obtain ⟨vsum, _, evSum, calSS⟩ := evalExpr_call1_inv e
    obtain ⟨vab, vc, _, evAB, evC, op2⟩ := evalExpr_binary_inv evSum
    obtain ⟨va', vb', _, evA, evB, op1⟩ := evalExpr_binary_inv evAB
    obtain ⟨via, _, evIa, calA⟩ := evalExpr_call1_inv evA
    obtain ⟨vta, evTa, pra⟩ := evalExpr_index_inv evIa
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla evTa
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calA
    obtain ⟨vib, _, evIb, calB⟩ := evalExpr_call1_inv evB
    obtain ⟨vtb, evTb, prb⟩ := evalExpr_index_inv evIb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evTb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calB
    obtain rfl := binop_add op1
    obtain ⟨vic, _, evIc, calC⟩ := evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlc evIc
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calC
    obtain rfl := binop_add op2
    have hcast : ((ai : F) + (bi : F)) + (ci : F) = ((ai + bi + ci : Nat) : F) := by push_cast; ring
    rw [hcast] at calSS
    exact Gadgets.u8_split_sum_spec lib fc (by omega) calSS
  -- Step 0
  obtain ⟨vs0, vc1, _, ev0, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vsum0, _, evSum0, calSS0⟩ := evalExpr_call1_inv ev0
  obtain ⟨va0, vb0, _, evA0, evB0, op0⟩ := evalExpr_binary_inv evSum0
  obtain ⟨via0, _, evIa0, calA0⟩ := evalExpr_call1_inv evA0
  obtain ⟨vta0, evTa0, pra0⟩ := evalExpr_index_inv evIa0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evTa0
  obtain rfl := Except.ok.inj ((show projectValue va 0 = .ok (.field (a0 : F)) from rfl).symm.trans pra0)
  obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calA0
  obtain ⟨vib0, _, evIb0, calB0⟩ := evalExpr_call1_inv evB0
  obtain ⟨vtb0, evTb0, prb0⟩ := evalExpr_index_inv evIb0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evTb0
  obtain rfl := Except.ok.inj ((show projectValue vb 0 = .ok (.field (b0 : F)) from rfl).symm.trans prb0)
  obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calB0
  obtain rfl := binop_add op0
  have hc0 : (a0 : F) + (b0 : F) = ((a0 + b0 : Nat) : F) := by push_cast; ring
  rw [hc0] at calSS0
  obtain ⟨ht0, rfl⟩ := Gadgets.u8_split_sum_spec lib fc (by omega) calSS0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht0
  obtain ⟨rfl, rfl⟩ := ht0
  -- Steps 1..7
  obtain ⟨vs1, vc2, _, ev1, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨ht1, rfl⟩ := hstep 1 a1 b1 ((a0 + b0) / 256) "c1" ha1 hb1 (by omega)
    (by simp) (by simp) (by simp) rfl rfl ev1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht1; obtain ⟨rfl, rfl⟩ := ht1
  obtain ⟨vs2, vc3, _, ev2, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨ht2, rfl⟩ := hstep 2 a2 b2 ((a1 + b1 + (a0 + b0) / 256) / 256) "c2" ha2 hb2 (by omega)
    (by simp) (by simp) (by simp) rfl rfl ev2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht2; obtain ⟨rfl, rfl⟩ := ht2
  obtain ⟨vs3, vc4, _, ev3, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨ht3, rfl⟩ := hstep 3 a3 b3 ((a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) "c3" ha3 hb3 (by omega)
    (by simp) (by simp) (by simp) rfl rfl ev3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht3; obtain ⟨rfl, rfl⟩ := ht3
  obtain ⟨vs4, vc5, _, ev4, k5⟩ := evalExpr_let_tuple2_inv k4
  obtain ⟨ht4, rfl⟩ := hstep 4 a4 b4 ((a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) "c4"
    ha4 hb4 (by omega) (by simp) (by simp) (by simp) rfl rfl ev4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4; obtain ⟨rfl, rfl⟩ := ht4
  obtain ⟨vs5, vc6, _, ev5, k6⟩ := evalExpr_let_tuple2_inv k5
  obtain ⟨ht5, rfl⟩ := hstep 5 a5 b5 ((a4 + b4 + (a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) / 256) "c5"
    ha5 hb5 (by omega) (by simp) (by simp) (by simp) rfl rfl ev5
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht5; obtain ⟨rfl, rfl⟩ := ht5
  obtain ⟨vs6, vc7, _, ev6, k7⟩ := evalExpr_let_tuple2_inv k6
  obtain ⟨ht6, rfl⟩ := hstep 6 a6 b6 ((a5 + b5 + (a4 + b4 + (a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) / 256) / 256) "c6"
    ha6 hb6 (by omega) (by simp) (by simp) (by simp) rfl rfl ev6
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht6; obtain ⟨rfl, rfl⟩ := ht6
  obtain ⟨vs7, vc8, _, ev7, k8⟩ := evalExpr_let_tuple2_inv k7
  obtain ⟨ht7, rfl⟩ := hstep 7 a7 b7 ((a6 + b6 + (a5 + b5 + (a4 + b4 + (a3 + b3 + (a2 + b2 + (a1 + b1 + (a0 + b0) / 256) / 256) / 256) / 256) / 256) / 256) / 256) "c7"
    ha7 hb7 (by omega) (by simp) (by simp) (by simp) rfl rfl ev7
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht7; obtain ⟨rfl, rfl⟩ := ht7
  obtain ⟨vArr, vC8, _, evArr, evC8, rfl⟩ := evalExpr_tuple2_inv k8
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ :=
    evalExpr_array8_inv evArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evC8
  set c1 := (a0 + b0) / 256
  set c2 := (a1 + b1 + c1) / 256
  set c3 := (a2 + b2 + c2) / 256
  set c4 := (a3 + b3 + c3) / 256
  set c5 := (a4 + b4 + c4) / 256
  set c6 := (a5 + b5 + c5) / 256
  set c7 := (a6 + b6 + c6) / 256
  set c8 := (a7 + b7 + c7) / 256
  have hsound := U64.add_sound
    (s0 := (a0 + b0) % 256) (s1 := (a1 + b1 + c1) % 256)
    (s2 := (a2 + b2 + c2) % 256) (s3 := (a3 + b3 + c3) % 256)
    (s4 := (a4 + b4 + c4) % 256) (s5 := (a5 + b5 + c5) % 256)
    (s6 := (a6 + b6 + c6) % 256) (s7 := (a7 + b7 + c7) % 256)
    (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    (c5 := c5) (c6 := c6) (c7 := c7) (c8 := c8)
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, ⟨_, _, _, _, _, _, _, _,
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    hsound.1.symm, rfl⟩, ?_, rfl⟩
  rw [← hsound.2.1]

private theorem evalExpr_let_array8_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExpr world types
        ([(x0, v0), (x1, v1), (x2, v2), (x3, v3),
          (x4, v4), (x5, v5), (x6, v6), (x7, v7)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem match_zero8_iff {world : World F} {h : Heap F}
    (x0 x1 x2 x3 x4 x5 x6 x7 : F) :
    world.matchPattern [] h (.array (List.replicate 8 (.literal (0 : F))))
      (.tuple [.field x0, .field x1, .field x2, .field x3,
               .field x4, .field x5, .field x6, .field x7]) =
    .ok (if x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0
         then some [] else none) := by
  have hm : ∀ x : F, world.matchPattern [] h (.literal (0 : F)) (.field x) =
      .ok (if x = 0 then some [] else none) := by
    intro x
    simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  have hpat : world.matchPattern [] h (.array (List.replicate 8 (.literal (0 : F))))
      (.tuple [.field x0, .field x1, .field x2, .field x3,
               .field x4, .field x5, .field x6, .field x7]) =
      matchListWith (fun pat value => world.matchPattern [] h pat.val value)
        (List.replicate 8 (.literal (0 : F))).attach
        [.field x0, .field x1, .field x2, .field x3,
         .field x4, .field x5, .field x6, .field x7] := by
    simp [World.matchPattern, matchPatternWith, List.replicate, bind, Except.bind, pure, Except.pure]
  rw [hpat]
  simp only [List.replicate, List.attach, List.attachWith, List.pmap, matchListWith,
    hm, bind, Except.bind, pure, Except.pure]
  by_cases h0 : x0 = 0 <;> simp only [h0, ↓reduceIte, true_and, false_and]
  · by_cases h1 : x1 = 0 <;> simp only [h1, ↓reduceIte, true_and, false_and]
    · by_cases h2 : x2 = 0 <;> simp only [h2, ↓reduceIte, true_and, false_and]
      · by_cases h3 : x3 = 0 <;> simp only [h3, ↓reduceIte, true_and, false_and]
        · by_cases h4 : x4 = 0 <;> simp only [h4, ↓reduceIte, true_and, false_and]
          · by_cases h5 : x5 = 0 <;> simp only [h5, ↓reduceIte, true_and, false_and]
            · by_cases h6 : x6 = 0 <;> simp only [h6, ↓reduceIte, true_and, false_and]
              · by_cases h7 : x7 = 0 <;> simp [h7]

private theorem eval_u64_eq_of_lib {world : World F} (fc : FieldCompatible F)
    (lib : U64LibraryWorld world)
    (hEq : WorldHasFn world "UInt64::eq" ["a", "b"] u64EqBody)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : isU64Val a wa) (hb : isU64Val b wb)
    (ev : EvalFn world "UInt64::eq" [wa, wb] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hb
  obtain ⟨_, body⟩ := evalFn_plain_inv hEq rfl ev
  obtain ⟨va0, va1, va2, va3, va4, va5, va6, va7, _, eva, k1⟩ := evalExpr_let_array8_inv body
  obtain ⟨hva, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hva
  obtain ⟨vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7, _, evb, k2⟩ := evalExpr_let_array8_inv k1
  obtain ⟨hvb, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hvb
  obtain ⟨vscr, _, bs, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv k2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, _, _, _, _, _, _, _,
    ed0, ed1, ed2, ed3, ed4, ed5, ed6, ed7, rfl⟩ := evalExpr_array8_inv evScr
  have hsub : ∀ {locals : Environment F Nat} {na nb : String} {xa xb : Nat}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == na) = some (na, .field (xa : F)) →
      locals.find? (·.1 == nb) = some (nb, .field (xb : F)) →
      EvalExpr world [] locals (.binary .sub (u8f (.var na)) (u8f (.var nb))) h1 rv h2 →
      rv = .field ((xa : F) - (xb : F)) ∧ h2 = h1 := by
    intro locals na nb xa xb h1 h2 rv hna hnb e
    obtain ⟨vl, vr, _, evl, evr, op⟩ := evalExpr_binary_inv e
    obtain ⟨vla, _, evla, cala⟩ := evalExpr_call1_inv evl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hna evla
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib cala
    obtain ⟨vrb, _, evrb, calb⟩ := evalExpr_call1_inv evr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hnb evrb
    obtain ⟨rfl, rfl⟩ := Gadgets.u8_to_field_spec lib calb
    exact ⟨binop_sub op, rfl⟩
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed0
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed1
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed2
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed3
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed4
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed5
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed6
  obtain ⟨rfl, rfl⟩ := hsub (by simp; rfl) (by simp; rfl) ed7
  have hiff := U64.eq_sound fc.u64 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, hsel2⟩
  · rw [match_zero8_iff] at hmatch
    have hall : (a0 : F) - (b0 : F) = 0 ∧ (a1 : F) - (b1 : F) = 0 ∧
        (a2 : F) - (b2 : F) = 0 ∧ (a3 : F) - (b3 : F) = 0 ∧
        (a4 : F) - (b4 : F) = 0 ∧ (a5 : F) - (b5 : F) = 0 ∧
        (a6 : F) - (b6 : F) = 0 ∧ (a7 : F) - (b7 : F) = 0 := by
      by_contra hnot; simp [hnot] at hmatch
    have heq := hiff.mp hall
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evArm
    exact ⟨by simp [heq], rfl⟩
  · rcases selectArm_cons_inv hsel2 with ⟨_, rfl⟩ | ⟨_, hsel3⟩
    · rw [match_zero8_iff] at hnomatch
      have hne : U64.pack a0 a1 a2 a3 a4 a5 a6 a7 ≠ U64.pack b0 b1 b2 b3 b4 b5 b6 b7 := by
        intro heq
        have hall := hiff.mpr heq
        simp [hall] at hnomatch
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evArm
      exact ⟨by simp [hne], rfl⟩
    · exact False.elim (selectArm_nil_inv hsel3)

private theorem eval_u32_compact_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hCompact : WorldHasFn world "UInt32::compact" ["word"] TypedWorld.u32CompactBody)
    {n : Nat} {w r : SourceValue F} {h h' : Heap F}
    (hw : isU32Word n w)
    (ev : EvalFn world "UInt32::compact" [w] h r h') :
    r = .field (n : F) ∧ h' = h := by
  obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
  obtain ⟨_, body⟩ := evalFn_plain_inv hCompact rfl ev
  have hbyte : ∀ (i bi : Nat) (h1 h2 : Heap F) (rv : SourceValue F),
      projectValue (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] : SourceValue F) i =
        .ok (.field (bi : F)) →
      EvalExpr world [] [("word", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
        (u8f (.index (.var "word") i)) h1 rv h2 →
      rv = .field (bi : F) ∧ h2 = h1 := by
    intro i bi h1 h2 rv hp e
    obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv e
    obtain ⟨vw, evw, pr⟩ := evalExpr_index_inv evi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw
    obtain rfl := Except.ok.inj (hp.symm.trans pr)
    exact Gadgets.u8_to_field_spec lib cal
  obtain ⟨v012, v3, _, ev012, ev3, op3⟩ := evalExpr_binary_inv body
  obtain ⟨v01, v2, _, ev01, ev2, op2⟩ := evalExpr_binary_inv ev012
  obtain ⟨v0, v1, _, ev0, ev1, op1⟩ := evalExpr_binary_inv ev01
  obtain ⟨rfl, rfl⟩ := hbyte 0 b0 _ _ _ rfl ev0
  obtain ⟨vc1, vb1, _, evc1, evb1, opm1⟩ := evalExpr_binary_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc1
  obtain ⟨rfl, rfl⟩ := hbyte 1 b1 _ _ _ rfl evb1
  obtain rfl := binop_mul opm1
  obtain rfl := binop_add op1
  obtain ⟨vc2, vb2, _, evc2, evb2, opm2⟩ := evalExpr_binary_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc2
  obtain ⟨rfl, rfl⟩ := hbyte 2 b2 _ _ _ rfl evb2
  obtain rfl := binop_mul opm2
  obtain rfl := binop_add op2
  obtain ⟨vc3, vb3, _, evc3, evb3, opm3⟩ := evalExpr_binary_inv ev3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc3
  obtain ⟨rfl, rfl⟩ := hbyte 3 b3 _ _ _ rfl evb3
  obtain rfl := binop_mul opm3
  obtain rfl := binop_add op3
  refine ⟨?_, rfl⟩
  unfold U32.pack; push_cast; rfl

private theorem eval_u32_from_fields_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hFF : WorldHasFn world "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_fields" [v] h r h') :
    ∃ n, n < U32.base ∧ isU32Word n r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFF rfl ev
  obtain ⟨vb0, vb1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨v0, v1, _, _, e0, e1, cal01⟩ := evalExpr_call2_inv ev01
  obtain ⟨vw0, evw0, _⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw0
  obtain ⟨vw1, evw1, _⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01
  obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vb2, vb3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨v2, v3, _, _, e2, e3, cal23⟩ := evalExpr_call2_inv ev23
  obtain ⟨vw2, evw2, _⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw2
  obtain ⟨vw3, evw3, _⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23
  obtain ⟨rfl, rfl⟩ := ht23
  cases k2 with
  | array hargs =>
    cases hargs with | cons p0 t0 =>
    cases t0 with | cons p1 t1 =>
    cases t1 with | cons p2 t2 =>
    cases t2 with | cons p3 t3 =>
    cases t3
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p3
    exact ⟨U32.pack b0 b1 b2 b3, U32.pack_lt hb0 hb1 hb2 hb3,
      ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, rfl⟩

private theorem eval_u32_from_field_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hCompact : WorldHasFn world "UInt32::compact" ["word"] TypedWorld.u32CompactBody)
    (hFF : WorldHasFn world "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody)
    (hFromField : WorldHasFn world "UInt32::from_field" ["value"] TypedWorld.u32FromFieldBody)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_field" [v] h r h') :
    ∃ n, n < U32.base ∧ v = .field (n : F) ∧ isU32Word n r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFromField rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vword, _, evWord, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evWord
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
  obtain ⟨n, hn, hw, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calFF
  obtain ⟨_, _, evAss, k3⟩ := evalExpr_let_wildcard_inv k2
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vw', _, evw', calC⟩ := evalExpr_call1_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hw calC
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k3
  exact ⟨n, hn, heq.symm, hw, rfl⟩

private theorem eval_u32_less_than_fields_of_lib {world : World F} (fc : FieldCompatible F)
    (lib : U64LibraryWorld world)
    (hCompact : WorldHasFn world "UInt32::compact" ["word"] TypedWorld.u32CompactBody)
    (hFF : WorldHasFn world "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody)
    (hLtf : WorldHasFn world "UInt32::less_than_fields" ["a", "b"] u32LessThanFieldsBody)
    {va vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::less_than_fields" [va, vb] h r h') :
    ∃ a b : Nat, a < U32.base ∧ b < U32.base ∧
      va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .field (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hLtf rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨va', vb', _, eva', evb', _⟩ := evalExpr_tuple2_inv evKey
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  obtain ⟨vleft, _, evLeft, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vp0, _, evp0, calL⟩ := evalExpr_call1_inv evLeft
  obtain ⟨vr0, evr0, _⟩ := evalExpr_project_inv evp0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr0
  obtain ⟨a, ha, hwa, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calL
  obtain ⟨vdiff, _, evDiff, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vp1, _, evp1, calD⟩ := evalExpr_call1_inv evDiff
  obtain ⟨vr1, evr1, _⟩ := evalExpr_project_inv evp1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr1
  obtain ⟨diff, hdiff, hwd, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calD
  obtain ⟨vright, _, evRight, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vp2, _, evp2, calR⟩ := evalExpr_call1_inv evRight
  obtain ⟨vr2, evr2, _⟩ := evalExpr_project_inv evp2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr2
  obtain ⟨b, hb, hwb, rfl⟩ := eval_u32_from_fields_of_lib lib hFF calR
  obtain ⟨_, _, evAss1, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨vl1, vr1', _, evl1, evr1', heq1, _⟩ := evalExpr_assertEq_inv evAss1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evl1
  obtain ⟨vwl, _, evwl, calCL⟩ := evalExpr_call1_inv evr1'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evwl
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hwa calCL
  subst heq1
  obtain ⟨_, _, evAss2, k6⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨vl2, vr2', _, evl2, evr2', heq2, _⟩ := evalExpr_assertEq_inv evAss2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evl2
  obtain ⟨vwr, _, evwr, calCR⟩ := evalExpr_call1_inv evr2'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evwr
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hwb calCR
  subst heq2
  obtain ⟨vbr, _, evBr, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evBr
  obtain ⟨vadd, vsub, _, evAdd, evSub, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vcd, vbf, _, evCD, evBF, opAdd⟩ := evalExpr_binary_inv evAdd
  obtain ⟨vwd', _, evwd', calCD⟩ := evalExpr_call1_inv evCD
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evwd'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_of_lib lib hCompact hwd calCD
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evBF
  obtain rfl := binop_add opAdd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evSub
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero (Blake3Spec.u32Compat_of_fieldCompatible fc)
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss3, k8⟩ := evalExpr_let_wildcard_inv k7
  obtain ⟨vl3, vr3', _, evl3, evr3', heq3, _⟩ := evalExpr_assertEq_inv evAss3
  obtain ⟨vm1, vm2, _, evm1, evm2, opMul⟩ := evalExpr_binary_inv evl3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evm1
  obtain ⟨vm3, v1, _, evm3, ev1, opSub1⟩ := evalExpr_binary_inv evm2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evm3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr3'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k8
  have hbr := (U32.sub_sound (Blake3Spec.u32Compat_of_fieldCompatible fc) ha hb hdiff
    (by simpa [U32.base] using Value.field.inj heq3)).2
  exact ⟨a, b, ha, hb, rfl, rfl,
    by simpa [U32.base] using congrArg (Value.field : F → SourceValue F) hbr, rfl⟩

private theorem eval_u64_from_fields_of_lib {world : World F}
    (lib : U64LibraryWorld world)
    (hFF : WorldHasFn world "UInt64::from_fields" ["raw"] u64FromFieldsBody)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt64::from_fields" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
      v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
      v4 = .field (b4 : F) ∧ v5 = .field (b5 : F) ∧
      v6 = .field (b6 : F) ∧ v7 = .field (b7 : F) ∧
      isU64Val (U64.pack b0 b1 b2 b3 b4 b5 b6 b7) r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFF rfl ev
  obtain ⟨vb0, vb1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨x0, x1, _, _, e0, e1, cal01⟩ := evalExpr_call2_inv ev01
  obtain ⟨vw0, evw0, pr0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw0
  change Except.ok v0 = Except.ok x0 at pr0
  obtain rfl := Except.ok.inj pr0
  obtain ⟨vw1, evw1, pr1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw1
  change Except.ok v1 = Except.ok x1 at pr1
  obtain rfl := Except.ok.inj pr1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01
  obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vb2, vb3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨x2, x3, _, _, e2, e3, cal23⟩ := evalExpr_call2_inv ev23
  obtain ⟨vw2, evw2, pr2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw2
  change Except.ok v2 = Except.ok x2 at pr2
  obtain rfl := Except.ok.inj pr2
  obtain ⟨vw3, evw3, pr3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw3
  change Except.ok v3 = Except.ok x3 at pr3
  obtain rfl := Except.ok.inj pr3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23
  obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨vb4, vb5, _, ev45, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨x4, x5, _, _, e4, e5, cal45⟩ := evalExpr_call2_inv ev45
  obtain ⟨vw4, evw4, pr4⟩ := evalExpr_index_inv e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw4
  change Except.ok v4 = Except.ok x4 at pr4
  obtain rfl := Except.ok.inj pr4
  obtain ⟨vw5, evw5, pr5⟩ := evalExpr_index_inv e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw5
  change Except.ok v5 = Except.ok x5 at pr5
  obtain rfl := Except.ok.inj pr5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht45
  obtain ⟨rfl, rfl⟩ := ht45
  obtain ⟨vb6, vb7, _, ev67, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨x6, x7, _, _, e6, e7, cal67⟩ := evalExpr_call2_inv ev67
  obtain ⟨vw6, evw6, pr6⟩ := evalExpr_index_inv e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw6
  change Except.ok v6 = Except.ok x6 at pr6
  obtain rfl := Except.ok.inj pr6
  obtain ⟨vw7, evw7, pr7⟩ := evalExpr_index_inv e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw7
  change Except.ok v7 = Except.ok x7 at pr7
  obtain rfl := Except.ok.inj pr7
  obtain ⟨ht67, rfl, b6, b7, hb6, hb7, rfl, rfl⟩ := Gadgets.u8_from_fields_spec lib cal67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht67
  obtain ⟨rfl, rfl⟩ := ht67
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, _, _, _, _, _, _, _,
    p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := evalExpr_array8_inv k4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) p7
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩, rfl⟩

/-- Soundness of `checkKernelPrimWorld`: builds `KernelPrimWorld s.world` from the
computable Boolean checks. -/
theorem kernelPrimWorld_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimWorld s.world := by
  simp only [checkKernelPrimWorld, checkKernelPrimBaseTables, checkKernelPrimBaseFns,
    checkKernelPrimFunctions, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hTabs, hNoFF, hMapFF, hInFF, hOutFF,
    hU64, hU64FF, hAdd, hEq, hU32FromB, hU32ToB, hU32Comp, hU32FF, hU32FromF, hU32Ltf, hKP⟩ := h
  have tables := u8TablesMatch_of_check hTabs
  have u64Lib := u64LibraryWorld_of_check s tables hU64
  have u64C := U64Contracts.ofLibraryWorld u64Lib fc
  have hwU64FF := worldHasFn_of_check s (by decide) hU64FF
  have hwAdd := worldHasFn_of_check s (by decide) hAdd
  have hwEq := worldHasFn_of_check s (by decide) hEq
  have hwFromB := worldHasFn_of_check s (by decide) hU32FromB
  have hwToB := worldHasFn_of_check s (by decide) hU32ToB
  have hwComp := worldHasFn_of_check s (by decide) hU32Comp
  have hwFF := worldHasFn_of_check s (by decide) hU32FF
  have hwFromF := worldHasFn_of_check s (by decide) hU32FromF
  have hwLtf := worldHasFn_of_check s (by decide) hU32Ltf
  refine ⟨{
    u64 := u64C
    u8_to_field := fun _ _ _ _ ev => Gadgets.u8_to_field_spec u64Lib ev
    u8_from_field := u8_from_field_of_check hNoFF hMapFF hInFF hOutFF
    u64_from_fields := fun _ _ _ _ _ _ _ _ _ _ _ ev =>
      eval_u64_from_fields_of_lib u64Lib hwU64FF ev
    u64_add := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_add_of_lib fc u64Lib hwAdd ha hb ev
    u64_eq := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_eq_of_lib fc u64Lib hwEq ha hb ev
    u32_from_bytes := fun _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwFromB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_to_bytes := fun _ _ _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwToB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_from_field := fun _ _ _ _ ev => eval_u32_from_field_of_lib u64Lib hwComp hwFF hwFromF ev
    u32_less_than_fields := fun _ _ _ _ _ ev =>
      eval_u32_less_than_fields_of_lib fc u64Lib hwComp hwFF hwLtf ev
  }, ?_⟩
  intro entry hmem
  have hent := (List.all_eq_true.mp hKP) entry hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
  exact worldHasFn_of_check s hent.1 hent.2

/-- Soundness of the base checks alone (`checkKernelPrimBaseTables` + `checkKernelPrimBaseFns`):
builds `KernelPrimBaseContracts s.world` (including `UInt64::{add,from_fields,eq}`) without
requiring any `KernelPrim::*` function. Used for typed word programs, whose lowering emits
`UInt64::add` / `UInt64::from_fields`, which `TypedWorld.checkTypedWorld` does not pin. -/
theorem kernelPrimBaseContracts_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (hT : checkKernelPrimBaseTables s = true) (hF : checkKernelPrimBaseFns s = true) :
    KernelPrimBaseContracts s.world := by
  simp only [checkKernelPrimBaseTables, checkKernelPrimBaseFns, Bool.and_eq_true, and_assoc] at hT hF
  obtain ⟨hTabs, hNoFF, hMapFF, hInFF, hOutFF⟩ := hT
  obtain ⟨hU64, hU64FF, hAdd, hEq, hU32FromB, hU32ToB, hU32Comp, hU32FF, hU32FromF, hU32Ltf⟩ := hF
  have tables := u8TablesMatch_of_check hTabs
  have u64Lib := u64LibraryWorld_of_check s tables hU64
  have u64C := U64Contracts.ofLibraryWorld u64Lib fc
  have hwU64FF := worldHasFn_of_check s (by decide) hU64FF
  have hwAdd := worldHasFn_of_check s (by decide) hAdd
  have hwEq := worldHasFn_of_check s (by decide) hEq
  have hwFromB := worldHasFn_of_check s (by decide) hU32FromB
  have hwToB := worldHasFn_of_check s (by decide) hU32ToB
  have hwComp := worldHasFn_of_check s (by decide) hU32Comp
  have hwFF := worldHasFn_of_check s (by decide) hU32FF
  have hwFromF := worldHasFn_of_check s (by decide) hU32FromF
  have hwLtf := worldHasFn_of_check s (by decide) hU32Ltf
  exact {
    u64 := u64C
    u8_to_field := fun _ _ _ _ ev => Gadgets.u8_to_field_spec u64Lib ev
    u8_from_field := u8_from_field_of_check hNoFF hMapFF hInFF hOutFF
    u64_from_fields := fun _ _ _ _ _ _ _ _ _ _ _ ev =>
      eval_u64_from_fields_of_lib u64Lib hwU64FF ev
    u64_add := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_add_of_lib fc u64Lib hwAdd ha hb ev
    u64_eq := fun _ _ _ _ _ _ _ ha hb ev => eval_u64_eq_of_lib fc u64Lib hwEq ha hb ev
    u32_from_bytes := fun _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwFromB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_to_bytes := fun _ _ _ _ _ _ ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hwToB rfl ev
      exact evalExpr_var_eq (by simp) body
    u32_from_field := fun _ _ _ _ ev => eval_u32_from_field_of_lib u64Lib hwComp hwFF hwFromF ev
    u32_less_than_fields := fun _ _ _ _ _ ev =>
      eval_u32_less_than_fields_of_lib fc u64Lib hwComp hwFF hwLtf ev }

end WorldAndChecker

/-! ## Section 4: Complete Operational `EvalFn` Contracts for All 55 `KernelPrim` Chips -/

section StructuralMapF

variable {F : Type} [Field F]

mutual
private def mapPatF : Generic.Pattern Nat → Generic.Pattern F
  | .literal 0 => .literal 0
  | .literal 1 => .literal 1
  | .literal x => .literal (x : F)
  | .wildcard => .wildcard
  | .bind n => .bind n
  | .global n t => .global n t
  | .orElse l r ns => .orElse (mapPatF l) (mapPatF r) ns
  | .load p => .load (mapPatF p)
  | .record head xs => .record head (mapPatListF xs)
  | .tuple xs => .tuple (mapPatListF xs)
  | .array xs => .array (mapPatListF xs)
  | .repeat p n => .repeat (mapPatF p) n
  | .construct t c xs => .construct t c (mapPatListF xs)
  | .constructAs ps t c xs => .constructAs ps t c (mapPatListF xs)

private def mapPatListF : List (Generic.Pattern Nat) → List (Generic.Pattern F)
  | [] => []
  | p :: ps => mapPatF p :: mapPatListF ps
end

mutual
private theorem mapPatF_eq_map : ∀ p : Generic.Pattern Nat,
    mapPatF (F := F) p = p.map (Nat.cast : Nat → F)
  | .literal 0 => by simp [mapPatF, Generic.Pattern.map]
  | .literal 1 => by simp [mapPatF, Generic.Pattern.map]
  | .literal (x + 2) => by simp [mapPatF, Generic.Pattern.map]
  | .wildcard => by simp [mapPatF, Generic.Pattern.map]
  | .bind _ => by simp [mapPatF, Generic.Pattern.map]
  | .global _ _ => by simp [mapPatF, Generic.Pattern.map]
  | .orElse l r _ => by simp [mapPatF, Generic.Pattern.map, mapPatF_eq_map l, mapPatF_eq_map r]
  | .load p => by simp [mapPatF, Generic.Pattern.map, mapPatF_eq_map p]
  | .record _ xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .tuple xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .array xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .repeat p _ => by simp [mapPatF, Generic.Pattern.map, mapPatF_eq_map p]
  | .construct _ _ xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]
  | .constructAs _ _ _ xs => by simp [mapPatF, Generic.Pattern.map, mapPatListF_eq_map xs]

private theorem mapPatListF_eq_map : ∀ ps : List (Generic.Pattern Nat),
    mapPatListF (F := F) ps = ps.map (Generic.Pattern.map (Nat.cast : Nat → F))
  | [] => rfl
  | p :: ps => by simp [mapPatListF, mapPatF_eq_map p, mapPatListF_eq_map ps]
end

mutual
private def mapExprF : Generic.Expr Nat → Generic.Expr F
  | .literal 0 => .literal 0
  | .literal 1 => .literal 1
  | .literal x => .literal (x : F)
  | .var n => .var n
  | .global n t => .global n t
  | .tuple xs => .tuple (mapExprListF xs)
  | .array xs => .array (mapExprListF xs)
  | .repeat x n => .repeat (mapExprF x) n
  | .index x i => .index (mapExprF x) i
  | .slice x s e => .slice (mapExprF x) s e
  | .construct n ts c xs => .construct n ts c (mapExprListF xs)
  | .constructAs ps t c xs => .constructAs ps t c (mapExprListF xs)
  | .record head xs => .record head (mapExprListF xs)
  | .update ps xs => .update ps (mapExprListF xs)
  | .builtin op xs => .builtin op (mapExprListF xs)
  | .member x f => .member (mapExprF x) f
  | .project x i => .project (mapExprF x) i
  | .letValue p x b => .letValue (mapPatF p) (mapExprF x) (mapExprF b)
  | .store x => .store (mapExprF x)
  | .load x => .load (mapExprF x)
  | .hint t k ch => .hint t (mapExprF k) ch
  | .neg x => .neg (mapExprF x)
  | .binary op x y => .binary op (mapExprF x) (mapExprF y)
  | .call n ts xs => .call n ts (mapExprListF xs)
  | .matchValue x arms => .matchValue (mapExprF x) (mapArmListF arms)
  | .control kind b => .control kind (mapExprF b)

private def mapExprListF : List (Generic.Expr Nat) → List (Generic.Expr F)
  | [] => []
  | x :: xs => mapExprF x :: mapExprListF xs

private def mapArmListF : List (Generic.Pattern Nat × Generic.Expr Nat) →
    List (Generic.Pattern F × Generic.Expr F)
  | [] => []
  | (p, b) :: rest => (mapPatF p, mapExprF b) :: mapArmListF rest
end

mutual
private theorem mapExprF_eq_map : ∀ e : Generic.Expr Nat,
    mapExprF (F := F) e = e.map (Nat.cast : Nat → F)
  | .literal 0 => by simp [mapExprF, Generic.Expr.map]
  | .literal 1 => by simp [mapExprF, Generic.Expr.map]
  | .literal (x + 2) => by simp [mapExprF, Generic.Expr.map]
  | .var _ => by simp [mapExprF, Generic.Expr.map]
  | .global _ _ => by simp [mapExprF, Generic.Expr.map]
  | .tuple xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .array xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .repeat x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .index x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .slice x _ _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .construct _ _ _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .constructAs _ _ _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .record _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .update _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .builtin _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .member x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .project x _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .letValue p x b => by
    simp [mapExprF, Generic.Expr.map, mapPatF_eq_map p, mapExprF_eq_map x, mapExprF_eq_map b]
  | .store x => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .load x => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .hint _ k _ => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map k]
  | .neg x => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x]
  | .binary _ x y => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x, mapExprF_eq_map y]
  | .call _ _ xs => by simp [mapExprF, Generic.Expr.map, mapExprListF_eq_map xs]
  | .matchValue x arms => by
    simp [mapExprF, Generic.Expr.map, mapExprF_eq_map x, mapArmListF_eq_map arms]
  | .control _ b => by simp [mapExprF, Generic.Expr.map, mapExprF_eq_map b]

private theorem mapExprListF_eq_map : ∀ xs : List (Generic.Expr Nat),
    mapExprListF (F := F) xs = xs.map (Generic.Expr.map (Nat.cast : Nat → F))
  | [] => rfl
  | x :: xs => by simp [mapExprListF, mapExprF_eq_map x, mapExprListF_eq_map xs]

private theorem mapArmListF_eq_map : ∀ arms : List (Generic.Pattern Nat × Generic.Expr Nat),
    mapArmListF (F := F) arms =
      arms.map (fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F)))
  | [] => rfl
  | (p, b) :: rest => by
    simp [mapArmListF, mapPatF_eq_map p, mapExprF_eq_map b, mapArmListF_eq_map rest]
end

end StructuralMapF

section ChipProofs

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

omit [DecidableEq F] in
private theorem kpPlain {e : Expr} (hp : isPlainExpr e = true) :
    isPlainExpr (e.map (Nat.cast : Nat → F)) = true := by
  rw [isPlainExpr_map]; exact hp

private theorem kpEvalFn_inv (w : KernelPrimWorld world) {nm : String} {ps : List String}
    {body : Expr} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world nm args h r h')
    (hmem : (nm, ps, body) ∈ expectedKernelPrimFnsNat)
    (hplain : isPlainExpr body = true) :
    args.length = ps.length ∧
    EvalExpr world [] (ps.zip args) (mapExprF (F := F) body) h r h' := by
  have hfn : WorldHasFn world nm ps (elabBody body) :=
    w.hasFn (nm, ps, elabBody body)
      (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)
  have hres := evalFn_plain_inv hfn (kpPlain hplain) ev
  dsimp only [elabBody] at hres
  rw [← mapExprF_eq_map body] at hres
  exact hres

private theorem kpEvalFnN_inv (w : KernelPrimWorld world) {d : Nat} {nm : String}
    {ps : List String} {body : Expr} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d nm args h r h')
    (hmem : (nm, ps, body) ∈ expectedKernelPrimFnsNat)
    (hplain : isPlainExpr body = true) :
    args.length = ps.length ∧
    EvalExprN world d [] (ps.zip args) (mapExprF (F := F) body) h r h' := by
  have hfn : WorldHasFn world nm ps (elabBody body) :=
    w.hasFn (nm, ps, elabBody body)
      (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)
  have hres := evalFnN_plain_inv hfn (kpPlain hplain) ev
  dsimp only [elabBody] at hres
  rw [← mapExprF_eq_map body] at hres
  exact hres

private theorem u64_add_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::add" [vx, vy] h r h') :
    ∃ ws, RepU64 h (u64Mk ((x.toNat + y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))) ws ∧
      r = .tuple [ws, .field (((x.toNat + y.toNat) / U64.base : Nat) : F)] ∧ h' = h := by
  obtain ⟨ws, hws, rfl, rfl⟩ :=
    w.base.u64_add x.toNat y.toNat vx vy h r h'
      ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨ws, ?_, rfl, rfl⟩
  rw [repU64_iff_isU64Val, u64Mk_toNat]
  exact hws

private theorem u64_sub_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::sub_with_borrow" [vx, vy] h r h') :
    ∃ wd, RepU64 h (u64Mk ((x.toNat + U64.base - y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))) wd ∧
      r = .tuple [wd, .field (if x.toNat < y.toNat then 1 else 0)] ∧ h' = h := by
  obtain ⟨wd, hwd, rfl, rfl⟩ :=
    w.base.u64.sub_with_borrow x.toNat y.toNat vx vy h r h'
      ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨wd, ?_, rfl, rfl⟩
  rw [repU64_iff_isU64Val, u64Mk_toNat]
  exact hwd

private theorem u64_mul_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::mul" [vx, vy] h r h') :
    ∃ wlo whi,
      RepU64 h (u64Mk ((x.toNat * y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))) wlo ∧
      RepU64 h (u64Mk ((x.toNat * y.toNat) / U64.base) (by
        have hx' : x.toNat < U64.base := u64_toNat_lt_base x
        have hy' : y.toNat < U64.base := u64_toNat_lt_base y
        exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx' hy'))) whi ∧
      r = .tuple [wlo, whi] ∧ h' = h := by
  obtain ⟨wlo, whi, hlo, hhi, rfl, rfl⟩ :=
    w.base.u64.mul x.toNat y.toNat vx vy h r h'
      ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨wlo, whi, ?_, ?_, rfl, rfl⟩
  · rw [repU64_iff_isU64Val, u64Mk_toNat]; exact hlo
  · rw [repU64_iff_isU64Val, u64Mk_toNat]; exact hhi

private theorem u64_is_zero_rep (w : KernelPrimWorld world) {x : UInt64} {vx r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (ev : EvalFn world "UInt64::is_zero" [vx] h r h') :
    r = .field (if x.toNat = 0 then 1 else 0) ∧ h' = h :=
  w.base.u64.is_zero x.toNat vx h r h' ((repU64_iff_isU64Val h x vx).mp hx) ev

private theorem u64_eq_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::eq" [vx, vy] h r h') :
    r = .field (if x = y then 1 else 0) ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64_eq x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [hr]; by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt64.toNat_inj.mp h)
    simp [hxy, hne]

private theorem u64_and_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::and" [vx, vy] h r h') :
    RepU64 h (x &&& y) r ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64.and x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [repU64_iff_isU64Val, UInt64.toNat_and]; exact hr

private theorem u64_or_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::or" [vx, vy] h r h') :
    RepU64 h (x ||| y) r ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64.or x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [repU64_iff_isU64Val, UInt64.toNat_or]; exact hr

private theorem u64_xor_rep (w : KernelPrimWorld world) {x y : UInt64} {vx vy r : SourceValue F}
    {h h' : Heap F} (hx : RepU64 h x vx) (hy : RepU64 h y vy)
    (ev : EvalFn world "UInt64::xor" [vx, vy] h r h') :
    RepU64 h (x ^^^ y) r ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := w.base.u64.xor x.toNat y.toNat vx vy h r h'
    ((repU64_iff_isU64Val h x vx).mp hx) ((repU64_iff_isU64Val h y vy).mp hy) ev
  refine ⟨?_, rfl⟩
  rw [repU64_iff_isU64Val, UInt64.toNat_xor]; exact hr

/-! ### 4.1 Helper Chips (`u64_byte`, `klimbs_nil`, `klimbs_cons`, `klimbs_step`) -/

theorem eval_u64_byte (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b : Nat} (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::u64_byte" [.field (b : F)] h r h') :
    RepU64 h (u64Mk b (by unfold U64.base; omega)) r ∧ h' = h := by
  obtain ⟨_, body⟩ := kpEvalFn_inv w ev (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vz, _, evz, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨v0, _, ev0, cal0⟩ := evalExpr_call1_inv evz
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
  obtain ⟨rfl, rfl, b0, hb0, heq0⟩ := w.base.u8_from_field _ _ _ _ cal0
  have hb0z : b0 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using (Value.field.inj heq0).symm)
  subst hb0z
  obtain ⟨v0', v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExpr_array8_inv k1
  obtain ⟨vb, _, evb, calb⟩ := evalExpr_call1_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl, _, _, _⟩ := w.base.u8_from_field _ _ _ _ calb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  exact ⟨repU64_of_u8_byte _ hb, rfl⟩

private theorem eval_u64_byte_lit (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b : Nat} (hb : b < 256) {v : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::u64_byte" [.field v] h r h')
    (hv : v = (b : F) := by simp) :
    RepU64 h (u64Mk b (by unfold U64.base; omega)) r ∧ h' = h := by
  subst hv; exact eval_u64_byte fc w hb ev

private theorem eval_const_single_limb (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {d : Nat} {locals : Environment F Nat} {b : Nat} (hbpos : 0 < b) (hb : b < 256)
    {v : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [limbTyF]) "Cons"
        [.call "KernelPrim::u64_byte" (some []) [.literal v],
         .store (.construct "Lists::Node" (some [limbTyF]) "Nil" [])])) h r h')
    (hv : v = (b : F) := by simp) :
    Heap.Extends h h' ∧ RepLimbsC h' b r := by
  obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
    evalExprN_store_listCons_inv ty_subst_nil_arr8 ev
  obtain ⟨_, vbl, _, _, evbl, calb⟩ := evalExprN_call1_inv evhd
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evbl
  obtain ⟨hwb, rfl⟩ := eval_u64_byte_lit fc w hb (evalFnN_to_evalFn calb) hv
  obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
  exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
    [u64Mk b (by unfold U64.base; omega)], lrep_allocCons hwb (lrep_allocNil _),
    by simp [limbsVal_cons, limbsVal_nil, u64Mk_toNat],
    canonLimbs_cons_of_pos canonLimbs_nil (by simp [limbsVal_cons, u64Mk_toNat]; omega)⟩

theorem eval_klimbs_nil (w : KernelPrimWorld world) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_nil" [] h r h') :
    Heap.Extends h h' ∧ LRep h' [] r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 body
  exact ⟨Heap.Extends.snoc _ _, lrep_allocNil _⟩

theorem eval_klimbs_cons (w : KernelPrimWorld world)
    {l : UInt64} {ls : List UInt64} {vw vp r : SourceValue F} {h h' : Heap F}
    (hw : RepU64 h l vw) (hp : LRep h ls vp)
    (ev : EvalFn world "KernelPrim::klimbs_cons" [vw, vp] h r h') :
    Heap.Extends h h' ∧ LRep h' (l :: ls) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_arr8 body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
  exact ⟨Heap.Extends.snoc _ _, lrep_allocCons hw hp⟩

theorem eval_klimbs_step (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {ls : List UInt64} {p r : SourceValue F} {h h' : Heap F}
    (hp : LRep h ls p)
    (ev : EvalFn world "KernelPrim::klimbs_step" [p] h r h') :
    h' = h ∧
    ((ls = [] ∧ ∃ wz, RepU64 h 0 wz ∧ r = .tuple [.field 0, wz, p]) ∨
     (∃ l rest vl vr, ls = l :: rest ∧ RepU64 h l vl ∧ LRep h rest vr ∧
       r = .tuple [.field 1, vl, vr])) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hp body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
  · obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExprN_tuple3_inv evNil
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨_, vz, _, _, evz, calz⟩ := evalExprN_call1_inv e1
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evz
    obtain ⟨hwz, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn calz)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    exact ⟨rfl, .inl ⟨rfl, _, hwz, rfl⟩⟩
  · obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExprN_tuple3_inv evCons
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    exact ⟨rfl, .inr ⟨l, rest, vl, vr, rfl, hvl, hvr, rfl⟩⟩

/-! ### 4.2 Core Multi-Limb `Nat` Chips (`is_zero`, `normalize`, `succ`, `add`, `sub`, `le`, `dec`, `eq`, `beq`) -/

private theorem eval_klimbs_is_zero_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {n : Nat} {p r : SourceValue F} {h h' : Heap F},
      RepLimbs h n p →
      EvalFnN world d "KernelPrim::klimbs_is_zero" [p] h r h' →
      r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro n p r h h' ⟨ls, hl, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hl body with
      ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
      exact ⟨by simp [limbsVal_nil], rfl⟩
    · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evCons
      obtain ⟨_, vlb, _, _, evlb, calZ⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb
      obtain ⟨hz, rfl⟩ := u64_is_zero_rep w hvl (evalFnN_to_evalFn calZ)
      rcases hcase with ⟨hv1, evRec⟩ | ⟨hv0, _, evZero⟩
      · have hl0 : l.toNat = 0 := by
          by_contra hne
          rw [ite_eq_right hne] at hz
          exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
        obtain ⟨d', vrest, _, hlt, evr, calRec⟩ := evalExprN_call1_inv evRec
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr
        obtain ⟨hrec, rfl⟩ := ih d' hlt ⟨rest, hvr, rfl⟩ calRec
        refine ⟨?_, rfl⟩
        rw [hrec, limbsVal_cons, hl0, Nat.zero_add]
        have hpos : 0 < U64.base := by unfold U64.base; omega
        by_cases hrest : limbsVal rest = 0
        · simp [hrest]
        · have hnz : U64.base * limbsVal rest ≠ 0 := Nat.mul_ne_zero (by omega) hrest
          simp [hrest, hnz]
      · have hlnz : l.toNat ≠ 0 := by
          intro h0
          rw [ite_eq_left h0] at hz
          exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        have hnz : limbsVal (l :: rest) ≠ 0 := by rw [limbsVal_cons]; omega
        exact ⟨by simp [hnz], rfl⟩

theorem eval_klimbs_is_zero (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p) (ev : EvalFn world "KernelPrim::klimbs_is_zero" [p] h r h') :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_is_zero_N w d hp evN

private theorem eval_klimbs_normalize_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {n : Nat} {p r : SourceValue F} {h h' : Heap F},
      RepLimbs h n p →
      EvalFnN world d "KernelPrim::klimbs_normalize" [p] h r h' →
      Heap.Extends h h' ∧ RepLimbsC h' n r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro n p r h h' ⟨ls, hl, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hl body with
      ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evNil
      exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, rfl, canonLimbs_nil⟩
    · obtain ⟨vnr, hm1, evRec, k1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨d', vr', _, hlt, evr', calRec⟩ := evalExprN_call1_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
      obtain ⟨ext1, lnr, hlnr, hvnr, hcnr⟩ := ih d' hlt ⟨rest, hvr, rfl⟩ calRec
      rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlnr k1 with
        ⟨rfl, evNRNil⟩ | ⟨hne, evNRCons⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evNRNil
        obtain ⟨_, vlb, _, _, evlb, calZ⟩ := evalExprN_call1_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb
        obtain ⟨hz, rfl⟩ := u64_is_zero_rep w (repU64_heapMono₂ ext1 hvl) (evalFnN_to_evalFn calZ)
        rcases hcase with ⟨hv1, evOutNil⟩ | ⟨hv0, _, evOutOne⟩
        · have hl0 : l.toNat = 0 := by
            by_contra hne0
            rw [ite_eq_right hne0] at hz
            exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evOutNil
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), [], lrep_allocNil _, ?_, canonLimbs_nil⟩
          rw [limbsVal_cons, hl0, ← hvnr]; rfl
        · have hlnz : l.toNat ≠ 0 := by
            intro h0
            rw [ite_eq_left h0] at hz
            exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evOutOne
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
          refine ⟨ext1.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)),
            [l], lrep_allocCons hvl (lrep_allocNil _), ?_, ?_⟩
          · rw [limbsVal_cons, limbsVal_cons, ← hvnr]
          · exact canonLimbs_cons_of_pos canonLimbs_nil (by rw [limbsVal_cons]; omega)
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evNRCons
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
        have hpos := limbsVal_pos_of_ne_nil hcnr hne
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), l :: lnr, lrep_allocCons hvl hlnr, ?_, ?_⟩
        · rw [limbsVal_cons, limbsVal_cons, hvnr]
        · exact canonLimbs_cons_of_pos hcnr (by rw [limbsVal_cons]; unfold U64.base; omega)

theorem eval_klimbs_normalize (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p) (ev : EvalFn world "KernelPrim::klimbs_normalize" [p] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_normalize_N w d hp evN

private theorem eval_klimbs_succ_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {ls : List UInt64} {p r : SourceValue F} {h h' : Heap F},
      LRep h ls p →
      EvalFnN world d "KernelPrim::klimbs_succ" [p] h r h' →
      Heap.Extends h h' ∧ ∃ ls', LRep h' ls' r ∧ limbsVal ls' = limbsVal ls + 1 ∧
        (CanonLimbs ls → CanonLimbs ls') := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ls p r h h' hl evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hl body with
      ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
    · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_arr8 evNil
      obtain ⟨_, v1, _, _, ev1, cal1⟩ := evalExprN_call1_inv evhd
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
      obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
      refine ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        [u64Mk 1 (by unfold U64.base; omega)], lrep_allocCons hw1 (lrep_allocNil _), ?_, fun _ => ?_⟩
      · simp [limbsVal_cons, limbsVal_nil, u64Mk_toNat]
      · exact canonLimbs_cons_of_pos canonLimbs_nil (by simp [limbsVal_cons, u64Mk_toNat])
    · obtain ⟨vsum, vcar, _, evAdd, k1⟩ := evalExprN_let_tuple2_inv evCons
      obtain ⟨_, vla, v1, _, _, _, evla, ev1, calAdd⟩ := evalExprN_call2_inv evAdd
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla
      obtain ⟨_, v1lit, _, _, ev1lit, cal1⟩ := evalExprN_call1_inv ev1
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1lit
      obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
      obtain ⟨ws, hws, htup, rfl⟩ := u64_add_rep w hvl hw1 (evalFnN_to_evalFn calAdd)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
      obtain ⟨rfl, rfl⟩ := htup
      obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
      obtain ⟨_, vc, _, _, evc, calTF⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc
      obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
      have hltl : l.toNat < U64.base := u64_toNat_lt_base l
      have hw1val : (u64Mk 1 (by unfold U64.base; omega)).toNat = 1 := u64Mk_toNat
      have hdiv_le : (l.toNat + 1) / U64.base < 2 := by
        unfold U64.base at *; omega
      rcases hcase with ⟨hc0, evNoCarry⟩ | ⟨hcne, evCarry⟩
      · have hdiv0 : (l.toNat + 1) / U64.base = 0 :=
          fc.natCast_inj (by omega) (by omega) (by simpa [hw1val] using Value.field.inj hc0)
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evNoCarry
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
        refine ⟨Heap.Extends.snoc _ _, _ :: rest, lrep_allocCons hws hvr, ?_, fun hcn => ?_⟩
        · rw [limbsVal_cons, limbsVal_cons, u64Mk_toNat, hw1val]
          unfold U64.base at *; omega
        · exact canonLimbs_cons_of_pos (canonLimbs_tail hcn)
            (by rw [limbsVal_cons, u64Mk_toNat, hw1val]; unfold U64.base at *; omega)
      · have hdiv1 : (l.toNat + 1) / U64.base = 1 := by
          by_contra hne1
          have h0 : (l.toNat + 1) / U64.base = 0 := by
            generalize hq : (l.toNat + 1) / U64.base = q at hdiv_le hne1 ⊢
            omega
          exact hcne (by simp [hw1val, h0])
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evCarry
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨d', vr', _, hlt, evr', calRec⟩ := evalExprN_call1_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
        obtain ⟨ext1, ls1, hls1, hv1, hc1⟩ := ih d' hlt hvr calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: ls1, lrep_allocCons hws hls1, ?_, fun hcn => ?_⟩
        · rw [limbsVal_cons, limbsVal_cons, hv1, u64Mk_toNat, hw1val]
          unfold U64.base at *; omega
        · exact canonLimbs_cons_of_pos (hc1 (canonLimbs_tail hcn))
            (by rw [limbsVal_cons, hv1, u64Mk_toNat, hw1val]; unfold U64.base at *; omega)

theorem eval_klimbs_succ (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p) (ev : EvalFn world "KernelPrim::klimbs_succ" [p] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (n + 1) r := by
  obtain ⟨ls, hl, rfl⟩ := hp
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨ext, ls', hl', hv', _⟩ := eval_klimbs_succ_N fc w d hl evN
  exact ⟨ext, ls', hl', hv'⟩

theorem eval_klimbs_succ_canon (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbsC h n p) (ev : EvalFn world "KernelPrim::klimbs_succ" [p] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (n + 1) r := by
  obtain ⟨ls, hl, rfl, hc⟩ := hp
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨ext, ls', hl', hv', hc'⟩ := eval_klimbs_succ_N fc w d hl evN
  exact ⟨ext, ls', hl', hv', hc' hc⟩

private theorem eval_klimbs_add_carry_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb c : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      c ≤ 1 → RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_add_carry" [pa, pb, .field (c : F)] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (na + nb + c) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb c pa pb r h h' hc ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evANil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
      rcases hcase with ⟨hc0, evB⟩ | ⟨hcne, evSucc⟩
      · have hc_eq : c = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hc0)
        subst hc_eq
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evB
        exact ⟨Heap.Extends.refl _, lb, hlb, by simp [limbsVal_nil]⟩
      · have hc_eq : c = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
          · exact absurd (by simp) hcne
          · rfl
        subst hc_eq
        obtain ⟨_, vb', _, _, evb', calS⟩ := evalExprN_call1_inv evSucc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
        obtain ⟨ext, hr⟩ := eval_klimbs_succ fc w ⟨lb, hlb, rfl⟩ (evalFnN_to_evalFn calS)
        exact ⟨ext, by simpa [limbsVal_nil] using hr⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBNil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hc0, evA⟩ | ⟨hcne, evSucc⟩
        · have hc_eq : c = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hc0)
          subst hc_eq
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evA
          exact ⟨Heap.Extends.refl _, x :: la0, hla, by simp [limbsVal_nil]⟩
        · have hc_eq : c = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
            · exact absurd (by simp) hcne
            · rfl
          subst hc_eq
          obtain ⟨_, va', _, _, eva', calS⟩ := evalExprN_call1_inv evSucc
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
          obtain ⟨ext, hr⟩ := eval_klimbs_succ fc w ⟨x :: la0, hla, rfl⟩ (evalFnN_to_evalFn calS)
          exact ⟨ext, by simpa [limbsVal_nil] using hr⟩
      · obtain ⟨vs1, vc1, _, evAdd1, k1⟩ := evalExprN_let_tuple2_inv evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calAdd1⟩ := evalExprN_call2_inv evAdd1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨ws1, hws1, ht1, rfl⟩ := u64_add_rep w hvla hvlb (evalFnN_to_evalFn calAdd1)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht1
        obtain ⟨rfl, rfl⟩ := ht1
        have hxlt : x.toNat < U64.base := x.toNat_lt
        have hylt : y.toNat < U64.base := y.toNat_lt
        obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hc0, evC0⟩ | ⟨hcne, evC1⟩
        · have hc_eq : c = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hc0)
          subst hc_eq
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evC0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨d', vra', vrb', vc1', _, _, _, hlt, evra', evrb', evc1', calRec⟩ :=
            evalExprN_call3_inv evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨_, vc1v, _, _, evc1v, calTF⟩ := evalExprN_call1_inv evc1'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc1v
          obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
          have hbit : (x.toNat + y.toNat) / U64.base ≤ 1 := by unfold U64.base at *; omega
          obtain ⟨ext1, ls', hls', hvs'⟩ := ih d' hlt hbit ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: ls', lrep_allocCons hws1 hls', ?_⟩
          rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvs', u64Mk_toNat]
          unfold U64.base at *; omega
        · have hc_eq : c = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
            · exact absurd (by simp) hcne
            · rfl
          subst hc_eq
          obtain ⟨vs2, vc2, _, evAdd2, k2⟩ := evalExprN_let_tuple2_inv evC1
          obtain ⟨_, vs1', v1, _, _, _, evs1', ev1, calAdd2⟩ := evalExprN_call2_inv evAdd2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1'
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨ws2, hws2, ht2, rfl⟩ := u64_add_rep w hws1 hw1 (evalFnN_to_evalFn calAdd2)
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht2
          obtain ⟨rfl, rfl⟩ := ht2
          obtain ⟨vtc, _, evTc, k3⟩ := evalExprN_let_bind_inv k2
          obtain ⟨vtf1, vtf2, _, evtf1, evtf2, opAdd⟩ := evalExprN_binary_inv evTc
          obtain ⟨_, vc1v, _, _, evc1v, calTF1⟩ := evalExprN_call1_inv evtf1
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc1v
          obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF1)
          obtain ⟨_, vc2v, _, _, evc2v, calTF2⟩ := evalExprN_call1_inv evtf2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc2v
          obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF2)
          obtain rfl := binop_add opAdd
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 k3
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨d', vra', vrb', vtc', _, _, _, hlt, evra', evrb', evtc', calRec⟩ :=
            evalExprN_call3_inv evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtc'
          have hcast : (((x.toNat + y.toNat) / U64.base : Nat) : F) +
              ((((u64Mk ((x.toNat + y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))).toNat +
                (u64Mk 1 (by unfold U64.base; omega)).toNat) / U64.base : Nat) : F) =
              (((x.toNat + y.toNat) / U64.base +
                ((x.toNat + y.toNat) % U64.base + 1) / U64.base : Nat) : F) := by
            simp only [u64Mk_toNat]; push_cast; rfl
          rw [hcast] at calRec
          have hbit : (x.toNat + y.toNat) / U64.base + ((x.toNat + y.toNat) % U64.base + 1) / U64.base ≤ 1 := by
            unfold U64.base at *; omega
          obtain ⟨ext1, ls', hls', hvs'⟩ := ih d' hlt hbit ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: ls', lrep_allocCons hws2 hls', ?_⟩
          rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvs', u64Mk_toNat,
            u64Mk_toNat, u64Mk_toNat]
          unfold U64.base at *; omega

theorem eval_klimbs_add (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_add" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (na + nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨d', va, vb, v0, _, _, h3, _, eva, evb, ev0, calAC⟩ := evalExprN_call3_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  have hcal : EvalFnN world d' "KernelPrim::klimbs_add_carry" [pa, pb, .field ((0 : Nat) : F)] h3 r h' := by
    simpa [kpQual] using calAC
  obtain ⟨ext, hr⟩ := eval_klimbs_add_carry_N fc w d' (by omega) ha hb hcal
  exact ⟨ext, by simpa using hr⟩

private theorem eval_klimbs_sub_borrow_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb b : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      b ≤ 1 → RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_sub_borrow" [pa, pb, .field (b : F)] h r h' →
      Heap.Extends h h' ∧ ∃ (res : SourceValue F) (br : F), r = .tuple [res, .field br] ∧
        ((br = 0 ∧ nb + b ≤ na ∧ RepLimbs h' (na - (nb + b)) res) ∨
         (br = 1 ∧ na < nb + b)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb b pa pb r h h' hb ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evANil with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, _, _, evBCons⟩
      · obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evBNil
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
        · exact ⟨Heap.Extends.snoc _ _, _, 0, by simp; rfl, .inl ⟨rfl, by simp [limbsVal_nil],
            [], lrep_allocNil _, by simp [limbsVal_nil]⟩⟩
        · exact ⟨Heap.Extends.snoc _ _, _, 1, by simp; rfl, .inr ⟨rfl, by simp [limbsVal_nil]⟩⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBCons
        obtain ⟨_, vb', _, _, evb', calZ⟩ := evalExprN_call1_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
        obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w ⟨y :: lb0, hlb, rfl⟩ (evalFnN_to_evalFn calZ)
        rcases hcase with ⟨hv1, evB0⟩ | ⟨hvne, evBNz⟩
        · have hlb0 : limbsVal (y :: lb0) = 0 := by
            by_contra hne
            rw [ite_eq_right hne] at hz
            exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
          obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evB0
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
          · exact ⟨Heap.Extends.snoc _ _, _, 0, by simp; rfl, .inl ⟨rfl, by simp [limbsVal_nil, hlb0],
              [], lrep_allocNil _, by simp [limbsVal_nil, hlb0]⟩⟩
          · exact ⟨Heap.Extends.snoc _ _, _, 1, by simp; rfl, .inr ⟨rfl, by simp [limbsVal_nil, hlb0]⟩⟩
        · have hlbnz : limbsVal (y :: lb0) ≠ 0 := by
            intro h0
            rw [ite_eq_left h0] at hz
            exact hvne hz
          obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evBNz
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          exact ⟨Heap.Extends.snoc _ _, _, 1, rfl, .inr ⟨rfl, by simp [limbsVal_nil]; omega⟩⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBNil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hb0, evBr0⟩ | ⟨hbne, evBr1⟩
        · have hbeq : b = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hb0)
          subst hbeq
          obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evBr0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          exact ⟨Heap.Extends.refl _, _, 0, rfl,
            .inl ⟨rfl, by simp [limbsVal_nil], x :: la0, hla, by simp [limbsVal_nil]⟩⟩
        · have hbeq : b = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
            · exact absurd (by simp) hbne
            · rfl
          subst hbeq
          obtain ⟨vdiff, vbr, _, evSub1, k1⟩ := evalExprN_let_tuple2_inv evBr1
          obtain ⟨_, vla', v1, _, _, _, evla', ev1, calSub1⟩ := evalExprN_call2_inv evSub1
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨wd, hwd, hts, rfl⟩ := u64_sub_rep w hvla hw1 (evalFnN_to_evalFn calSub1)
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts
          obtain ⟨rfl, rfl⟩ := hts
          obtain ⟨vrr, vbr2, hm1, evRec, k2⟩ := evalExprN_let_tuple2_inv k1
          obtain ⟨d', vra', vnil, vbr', _, _, _, hlt, evra', evnil, evbr', calRec⟩ :=
            evalExprN_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evnil
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbr'
          have hw1val : (u64Mk 1 (by unfold U64.base; omega)).toNat = 1 := u64Mk_toNat
          set br1 : Nat := if x.toNat < 1 then 1 else 0
          have hbr1_cast : (if x.toNat < (u64Mk 1 (by unfold U64.base; omega)).toNat then (1 : F) else 0) = (br1 : F) := by
            simp only [br1, hw1val]; split_ifs <;> simp
          rw [hbr1_cast] at calRec
          obtain ⟨ext1, res', brf, hpair, hsubc⟩ := ih d' hlt (by simp [br1]; split_ifs <;> omega)
            ⟨la0, lrep_mono (Heap.Extends.snoc _ _) hvra, rfl⟩ ⟨[], lrep_allocNil _, rfl⟩ calRec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨vcons, vbr2', _, evConsOut, evBr2', rfl⟩ := evalExprN_tuple2_inv k2
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evConsOut
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBr2'
          have hxlt : x.toNat < U64.base := u64_toNat_lt_base x
          rcases hsubc with ⟨rfl, hle, lsr, hlsr, hvsr⟩ | ⟨rfl, hlt'⟩
          · refine ⟨((Heap.Extends.snoc _ _).trans ext1).trans (Heap.Extends.snoc _ _),
              _, 0, rfl, .inl ⟨rfl, ?_, _ :: lsr, lrep_allocCons hwd hlsr, ?_⟩⟩
            · simp only [limbsVal_cons, limbsVal_nil, br1] at hle ⊢
              by_cases hx0 : x.toNat < 1 <;> simp only [hx0, ↓reduceIte] at hle ⊢ <;> unfold U64.base at * <;> omega
            · rw [limbsVal_cons, limbsVal_cons, hvsr, limbsVal_nil, u64Mk_toNat, hw1val]
              rw [limbsVal_nil] at hle
              simp only [br1] at hle ⊢
              by_cases hx0 : x.toNat < 1 <;> simp only [hx0, ↓reduceIte] at hle ⊢ <;> unfold U64.base at * <;> omega
          · refine ⟨((Heap.Extends.snoc _ _).trans ext1).trans (Heap.Extends.snoc _ _), _, 1, rfl, .inr ⟨rfl, ?_⟩⟩
            simp only [limbsVal_cons, limbsVal_nil, br1] at hlt' ⊢
            by_cases hx0 : x.toNat < 1 <;> simp only [hx0, ↓reduceIte] at hlt' ⊢ <;> unfold U64.base at * <;> omega
      · obtain ⟨vd1, vbr1, _, evSub1, k1⟩ := evalExprN_let_tuple2_inv evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calSub1⟩ := evalExprN_call2_inv evSub1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨wd1, hwd1, hts1, rfl⟩ := u64_sub_rep w hvla hvlb (evalFnN_to_evalFn calSub1)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts1
        obtain ⟨rfl, rfl⟩ := hts1
        have hxlt : x.toNat < U64.base := x.toNat_lt
        have hylt : y.toNat < U64.base := y.toNat_lt
        set br1 : Nat := if x.toNat < y.toNat then 1 else 0
        have hbr1_cast : (if x.toNat < y.toNat then (1 : F) else 0) = (br1 : F) := by
          simp only [br1]; split_ifs <;> simp
        obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hb0, evB0⟩ | ⟨hbne, evB1⟩
        · have hbeq : b = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hb0)
          subst hbeq
          obtain ⟨vrr, vbf, _, evRec, k2⟩ := evalExprN_let_tuple2_inv evB0
          obtain ⟨d', vra', vrb', vbr1', _, _, _, hlt, evra', evrb', evbr1', calRec⟩ :=
            evalExprN_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbr1'
          rw [hbr1_cast] at calRec
          obtain ⟨ext1, res', brf, hpair, hsubc⟩ := ih d' hlt (by simp [br1]; split_ifs <;> omega)
            ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨vcons, vbf', _, evConsOut, evBf', rfl⟩ := evalExprN_tuple2_inv k2
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evConsOut
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBf'
          rcases hsubc with ⟨rfl, hle, lsr, hlsr, hvsr⟩ | ⟨rfl, hlt'⟩
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 0, rfl,
              .inl ⟨rfl, ?_, _ :: lsr, lrep_allocCons hwd1 hlsr, ?_⟩⟩
            · rw [limbsVal_cons, limbsVal_cons]; simp only [br1] at hle; split_ifs at hle <;> unfold U64.base at * <;> omega
            · rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat]
              simp only [br1] at hle ⊢; split_ifs at hle ⊢ <;> unfold U64.base at * <;> omega
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 1, rfl, .inr ⟨rfl, ?_⟩⟩
            rw [limbsVal_cons, limbsVal_cons]; simp only [br1] at hlt'; split_ifs at hlt' <;> unfold U64.base at * <;> omega
        · have hbeq : b = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
            · exact absurd (by simp) hbne
            · rfl
          subst hbeq
          obtain ⟨vd2, vbr2, _, evSub2, k2⟩ := evalExprN_let_tuple2_inv evB1
          obtain ⟨_, vd1', v1, _, _, _, evd1', ev1, calSub2⟩ := evalExprN_call2_inv evSub2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd1'
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨wd2, hwd2, hts2, rfl⟩ := u64_sub_rep w hwd1 hw1 (evalFnN_to_evalFn calSub2)
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts2
          obtain ⟨rfl, rfl⟩ := hts2
          obtain ⟨vtot, _, evTot, k3⟩ := evalExprN_let_bind_inv k2
          obtain ⟨vb1v, vb2v, _, evb1v, evb2v, opAdd⟩ := evalExprN_binary_inv evTot
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1v
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2v
          obtain rfl := binop_add opAdd
          obtain ⟨vrr, vbf, _, evRec, k4⟩ := evalExprN_let_tuple2_inv k3
          obtain ⟨d', vra', vrb', vtot', _, _, _, hlt, evra', evrb', evtot', calRec⟩ :=
            evalExprN_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtot'
          have hw1val : (u64Mk 1 (by unfold U64.base; omega)).toNat = 1 := u64Mk_toNat
          set br2 : Nat := if (x.toNat + U64.base - y.toNat) % U64.base < 1 then 1 else 0
          have hbr2_cast : (if (u64Mk ((x.toNat + U64.base - y.toNat) % U64.base)
              (Nat.mod_lt _ (by unfold U64.base; omega))).toNat <
              (u64Mk 1 (by unfold U64.base; omega)).toNat then (1 : F) else 0) = (br2 : F) := by
            simp only [br2, u64Mk_toNat, hw1val]; split_ifs <;> simp
          rw [hbr1_cast, hbr2_cast, ← Nat.cast_add] at calRec
          have hbits : br1 + br2 ≤ 1 := by
            simp only [br1, br2]; split_ifs <;> unfold U64.base at * <;> omega
          obtain ⟨ext1, res', brf, hpair, hsubc⟩ := ih d' hlt hbits
            ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨vcons, vbf', _, evConsOut, evBf', rfl⟩ := evalExprN_tuple2_inv k4
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evConsOut
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBf'
          rcases hsubc with ⟨rfl, hle, lsr, hlsr, hvsr⟩ | ⟨rfl, hlt'⟩
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 0, rfl,
              .inl ⟨rfl, ?_, _ :: lsr, lrep_allocCons hwd2 hlsr, ?_⟩⟩
            · rw [limbsVal_cons, limbsVal_cons]; simp only [br1, br2] at hle; split_ifs at hle <;> unfold U64.base at * <;> omega
            · rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat,
                u64Mk_toNat, hw1val]
              simp only [br1, br2] at hle ⊢; split_ifs at hle ⊢ <;> unfold U64.base at * <;> omega
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 1, rfl, .inr ⟨rfl, ?_⟩⟩
            rw [limbsVal_cons, limbsVal_cons]; simp only [br1, br2] at hlt'; split_ifs at hlt' <;> unfold U64.base at * <;> omega

theorem eval_klimbs_sub (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_sub" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na - nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vres, vbr, hm1, evSB, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨d', va, vb, v0, _, _, h3, _, eva, evb, ev0, calSB⟩ := evalExprN_call3_inv evSB
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  have hcal : EvalFnN world d' "KernelPrim::klimbs_sub_borrow" [pa, pb, .field ((0 : Nat) : F)] h3 (.tuple [vres, vbr]) hm1 := by
    simpa [kpQual] using calSB
  obtain ⟨ext1, res', br, hpair, hsubc⟩ := eval_klimbs_sub_borrow_N fc w d' (by omega) ha hb hcal
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
  rcases hcase with ⟨hbr1, evNil⟩ | ⟨hbr0, _, evNorm⟩
  · have hlt : na < nb := by
      rcases hsubc with ⟨h0, _, _⟩ | ⟨_, hlt⟩
      · exact absurd ((Value.field.inj hbr1).symm.trans h0) one_ne_zero
      · omega
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evNil
    exact ⟨ext1.trans (Heap.Extends.snoc _ _), [], lrep_allocNil _, by simp [limbsVal_nil]; omega, canonLimbs_nil⟩
  · have ⟨hle, hres⟩ : nb ≤ na ∧ RepLimbs hm1 (na - nb) vres := by
      rcases hsubc with ⟨_, hle, hr⟩ | ⟨h1, _⟩
      · exact ⟨by omega, by simpa using hr⟩
      · exact absurd ((Value.field.inj hbr0).symm.trans h1) zero_ne_one
    obtain ⟨_, vres', _, _, evr', calN⟩ := evalExprN_call1_inv evNorm
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    obtain ⟨ext2, hr'⟩ := eval_klimbs_normalize w hres (evalFnN_to_evalFn calN)
    exact ⟨ext1.trans ext2, hr'⟩

theorem eval_klimbs_dec (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na : Nat} {pa r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa)
    (ev : EvalFn world "KernelPrim::klimbs_dec" [pa] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na - 1) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vone, hm1, evOne, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, honeC⟩ := eval_const_single_limb fc w (b := 1) (by omega) (by omega) evOne
  obtain ⟨_, va', vo', _, _, _, eva', evo', calSub⟩ := evalExprN_call2_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo'
  obtain ⟨ext2, hr⟩ := eval_klimbs_sub fc w (repLimbs_mono ext0 ha) honeC.toRepLimbs (evalFnN_to_evalFn calSub)
  exact ⟨ext0.trans ext2, hr⟩

theorem eval_klimbs_le (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_le" [pa, pb] h r h') :
    Heap.Extends h h' ∧ r = .field (if na ≤ nb then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vres, vbr, hm1, evSB, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨d', va, vb, v0, _, _, h3, _, eva, evb, ev0, calSB⟩ := evalExprN_call3_inv evSB
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  have hcal : EvalFnN world d' "KernelPrim::klimbs_sub_borrow" [pa, pb, .field ((0 : Nat) : F)] h3 (.tuple [vres, vbr]) hm1 := by
    simpa [kpQual] using calSB
  obtain ⟨ext1, res', br, hpair, hsubc⟩ := eval_klimbs_sub_borrow_N fc w d' (by omega) ha hb hcal
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
  rcases hcase with ⟨hbr1, evLit1⟩ | ⟨hbrne, evZ⟩
  · have hlt : na < nb := by
      rcases hsubc with ⟨h0, _, _⟩ | ⟨_, hlt⟩
      · exact absurd ((Value.field.inj hbr1).symm.trans h0) one_ne_zero
      · omega
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit1
    exact ⟨ext1, by simp [show na ≤ nb by omega]⟩
  · have ⟨hle, hres⟩ : nb ≤ na ∧ RepLimbs hm1 (na - nb) vres := by
      rcases hsubc with ⟨_, hle, hr⟩ | ⟨h1, _⟩
      · exact ⟨by omega, by simpa using hr⟩
      · exact absurd (by rw [h1]) hbrne
    obtain ⟨_, vres', _, _, evr', calZ⟩ := evalExprN_call1_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hres (evalFnN_to_evalFn calZ)
    refine ⟨ext1, ?_⟩
    rw [hz]
    by_cases hle' : na ≤ nb
    · have : na - nb = 0 := by omega
      simp [hle', this]
    · have : na - nb ≠ 0 := by omega
      simp [hle', this]

theorem eval_klimbs_lt (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_lt" [pa, pb] h r h') :
    Heap.Extends h h' ∧ r = .field (if na < nb then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨v1, vle, _, ev1, evLe, opSub⟩ := evalExprN_binary_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vb', va', _, _, _, evb', eva', calLe⟩ := evalExprN_call2_inv evLe
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext, hle⟩ := eval_klimbs_le fc w hb ha (evalFnN_to_evalFn calLe)
  subst hle
  obtain rfl := binop_sub opSub
  refine ⟨ext, ?_⟩
  by_cases hlt : na < nb
  · have hnotle : ¬ nb ≤ na := by omega
    simp [hlt, hnotle]
  · have hle' : nb ≤ na := by omega
    simp [hlt, hle']

private theorem eval_klimbs_eq_canon_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {la lb : List UInt64} {pa pb r : SourceValue F} {h h' : Heap F},
      LRep h la pa → LRep h lb pb →
      EvalFnN world d "KernelPrim::klimbs_eq_canon" [pa, pb] h r h' →
      r = .field (if la = lb then 1 else 0) ∧ h' = h := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro la lb pa pb r h h' hla hlb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlb evANil with
        ⟨rfl, ev1⟩ | ⟨hne, ev0⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
        exact ⟨by simp, rfl⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp [hne.symm], rfl⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, ev0⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp, rfl⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calEq⟩ := evalExprN_call2_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨heq, rfl⟩ := u64_eq_rep w hvla hvlb (evalFnN_to_evalFn calEq)
        rcases hcase with ⟨hv1, evRec⟩ | ⟨hv0, _, evZero⟩
        · have hxy : x = y := by
            by_contra hne
            rw [ite_eq_right hne] at heq
            exact one_ne_zero (Value.field.inj (hv1.symm.trans heq))
          subst hxy
          obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨hrec, rfl⟩ := ih d' hlt hvra hvrb calRec
          exact ⟨by simp [hrec], rfl⟩
        · have hxy : x ≠ y := by
            intro heq'
            rw [ite_eq_left heq'] at heq
            exact zero_ne_one (Value.field.inj (hv0.symm.trans heq))
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
          exact ⟨by simp [hxy], rfl⟩

theorem eval_klimbs_eq_canon (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbsC h na pa) (hb : RepLimbsC h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_eq_canon" [pa, pb] h r h') :
    r = .field (if na = nb then 1 else 0) ∧ h' = h := by
  obtain ⟨la, hla, rfl, hca⟩ := ha
  obtain ⟨lb, hlb, rfl, hcb⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨hr, rfl⟩ := eval_klimbs_eq_canon_N w d hla hlb evN
  refine ⟨?_, rfl⟩
  rw [hr]
  by_cases h : la = lb
  · subst h; simp
  · have hne : limbsVal la ≠ limbsVal lb := fun hv => h (canonLimbs_inj hca hcb hv)
    simp [h, hne]

theorem eval_klimbs_beq (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_beq" [pa, pb] h r h') :
    Heap.Extends h h' ∧ r = .field (if na = nb then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vna, vnb, _, _, _, evna, evnb, calEq⟩ := evalExprN_call2_inv body
  obtain ⟨_, va', _, _, eva', calNa⟩ := evalExprN_call1_inv evna
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext1, hca⟩ := eval_klimbs_normalize w ha (evalFnN_to_evalFn calNa)
  obtain ⟨_, vb', _, _, evb', calNb⟩ := evalExprN_call1_inv evnb
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext2, hcb⟩ := eval_klimbs_normalize w (repLimbs_mono ext1 hb) (evalFnN_to_evalFn calNb)
  obtain ⟨hr, rfl⟩ := eval_klimbs_eq_canon w (repLimbsC_mono ext2 hca) hcb (evalFnN_to_evalFn calEq)
  exact ⟨ext1.trans ext2, hr⟩

/-! ### 4.3 Multiplication, Division, GCD, Powers, Bitwise & Shifts -/

private theorem eval_klimbs_mul_single_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {a c : UInt64} {nb : Nat} {va pb vc r : SourceValue F} {h h' : Heap F},
      RepU64 h a va → RepLimbs h nb pb → RepU64 h c vc →
      EvalFnN world d "KernelPrim::klimbs_mul_single" [va, pb, vc] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (a.toNat * nb + c.toNat) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro a c nb va pb vc r h h' hva ⟨lb, hlb, rfl⟩ hvc evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hlb body with
      ⟨rfl, evNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evCons⟩
    · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evNil
      obtain ⟨_, vc', _, _, evc', calZ⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc'
      obtain ⟨hz, rfl⟩ := u64_is_zero_rep w hvc (evalFnN_to_evalFn calZ)
      rcases hcase with ⟨hv1, evOutNil⟩ | ⟨hv0, _, evOutCons⟩
      · have hc0 : c.toNat = 0 := by
          by_contra hne
          rw [ite_eq_right hne] at hz
          exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evOutNil
        exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil, hc0]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evOutCons
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
        exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), [c],
          lrep_allocCons hvc (lrep_allocNil _), by simp [limbsVal_cons, limbsVal_nil]⟩
    · obtain ⟨vlo, vhi, _, evMul, k1⟩ := evalExprN_let_tuple2_inv evCons
      obtain ⟨_, va', vb', _, _, _, eva', evb', calMul⟩ := evalExprN_call2_inv evMul
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
      obtain ⟨wlo, whi, hwlo, hwhi, htm, rfl⟩ := u64_mul_rep w hva hvlb (evalFnN_to_evalFn calMul)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htm
      obtain ⟨rfl, rfl⟩ := htm
      obtain ⟨vsum, vcout, _, evAdd, k2⟩ := evalExprN_let_tuple2_inv k1
      obtain ⟨_, vlo', vc', _, _, _, evlo', evc', calAdd⟩ := evalExprN_call2_inv evAdd
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlo'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc'
      obtain ⟨wsum, hwsum, hta, rfl⟩ := u64_add_rep w hwlo hvc (evalFnN_to_evalFn calAdd)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hta
      obtain ⟨rfl, rfl⟩ := hta
      obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
      obtain ⟨_, vco, _, _, evco, calTF⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evco
      obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
      have halt : a.toNat < U64.base := u64_toNat_lt_base a
      have hylt : y.toNat < U64.base := u64_toNat_lt_base y
      have hclt : c.toNat < U64.base := u64_toNat_lt_base c
      have hhi_lt : (a.toNat * y.toNat) / U64.base + 1 < U64.base := by
        have hb : 2 ≤ U64.base := by unfold U64.base; omega
        have hmul_le : a.toNat * y.toNat ≤ (U64.base - 1) * (U64.base - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul_lt : (U64.base - 1) * (U64.base - 1) < (U64.base - 1) * U64.base :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have h1 : a.toNat * y.toNat < (U64.base - 1) * U64.base := lt_of_le_of_lt hmul_le hmul_lt
        have h2 : (a.toNat * y.toNat) / U64.base < U64.base - 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
        omega
      have hcout_le : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base < 2 := by
        have := Nat.mod_lt (a.toNat * y.toNat) (show 0 < U64.base by unfold U64.base; omega)
        unfold U64.base at *; omega
      rcases hcase with ⟨hc0, evNoC⟩ | ⟨hcne, evYesC⟩
      · have hco0 : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = 0 :=
          fc.natCast_inj (by omega) (by omega) (by simpa [u64Mk_toNat] using Value.field.inj hc0)
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evNoC
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨d', va'', vr'', vhi', _, _, _, hlt, eva'', evr'', evhi', calRec⟩ :=
          evalExprN_call3_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt hva ⟨lb0, hvrb, rfl⟩ hwhi calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lsr, lrep_allocCons hwsum hlsr, ?_⟩
        rw [limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat, u64Mk_toNat,
          u64Mk_toNat]
        have hdm := Nat.div_add_mod (a.toNat * y.toNat) U64.base
        have hdm2 := Nat.div_add_mod ((a.toNat * y.toNat) % U64.base + c.toNat) U64.base
        rw [hco0, Nat.mul_zero, Nat.zero_add] at hdm2
        nlinarith
      · have hco1 : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = 1 := by
          by_contra hne1
          have h0 : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = 0 := by
            generalize hq : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = q at hcout_le hne1 ⊢
            omega
          exact hcne (by simp [u64Mk_toNat, h0])
        obtain ⟨vhi1, _, _, evAddHi, k3⟩ := evalExprN_let_tuple2_wild_right_inv evYesC
        obtain ⟨_, vhi', v1, _, _, _, evhi', ev1, calAddHi⟩ := evalExprN_call2_inv evAddHi
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi'
        obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
        obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
        obtain ⟨whi1, hwhi1, hth, rfl⟩ := u64_add_rep w hwhi hw1 (evalFnN_to_evalFn calAddHi)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hth
        obtain ⟨rfl, rfl⟩ := hth
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 k3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨d', va'', vr'', vhi1', _, _, _, hlt, eva'', evr'', evhi1', calRec⟩ :=
          evalExprN_call3_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi1'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt hva ⟨lb0, hvrb, rfl⟩ hwhi1 calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lsr, lrep_allocCons hwsum hlsr, ?_⟩
        rw [limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat, u64Mk_toNat,
          u64Mk_toNat, u64Mk_toNat, u64Mk_toNat,
          Nat.mod_eq_of_lt hhi_lt]
        have hdm := Nat.div_add_mod (a.toNat * y.toNat) U64.base
        have hdm2 := Nat.div_add_mod ((a.toNat * y.toNat) % U64.base + c.toNat) U64.base
        rw [hco1, Nat.mul_one] at hdm2
        nlinarith

private theorem eval_klimbs_mul_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_mul" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (na * nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evNil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evNil
      exact ⟨Heap.Extends.refl _, [], hla, by simp [limbsVal_nil]⟩
    · obtain ⟨vhi, hm1, evRec, k1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨d', vra', vb', _, _, hlt, evra', evb', calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
      obtain ⟨ext1, lhi, hlhi, hvhi⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ hb calRec
      obtain ⟨vscr, hm1', evScr, hcase⟩ := evalExprN_match_lit_lit_inv k1
      obtain ⟨_, vla', _, _, evla', calZ⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
      obtain ⟨hz, rfl⟩ := u64_is_zero_rep w (repU64_heapMono₂ ext1 hvla) (evalFnN_to_evalFn calZ)
      rcases hcase with ⟨hv1, evA0⟩ | ⟨_, _, evANz⟩
      · have hx0 : x.toNat = 0 := by
          by_contra hne
          rw [ite_eq_right hne] at hz
          exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
        rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlhi evA0 with
          ⟨rfl, evHiNil⟩ | ⟨_, evHiCons⟩
        · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evHiNil
          refine ⟨ext1, [], hlhi, ?_⟩
          rw [limbsVal_nil] at hvhi ⊢
          rw [limbsVal_cons, hx0, Nat.zero_add, Nat.mul_assoc, ← hvhi, Nat.mul_zero]
        · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evHiCons
          obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
          obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lhi, lrep_allocCons hw0 hlhi, ?_⟩
          rw [limbsVal_cons, limbsVal_cons, u64Mk_toNat, hx0, hvhi]; ring
      · obtain ⟨vprod, hm2, evProd, k2⟩ := evalExprN_let_bind_inv evANz
        obtain ⟨ext2, hprod⟩ : Heap.Extends hm1' hm2 ∧ RepLimbs hm2 (x.toNat * nb) vprod := by
          obtain ⟨veq, _, evEqScr, hEqCase⟩ := evalExprN_match_lit_lit_inv evProd
          obtain ⟨_, vla'', v1arg, _, _, _, evla'', ev1arg, calEq⟩ := evalExprN_call2_inv evEqScr
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla''
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1arg
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨heq1, rfl⟩ := u64_eq_rep w (repU64_heapMono₂ ext1 hvla) hw1 (evalFnN_to_evalFn calEq)
          rcases hEqCase with ⟨hv1', evIs1⟩ | ⟨_, _, evNot1⟩
          · have hx1 : x = u64Mk 1 (by unfold U64.base; omega) := by
              by_contra hne
              rw [ite_eq_right hne] at heq1
              exact one_ne_zero (Value.field.inj (hv1'.symm.trans heq1))
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evIs1
            refine ⟨Heap.Extends.refl _, ?_⟩
            rw [hx1, u64Mk_toNat, Nat.one_mul]
            exact repLimbs_mono ext1 hb
          · obtain ⟨d2, vla''', vb'', vz, _, _, _, _, evla''', evb'', evz, calMS⟩ :=
              evalExprN_call3_inv evNot1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'''
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb''
            obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evz
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
            obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
            obtain ⟨ext2, hprod0⟩ := eval_klimbs_mul_single_N fc w d2
              (repU64_heapMono₂ ext1 hvla) (repLimbs_mono ext1 hb) hw0 calMS
            rw [u64Mk_toNat, Nat.add_zero] at hprod0
            exact ⟨ext2, hprod0⟩
        rcases evalExprN_match_list_nil_wild_var_inv (by simp) (lrep_mono ext2 hlhi) k2 with
          ⟨rfl, evHiNil⟩ | ⟨_, evHiCons⟩
        · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evHiNil
          rw [limbsVal_nil] at hvhi
          have heq : x.toNat * nb = limbsVal (x :: la0) * nb := by
            rw [limbsVal_cons, Nat.add_mul, Nat.mul_assoc, ← hvhi, Nat.mul_zero, Nat.add_zero]
          exact ⟨ext1.trans ext2, heq ▸ hprod⟩
        · obtain ⟨vsh, hm3, evSh, k3⟩ := evalExprN_let_bind_inv evHiCons
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evSh
          obtain ⟨_, v0l, _, _, ev0l, cal0'⟩ := evalExprN_call1_inv evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
          obtain ⟨hw0', rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0')
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨_, vp', vsh', _, _, _, evp', evsh', calAdd⟩ := evalExprN_call2_inv k3
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsh'
          have hsh : RepLimbs _ (U64.base * (limbsVal la0 * nb)) _ :=
            ⟨_ :: lhi, lrep_allocCons hw0' (lrep_mono ext2 hlhi),
              by rw [limbsVal_cons, u64Mk_toNat, hvhi, Nat.zero_add]⟩
          obtain ⟨ext3, hadd⟩ := eval_klimbs_add fc w
            (repLimbs_mono (Heap.Extends.snoc _ _) hprod) hsh
            (evalFnN_to_evalFn calAdd)
          have heq : x.toNat * nb + U64.base * (limbsVal la0 * nb) = limbsVal (x :: la0) * nb := by
            rw [limbsVal_cons]; ring
          exact ⟨((ext1.trans ext2).trans (Heap.Extends.snoc _ _)).trans ext3, heq ▸ hadd⟩

theorem eval_klimbs_mul (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_mul" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (na * nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_mul_N fc w d ha hb evN

private theorem eval_divide_grow_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      0 < nb → RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::divide_grow" [pa, pb] h r h' →
      Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
        RepLimbs h' (na / nb) vq ∧ RepLimbs h' (na % nb) vr := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro na nb pa pb r h h' hpos ha hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    obtain ⟨vscr, hm1, evScr, hcase⟩ := evalExprN_match_lit_wild_inv body
    obtain ⟨_, vb', va', _, _, _, evb', eva', calLe⟩ := evalExprN_call2_inv evScr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
    obtain ⟨ext1, hle⟩ := eval_klimbs_le fc w hb ha (evalFnN_to_evalFn calLe)
    rcases hcase with ⟨hv0, evBase⟩ | ⟨hvne, evStep⟩
    · have hlt : na < nb := by
        by_contra hge
        rw [ite_eq_left (by omega)] at hle
        exact zero_ne_one (Value.field.inj (hv0.symm.trans hle))
      obtain ⟨vq, vr, _, evq, evr, rfl⟩ := evalExprN_tuple2_inv evBase
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evq
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, _, rfl,
        ⟨[], lrep_allocNil _, by simp [limbsVal_nil, Nat.div_eq_of_lt hlt]⟩,
        by rw [Nat.mod_eq_of_lt hlt]; exact repLimbs_mono (ext1.trans (Heap.Extends.snoc _ _)) ha⟩
    · have hge : nb ≤ na := by
        by_contra hlt
        rw [ite_eq_right (by omega)] at hle
        exact hvne hle
      obtain ⟨vq, vr, hm2, evRec, k1⟩ := evalExprN_let_tuple2_inv evStep
      obtain ⟨d', va'', vb2, _, _, hltD, eva'', evb2, calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva''
      obtain ⟨_, vb1', vb2', _, _, _, evb1', evb2', calAddB⟩ := evalExprN_call2_inv evb2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2'
      obtain ⟨ext2, h2b⟩ := eval_klimbs_add fc w (repLimbs_mono ext1 hb) (repLimbs_mono ext1 hb)
        (evalFnN_to_evalFn calAddB)
      obtain ⟨ext3, vq', vr', hpair, hq, hr⟩ := ih d' hltD (by omega)
        (repLimbs_mono (ext1.trans ext2) ha) h2b calRec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨vq2, hm3, evQ2, k2⟩ := evalExprN_let_bind_inv k1
      obtain ⟨_, vq1', vq2', _, _, _, evq1', evq2', calAddQ⟩ := evalExprN_call2_inv evQ2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2'
      obtain ⟨ext4, hq2⟩ := eval_klimbs_add fc w hq hq (evalFnN_to_evalFn calAddQ)
      obtain ⟨vscr2, hm4, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv k2
      obtain ⟨_, vb''', vr''', _, _, _, evb''', evr''', calLe2⟩ := evalExprN_call2_inv evScr2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'''
      have ext14 := ((ext1.trans ext2).trans ext3).trans ext4
      obtain ⟨ext5, hle2⟩ := eval_klimbs_le fc w (repLimbs_mono ext14 hb) (repLimbs_mono ext4 hr)
        (evalFnN_to_evalFn calLe2)
      have hdm := div_mod_double (n := na) hpos
      rcases hcase2 with ⟨hv0', evSmall⟩ | ⟨hvne', evBig⟩
      · have hrlt : na % (nb + nb) < nb := by
          by_contra hge'
          rw [ite_eq_left (by omega)] at hle2
          exact zero_ne_one (Value.field.inj (hv0'.symm.trans hle2))
        obtain ⟨hdiv, hmod⟩ := hdm.1 hrlt
        obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evSmall
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
        exact ⟨ext14.trans ext5, _, _, rfl,
          hdiv ▸ repLimbs_mono ext5 hq2, hmod ▸ repLimbs_mono (ext4.trans ext5) hr⟩
      · have hrge : nb ≤ na % (nb + nb) := by
          by_contra hlt'
          rw [ite_eq_right (by omega)] at hle2
          exact hvne' hle2
        obtain ⟨hdiv, hmod⟩ := hdm.2 hrge
        obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evBig
        obtain ⟨_, vq2'', _, _, evq2'', calSucc⟩ := evalExprN_call1_inv evo1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2''
        obtain ⟨ext6, hqsucc⟩ := eval_klimbs_succ fc w (repLimbs_mono ext5 hq2)
          (evalFnN_to_evalFn calSucc)
        obtain ⟨_, vr4, vb4, _, _, _, evr4, evb4, calSub⟩ := evalExprN_call2_inv evo2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb4
        obtain ⟨ext7, hrsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ((ext4.trans ext5).trans ext6) hr)
          (repLimbs_mono ((ext14.trans ext5).trans ext6) hb) (evalFnN_to_evalFn calSub)
        exact ⟨((ext14.trans ext5).trans ext6).trans ext7, _, _, rfl,
          hdiv ▸ repLimbs_mono ext7 hqsucc, hmod ▸ hrsub.toRepLimbs⟩

theorem eval_ordinary_div_mod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::ordinary_div_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
      RepLimbs h' (na / nb) vq ∧ RepLimbs h' (na % nb) vr := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨van, _, evAn, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, va', _, _, eva', calNa⟩ := evalExprN_call1_inv evAn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext1, han⟩ := eval_klimbs_normalize w ha (evalFnN_to_evalFn calNa)
  obtain ⟨vbn, _, evBn, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vb', _, _, evb', calNb⟩ := evalExprN_call1_inv evBn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext2, hbn⟩ := eval_klimbs_normalize w (repLimbs_mono ext1 hb) (evalFnN_to_evalFn calNb)
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨_, vbn', _, _, evbn', calZ⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbn'
  obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hbn.toRepLimbs (evalFnN_to_evalFn calZ)
  rcases hcase with ⟨hv1, evZ⟩ | ⟨hvne, evNz⟩
  · have hb0 : nb = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
    subst hb0
    obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
    exact ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), _, _, rfl,
      ⟨[], lrep_allocNil _, by simp [limbsVal_nil]⟩,
      by simp [Nat.mod_zero]; exact repLimbs_mono (ext2.trans (Heap.Extends.snoc _ _)) han.toRepLimbs⟩
  · have hpos : 0 < nb := by
      by_contra h0; have : nb = 0 := by omega
      rw [ite_eq_left this] at hz; exact hvne hz
    obtain ⟨d', van', vbn'', _, _, _, evan', evbn'', calDG⟩ := evalExprN_call2_inv evNz
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evan'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbn''
    obtain ⟨ext3, vq, vr, rfl, hq, hr⟩ := eval_divide_grow_N fc w d' hpos
      (repLimbs_mono ext2 han.toRepLimbs) hbn.toRepLimbs calDG
    exact ⟨(ext1.trans ext2).trans ext3, vq, vr, rfl, hq, hr⟩

theorem eval_klimbs_div_mod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_div_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
      RepLimbsC h' (na / nb) vq ∧ RepLimbsC h' (na % nb) vr := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vqh, vrh, _, evODM, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, va', vb', _, _, _, eva', evb', calODM⟩ := evalExprN_call2_inv evODM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext1, vq0, vr0, hpair, hq0, hr0⟩ := eval_ordinary_div_mod fc w ha hb (evalFnN_to_evalFn calODM)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨vq, _, evNq, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vq0', _, _, evq0', calNq⟩ := evalExprN_call1_inv evNq
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq0'
  obtain ⟨ext2, hqc⟩ := eval_klimbs_normalize w hq0 (evalFnN_to_evalFn calNq)
  obtain ⟨vr, _, evNr, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, vr0', _, _, evr0', calNr⟩ := evalExprN_call1_inv evNr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
  obtain ⟨ext3, hrc⟩ := eval_klimbs_normalize w (repLimbs_mono ext2 hr0) (evalFnN_to_evalFn calNr)
  have extTot : Heap.Extends _ h' := evN.heap_extends
  have extAfterR : Heap.Extends _ h' := k3.heap_extends
  obtain ⟨_, _, _, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨_, _, _, k5⟩ := evalExprN_let_bind_inv k4
  obtain ⟨_, _, _, k6⟩ := evalExprN_let_bind_inv k5
  obtain ⟨_, _, _, k7⟩ := evalExprN_let_wildcard_inv k6
  obtain ⟨_, _, _, hcase⟩ := evalExprN_match_lit_lit_inv k7
  rcases hcase with ⟨_, evZ⟩ | ⟨_, _, evNz⟩
  · obtain ⟨_, _, _, evOut⟩ := evalExprN_let_wildcard_inv evZ
    obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evOut
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
    exact ⟨extTot, _, _, rfl,
      repLimbsC_mono (ext3.trans extAfterR) hqc,
      repLimbsC_mono extAfterR hrc⟩
  · obtain ⟨_, _, _, evOut⟩ := evalExprN_let_wildcard_inv evNz
    obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evOut
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
    exact ⟨extTot, _, _, rfl,
      repLimbsC_mono (ext3.trans extAfterR) hqc,
      repLimbsC_mono extAfterR hrc⟩

theorem eval_klimbs_div (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_div" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na / nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vq, _, _, evDM, k1⟩ := evalExprN_let_tuple2_wild_right_inv body
  obtain ⟨_, va', vb', _, _, _, eva', evb', calDM⟩ := evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext, vq', _, hpair, hq, _⟩ := eval_klimbs_div_mod fc w ha hb (evalFnN_to_evalFn calDM)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, _⟩ := hpair
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) k1
  exact ⟨ext, hq⟩

theorem eval_klimbs_mod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na % nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vr, _, evDM, k1⟩ := evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨_, va', vb', _, _, _, eva', evb', calDM⟩ := evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext, _, vr', hpair, _, hr⟩ := eval_klimbs_div_mod fc w ha hb (evalFnN_to_evalFn calDM)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨_, rfl⟩ := hpair
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) k1
  exact ⟨ext, hr⟩

private theorem eval_klimbs_gcd_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_gcd" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.gcd na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro na nb pa pb r h h' ha hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv body
    obtain ⟨_, vb', _, _, evb', calZ⟩ := evalExprN_call1_inv evScr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
    obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hb (evalFnN_to_evalFn calZ)
    rcases hcase with ⟨hv1, evA⟩ | ⟨_, _, evRec⟩
    · have hb0 : nb = 0 := by
        by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
      subst hb0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evA
      exact ⟨Heap.Extends.refl _, by simpa [Nat.gcd_zero_right] using ha⟩
    · obtain ⟨d', vb'', vm, _, _, hlt, evb'', evm, calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb''
      obtain ⟨_, va''', vb''', _, _, _, eva''', evb''', calMod⟩ := evalExprN_call2_inv evm
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'''
      obtain ⟨ext1, hmod⟩ := eval_klimbs_mod fc w ha hb (evalFnN_to_evalFn calMod)
      obtain ⟨ext2, hgcd⟩ := ih d' hlt (repLimbs_mono ext1 hb) hmod.toRepLimbs calRec
      exact ⟨ext1.trans ext2, by rwa [gcd_step] at hgcd⟩

theorem eval_klimbs_gcd (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_gcd" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.gcd na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_gcd_N fc w d ha hb evN

private theorem eval_klimbs_pow_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_pow" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (na ^ nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro na nb pa pb r h h' ha hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv body
    obtain ⟨_, ve', _, _, eve', calZ⟩ := evalExprN_call1_inv evScr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve'
    obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hb (evalFnN_to_evalFn calZ)
    rcases hcase with ⟨hv1, evOne⟩ | ⟨_, _, evStep⟩
    · have hb0 : nb = 0 := by
        by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
      subst hb0
      obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_arr8 evOne
      obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv evhd
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
      obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
      exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        [u64Mk 1 (by unfold U64.base; omega)], lrep_allocCons hw1 (lrep_allocNil _),
        by simp [limbsVal_cons, limbsVal_nil, u64Mk_toNat]⟩
    · obtain ⟨vtwo, hm0, evTwo, k1⟩ := evalExprN_let_bind_inv evStep
      obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
      have htwo := htwoC.toRepLimbs
      obtain ⟨vhalf, vr, hm1, evDM, k2⟩ := evalExprN_let_tuple2_inv k1
      obtain ⟨_, ve'', vt'', _, _, _, eve'', evt'', calDM⟩ := evalExprN_call2_inv evDM
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt''
      obtain ⟨ext1, vq', vr', hpair, hhalf, hrem⟩ := eval_klimbs_div_mod fc w
        (repLimbs_mono ext0 hb) htwo (evalFnN_to_evalFn calDM)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨vsq, hm2, evSq, k3⟩ := evalExprN_let_bind_inv k2
      obtain ⟨d', vb2, vhn, _, _, hlt, evb2, evhn, calPow⟩ := evalExprN_call2_inv evSq
      obtain ⟨_, vmul, _, _, evmul, calNb2⟩ := evalExprN_call1_inv evb2
      obtain ⟨_, va1, va2, _, _, _, eva1, eva2, calMul⟩ := evalExprN_call2_inv evmul
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva2
      obtain ⟨ext2, hmul⟩ := eval_klimbs_mul fc w (repLimbs_mono (ext0.trans ext1) ha)
        (repLimbs_mono (ext0.trans ext1) ha) (evalFnN_to_evalFn calMul)
      obtain ⟨ext3, hsqn⟩ := eval_klimbs_normalize w hmul (evalFnN_to_evalFn calNb2)
      obtain ⟨_, vh', _, _, evh', calNh⟩ := evalExprN_call1_inv evhn
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
      obtain ⟨ext4, hhn⟩ := eval_klimbs_normalize w
        (repLimbs_mono (ext2.trans ext3) hhalf.toRepLimbs) (evalFnN_to_evalFn calNh)
      obtain ⟨ext5, hpow⟩ := ih d' hlt (repLimbs_mono ext4 hsqn.toRepLimbs) hhn.toRepLimbs calPow
      have extMid : Heap.Extends hm1 hm2 := ((ext2.trans ext3).trans ext4).trans ext5
      obtain ⟨vscr2, _, evScr2, hcase2⟩ := evalExprN_match_lit_lit_inv k3
      obtain ⟨_, vr'', _, _, evr'', calZr⟩ := evalExprN_call1_inv evScr2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
      obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w (repLimbs_mono extMid hrem.toRepLimbs)
        (evalFnN_to_evalFn calZr)
      rcases hcase2 with ⟨hv1', evEven⟩ | ⟨hv0', _, evOdd⟩
      · have hmod0 : nb % 2 = 0 := by
          by_contra hne; rw [ite_eq_right hne] at hzr; exact one_ne_zero (Value.field.inj (hv1'.symm.trans hzr))
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evEven
        exact ⟨(ext0.trans ext1).trans extMid, by rwa [pow_even hmod0] at hpow⟩
      · have hmod1 : nb % 2 = 1 := by
          have hne : nb % 2 ≠ 0 := by
            intro h0; rw [ite_eq_left h0] at hzr; exact zero_ne_one (Value.field.inj (hv0'.symm.trans hzr))
          omega
        obtain ⟨_, va3, vsq', _, _, _, eva3, evsq', calMul2⟩ := evalExprN_call2_inv evOdd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsq'
        obtain ⟨ext6, hres⟩ := eval_klimbs_mul fc w
          (repLimbs_mono ((ext0.trans ext1).trans extMid) ha) hpow (evalFnN_to_evalFn calMul2)
        exact ⟨((ext0.trans ext1).trans extMid).trans ext6, by rwa [pow_odd hmod1] at hres⟩

theorem eval_klimbs_pow (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_pow" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (na ^ nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_pow_N fc w d ha hb evN

private theorem eval_klimbs_land_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_land" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.land na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evANil
      exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil]⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evBNil
        exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calAnd⟩ := evalExprN_call2_inv evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨hwand, rfl⟩ := u64_and_rep w hvla hvlb (evalFnN_to_evalFn calAnd)
        obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), (x &&& y) :: lsr, lrep_allocCons hwand hlsr, ?_⟩
        rw [limbsVal_cons, hvsr, limbs_land_cons]

theorem eval_klimbs_land (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_land" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.land na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_land_N w d ha hb evN

private theorem eval_klimbs_lor_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_lor" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.lor na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evANil
      exact ⟨Heap.Extends.refl _, lb, hlb, by simp [limbsVal_nil]⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBNil
        exact ⟨Heap.Extends.refl _, x :: la0, hla, by simp [limbsVal_nil]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calOr⟩ := evalExprN_call2_inv evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨hwor, rfl⟩ := u64_or_rep w hvla hvlb (evalFnN_to_evalFn calOr)
        obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), (x ||| y) :: lsr, lrep_allocCons hwor hlsr, ?_⟩
        rw [limbsVal_cons, hvsr, limbs_lor_cons]

theorem eval_klimbs_lor (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_lor" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.lor na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_lor_N w d ha hb evN

private theorem eval_klimbs_xor_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_xor" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.xor na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evANil
      exact ⟨Heap.Extends.refl _, lb, hlb, by simp [limbsVal_nil]⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBNil
        exact ⟨Heap.Extends.refl _, x :: la0, hla, by simp [limbsVal_nil]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calXor⟩ := evalExprN_call2_inv evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨hwxor, rfl⟩ := u64_xor_rep w hvla hvlb (evalFnN_to_evalFn calXor)
        obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), (x ^^^ y) :: lsr, lrep_allocCons hwxor hlsr, ?_⟩
        rw [limbsVal_cons, hvsr, limbs_xor_cons]

theorem eval_klimbs_xor (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_xor" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.xor na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_xor_N w d ha hb evN

theorem eval_klimbs_shl (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_shl" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.shiftLeft na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨_, va', vp, _, _, _, eva', evp, calMul⟩ := evalExprN_call2_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨_, vt', vn', _, _, _, evt', evn', calPow⟩ := evalExprN_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hb) (evalFnN_to_evalFn calPow)
  obtain ⟨ext2, hmul⟩ := eval_klimbs_mul fc w (repLimbs_mono (ext0.trans ext1) ha) hpow
    (evalFnN_to_evalFn calMul)
  exact ⟨(ext0.trans ext1).trans ext2, by change RepLimbs h' (na <<< nb) r; rw [Nat.shiftLeft_eq]; exact hmul⟩

private theorem eval_klimbs_shr_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_shr" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbsC h' (Nat.shiftRight na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, _hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evANil
      refine ⟨Heap.Extends.refl _, [], hla, ?_, canonLimbs_nil⟩
      simp [limbsVal_nil]
    · obtain ⟨vs64, _, evS64, kMatch⟩ := evalExprN_let_bind_inv evACons
      obtain ⟨ext0, hs64C⟩ := eval_const_single_limb fc w (b := 64) (by omega) (by omega) evS64
      have hs64 := hs64C.toRepLimbs
      obtain ⟨vscr, h1, evScr, hcase⟩ := evalExprN_match_lit_lit_inv kMatch
      obtain ⟨_, vs64', vn', _, _, _, evs64', evn', calLe⟩ := evalExprN_call2_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs64'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn'
      obtain ⟨ext1, hvscr⟩ := eval_klimbs_le fc w hs64 (repLimbs_mono ext0 hb) (evalFnN_to_evalFn calLe)
      rcases hcase with ⟨hv1, evRec⟩ | ⟨hv0, _, evSmall⟩
      · have hle : 64 ≤ nb := by
          by_contra hlt
          rw [ite_eq_right hlt] at hvscr
          exact one_ne_zero (Value.field.inj (hv1.symm.trans hvscr))
        obtain ⟨d', vra', vsub, _, _, hltD, evra', evsub, calRec⟩ := evalExprN_call2_inv evRec
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨_, vn'', vs64'', _, _, _, evn'', evs64'', calSub⟩ := evalExprN_call2_inv evsub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs64''
        obtain ⟨ext2, hsubC⟩ := eval_klimbs_sub fc w
          (repLimbs_mono (ext0.trans ext1) hb) (repLimbs_mono ext1 hs64) (evalFnN_to_evalFn calSub)
        have hExt := (ext0.trans ext1).trans ext2
        obtain ⟨ext3, hrec⟩ := ih d' hltD ⟨la0, lrep_mono hExt hvra, rfl⟩ hsubC.toRepLimbs calRec
        refine ⟨hExt.trans ext3, ?_⟩
        have hshift : Nat.shiftRight (limbsVal (x :: la0)) nb = Nat.shiftRight (limbsVal la0) (nb - 64) := by
          change (limbsVal (x :: la0)) >>> nb = (limbsVal la0) >>> (nb - 64)
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, limbsVal_cons]
          have hpow : 2 ^ nb = 2 ^ 64 * 2 ^ (nb - 64) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hle]
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hxlt : x.toNat < 2 ^ 64 := x.toFin.isLt
          have hdiv : (x.toNat + 2 ^ 64 * limbsVal la0) / 2 ^ 64 = limbsVal la0 := by
            rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hxlt, Nat.zero_add]
          have hbase : U64.base = 2 ^ 64 := rfl
          rw [hbase, hdiv]
        rw [hshift]
        exact hrec
      · obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv evSmall
        obtain ⟨ext2, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
        have htwo := htwoC.toRepLimbs
        obtain ⟨_, va', vp, _, _, _, eva', evp, calDiv⟩ := evalExprN_call2_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
        obtain ⟨_, vt', vn'', _, _, _, evt', evn'', calPow⟩ := evalExprN_call2_inv evp
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn''
        have hExt012 := (ext0.trans ext1).trans ext2
        obtain ⟨ext3, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono hExt012 hb) (evalFnN_to_evalFn calPow)
        obtain ⟨ext4, hdiv⟩ := eval_klimbs_div fc w
          (repLimbs_mono (hExt012.trans ext3) ⟨x :: la0, hla, rfl⟩) hpow (evalFnN_to_evalFn calDiv)
        exact ⟨(hExt012.trans ext3).trans ext4, by
          change RepLimbsC h' ((limbsVal (x :: la0)) >>> nb) r
          rw [Nat.shiftRight_eq_div_pow]; exact hdiv⟩

theorem eval_klimbs_shr (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_shr" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (Nat.shiftRight na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_shr_N fc w d ha hb evN

/-! ### 4.4 `TypedRep` Scalar / Word Bridge Chips (`of_u64`, `to_u64`, `of_field`, `to_field`) -/

theorem eval_klimbs_of_u64 (w : KernelPrimWorld world)
    {n : Nat} {vw r : SourceValue F} {h h' : Heap F}
    (hw : isU64Val n vw)
    (ev : EvalFn world "KernelPrim::klimbs_of_u64" [vw] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨u, rfl, hu⟩ := isU64Val_to_repU64 h hw
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv body
  obtain ⟨_, vw', _, _, evw', calZ⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨hz, rfl⟩ := u64_is_zero_rep w hu (evalFnN_to_evalFn calZ)
  rcases hcase with ⟨hv1, evNil⟩ | ⟨hv0, _, evCons⟩
  · have hu0 : u.toNat = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evNil
    exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil, hu0], canonLimbs_nil⟩
  · have hunz : u.toNat ≠ 0 := by
      intro h0; rw [ite_eq_left h0] at hz; exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
    obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
      evalExprN_store_listCons_inv ty_subst_nil_arr8 evCons
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
    exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
      [u], lrep_allocCons hu (lrep_allocNil _), by simp [limbsVal_cons, limbsVal_nil],
      canonLimbs_cons_of_pos canonLimbs_nil (by rw [limbsVal_cons]; omega)⟩

theorem eval_klimbs_to_u64 (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_to_u64" [px] h r h') :
    Heap.Extends h h' ∧ n < U64.base ∧ isU64Val n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vn, _, evNrm, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vx', _, _, evx', calNrm⟩ := evalExprN_call1_inv evNrm
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨ext1, ls, hls, hvls, _⟩ := eval_klimbs_normalize w hx (evalFnN_to_evalFn calNrm)
  rcases evalExprN_match_list_var_inv (by simp) hls k1 with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
  · obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evNil
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
    obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
    rw [← hvls, limbsVal_nil]
    refine ⟨ext1, by unfold U64.base; omega, ?_⟩
    have := (repU64_iff_isU64Val _ _ _).mp hw0
    simpa [u64Mk_toNat] using this
  · obtain ⟨rfl, evSingle⟩ := evalExprN_match_list_nil_only_var_inv (by simp) hvr evCons
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evSingle
    have hn : n = l.toNat := by rw [← hvls, limbsVal_cons, limbsVal_nil]; omega
    rw [hn]
    exact ⟨ext1, u64_toNat_lt_base l, (repU64_iff_isU64Val _ _ _).mp hvl⟩

theorem eval_klimbs_of_field (w : KernelPrimWorld world)
    {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KernelPrim::klimbs_of_field" [vx] h r h') :
    Heap.Extends h h' ∧ ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧ RepLimbsC h' n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vw, _, _, evw, calOfU64⟩ := evalExprN_call1_inv body
  obtain ⟨_, vx', _, _, evx', calFF⟩ := evalExprN_call1_inv evw
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨n, hn, rfl, hwu, rfl⟩ := w.base.u64.from_field _ _ _ _ (evalFnN_to_evalFn calFF)
  obtain ⟨ext, hrc⟩ := eval_klimbs_of_u64 w hwu (evalFnN_to_evalFn calOfU64)
  exact ⟨ext, n, hn, rfl, hrc⟩

theorem eval_klimbs_to_field (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_to_field" [px] h r h') :
    Heap.Extends h h' ∧ n < natLimit ∧ r = .field (n : F) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vw, _, _, evw, calTF⟩ := evalExprN_call1_inv body
  obtain ⟨_, vx', _, _, evx', calToU64⟩ := evalExprN_call1_inv evw
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨ext, _, hwu⟩ := eval_klimbs_to_u64 fc w hx (evalFnN_to_evalFn calToU64)
  obtain ⟨hn, rfl, rfl⟩ := w.base.u64.to_field n _ _ _ _ hwu (evalFnN_to_evalFn calTF)
  exact ⟨ext, hn, rfl⟩

theorem eval_klimbs_of_u32 (w : KernelPrimWorld world)
    {n : Nat} {vw r : SourceValue F} {h h' : Heap F}
    (hw : isU32Word n vw)
    (ev : EvalFn world "KernelPrim::klimbs_of_u32" [vw] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hw
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vb, _, evB, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vw', _, _, evw', calToB⟩ := evalExprN_call1_inv evB
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨rfl, rfl⟩ := w.base.u32_to_bytes _ _ _ _ _
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ (evalFnN_to_evalFn calToB)
  obtain ⟨vz, _, evZ, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, v0, _, _, ev0, calZ⟩ := evalExprN_call1_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  obtain ⟨rfl, rfl, _⟩ := w.base.u8_from_field _ _ _ _ (evalFnN_to_evalFn calZ)
  obtain ⟨_, va, _, _, eva, calOfU64⟩ := evalExprN_call1_inv k2
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExprN_array8_inv eva
  obtain ⟨vb0, evb0, pr0⟩ := evalExprN_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0
  change Except.ok (.field (b0 : F)) = Except.ok u0 at pr0
  obtain rfl := Except.ok.inj pr0
  obtain ⟨vb1, evb1, pr1⟩ := evalExprN_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1
  change Except.ok (.field (b1 : F)) = Except.ok u1 at pr1
  obtain rfl := Except.ok.inj pr1
  obtain ⟨vb2, evb2, pr2⟩ := evalExprN_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2
  change Except.ok (.field (b2 : F)) = Except.ok u2 at pr2
  obtain rfl := Except.ok.inj pr2
  obtain ⟨vb3, evb3, pr3⟩ := evalExprN_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb3
  change Except.ok (.field (b3 : F)) = Except.ok u3 at pr3
  obtain rfl := Except.ok.inj pr3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e7
  have hwu64 : isU64Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
               .field 0, .field 0, .field 0, .field 0]) := by
    refine ⟨b0, b1, b2, b3, 0, 0, 0, 0, hb0, hb1, hb2, hb3,
      by omega, by omega, by omega, by omega, by unfold U64.pack U32.pack; omega, by simp⟩
  exact eval_klimbs_of_u64 w hwu64 (evalFnN_to_evalFn calOfU64)

theorem eval_klimbs_to_u32 (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_to_u32" [px] h r h') :
    Heap.Extends h h' ∧ n < U32.base ∧ isU32Word n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vw, _, evW, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vx', _, _, evx', calToU64⟩ := evalExprN_call1_inv evW
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨ext, _, hwu⟩ := eval_klimbs_to_u64 fc w hx (evalFnN_to_evalFn calToU64)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwu
  obtain ⟨_, _, evA4, k2⟩ := evalExprN_let_wildcard_inv k1
  obtain ⟨vl4, vr4, _, evl4, evr4, heq4, _⟩ := evalExprN_assertEq_inv evA4
  obtain ⟨_, vi4, _, _, evi4, cal4⟩ := evalExprN_call1_inv evl4
  obtain ⟨vw4, evw4, pr4⟩ := evalExprN_index_inv evi4
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw4
  change Except.ok (.field (b4 : F)) = Except.ok vi4 at pr4
  obtain rfl := Except.ok.inj pr4
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal4)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr4
  have hb4z : b4 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq4)
  obtain ⟨_, _, evA5, k3⟩ := evalExprN_let_wildcard_inv k2
  obtain ⟨vl5, vr5, _, evl5, evr5, heq5, _⟩ := evalExprN_assertEq_inv evA5
  obtain ⟨_, vi5, _, _, evi5, cal5⟩ := evalExprN_call1_inv evl5
  obtain ⟨vw5, evw5, pr5⟩ := evalExprN_index_inv evi5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw5
  change Except.ok (.field (b5 : F)) = Except.ok vi5 at pr5
  obtain rfl := Except.ok.inj pr5
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal5)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr5
  have hb5z : b5 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq5)
  obtain ⟨_, _, evA6, k4⟩ := evalExprN_let_wildcard_inv k3
  obtain ⟨vl6, vr6, _, evl6, evr6, heq6, _⟩ := evalExprN_assertEq_inv evA6
  obtain ⟨_, vi6, _, _, evi6, cal6⟩ := evalExprN_call1_inv evl6
  obtain ⟨vw6, evw6, pr6⟩ := evalExprN_index_inv evi6
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw6
  change Except.ok (.field (b6 : F)) = Except.ok vi6 at pr6
  obtain rfl := Except.ok.inj pr6
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal6)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr6
  have hb6z : b6 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq6)
  obtain ⟨_, _, evA7, k5⟩ := evalExprN_let_wildcard_inv k4
  obtain ⟨vl7, vr7, _, evl7, evr7, heq7, _⟩ := evalExprN_assertEq_inv evA7
  obtain ⟨_, vi7, _, _, evi7, cal7⟩ := evalExprN_call1_inv evl7
  obtain ⟨vw7, evw7, pr7⟩ := evalExprN_index_inv evi7
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw7
  change Except.ok (.field (b7 : F)) = Except.ok vi7 at pr7
  obtain rfl := Except.ok.inj pr7
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal7)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr7
  have hb7z : b7 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq7)
  obtain ⟨_, va, _, _, eva, calFB⟩ := evalExprN_call1_inv k5
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv eva
  obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
  change Except.ok (.field (b0 : F)) = Except.ok u0 at pr0
  obtain rfl := Except.ok.inj pr0
  obtain ⟨vw1, evw1, pr1⟩ := evalExprN_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw1
  change Except.ok (.field (b1 : F)) = Except.ok u1 at pr1
  obtain rfl := Except.ok.inj pr1
  obtain ⟨vw2, evw2, pr2⟩ := evalExprN_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw2
  change Except.ok (.field (b2 : F)) = Except.ok u2 at pr2
  obtain rfl := Except.ok.inj pr2
  obtain ⟨vw3, evw3, pr3⟩ := evalExprN_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw3
  change Except.ok (.field (b3 : F)) = Except.ok u3 at pr3
  obtain rfl := Except.ok.inj pr3
  obtain ⟨rfl, rfl⟩ := w.base.u32_from_bytes _ _ _ _ (evalFnN_to_evalFn calFB)
  have hpack : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 = U32.pack b0 b1 b2 b3 := by
    subst hb4z hb5z hb6z hb7z; unfold U64.pack U32.pack; omega
  rw [hpack]
  exact ⟨ext, U32.pack_lt hb0 hb1 hb2 hb3,
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩⟩

theorem eval_klimbs_low_u64 (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u64" [px] h r h') :
    h' = h ∧ isU64Val (n % U64.base) r := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evNil
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
    obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
    refine ⟨rfl, ?_⟩
    have h0 := (repU64_iff_isU64Val _ _ _).mp hw0
    simpa [limbsVal_nil, u64Mk_toNat] using h0
  · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evCons
    have hmod : limbsVal (l :: rest) % U64.base = l.toNat := by
      rw [limbsVal_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u64_toNat_lt_base l)]
    rw [hmod]
    exact ⟨rfl, (repU64_iff_isU64Val _ _ _).mp hvl⟩

theorem eval_klimbs_low_u32 (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u32" [px] h r h') :
    h' = h ∧ isU32Word (n % U32.base) r := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨vz, _, evZ, k1⟩ := evalExprN_let_bind_inv evNil
    obtain ⟨_, v0, _, _, ev0, calZ⟩ := evalExprN_call1_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
    obtain ⟨rfl, rfl, _⟩ := w.base.u8_from_field _ _ _ _ (evalFnN_to_evalFn calZ)
    obtain ⟨_, va, _, _, eva, calFB⟩ := evalExprN_call1_inv k1
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv eva
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
    obtain ⟨rfl, rfl⟩ := w.base.u32_from_bytes _ _ _ _ (evalFnN_to_evalFn calFB)
    refine ⟨rfl, 0, 0, 0, 0, by omega, by omega, by omega, by omega, ?_, by simp⟩
    simp [limbsVal_nil, U32.pack]
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hpack, rfl⟩ :=
      (repU64_iff_isU64Val _ _ _).mp hvl
    obtain ⟨_, va, _, _, eva, calFB⟩ := evalExprN_call1_inv evCons
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv eva
    obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
    change Except.ok (.field (b0 : F)) = Except.ok u0 at pr0
    obtain rfl := Except.ok.inj pr0
    obtain ⟨vw1, evw1, pr1⟩ := evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw1
    change Except.ok (.field (b1 : F)) = Except.ok u1 at pr1
    obtain rfl := Except.ok.inj pr1
    obtain ⟨vw2, evw2, pr2⟩ := evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw2
    change Except.ok (.field (b2 : F)) = Except.ok u2 at pr2
    obtain rfl := Except.ok.inj pr2
    obtain ⟨vw3, evw3, pr3⟩ := evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw3
    change Except.ok (.field (b3 : F)) = Except.ok u3 at pr3
    obtain rfl := Except.ok.inj pr3
    obtain ⟨rfl, rfl⟩ := w.base.u32_from_bytes _ _ _ _ (evalFnN_to_evalFn calFB)
    have hmod : limbsVal (l :: rest) % U32.base = U32.pack b0 b1 b2 b3 := by
      rw [limbsVal_cons, hpack]
      unfold U64.base U32.base U64.pack U32.pack
      omega
    rw [hmod]
    exact ⟨rfl, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩

theorem eval_klimbs_low_u16 (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u16" [px] h r h') :
    h' = h ∧ r = .field ((n % 65536 : Nat) : F) := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
    simp [limbsVal_nil]
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, _, _, _, _, _, _, hpack, rfl⟩ :=
      (repU64_iff_isU64Val _ _ _).mp hvl
    obtain ⟨v0, v1, _, ev0, ev1, opAdd⟩ := evalExprN_binary_inv evCons
    obtain ⟨_, vi0, _, _, evi0, cal0⟩ := evalExprN_call1_inv ev0
    obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv evi0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
    change Except.ok (.field (b0 : F)) = Except.ok vi0 at pr0
    obtain rfl := Except.ok.inj pr0
    obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal0)
    obtain ⟨vc, vb1, _, evc, evb1, opMul⟩ := evalExprN_binary_inv ev1
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evc
    obtain ⟨_, vi1, _, _, evi1, cal1⟩ := evalExprN_call1_inv evb1
    obtain ⟨vw1, evw1, pr1⟩ := evalExprN_index_inv evi1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw1
    change Except.ok (.field (b1 : F)) = Except.ok vi1 at pr1
    obtain rfl := Except.ok.inj pr1
    obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal1)
    obtain rfl := binop_mul opMul
    obtain rfl := binop_add opAdd
    have hmod : limbsVal (l :: rest) % 65536 = b0 + 256 * b1 := by
      rw [limbsVal_cons, hpack]
      unfold U64.base U64.pack
      omega
    rw [hmod]
    refine ⟨rfl, ?_⟩
    push_cast; rfl

theorem eval_klimbs_low_u8 (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u8" [px] h r h') :
    h' = h ∧ r = .field ((n % 256 : Nat) : F) := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
    simp [limbsVal_nil]
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, _, _, _, _, _, _, _, hpack, rfl⟩ :=
      (repU64_iff_isU64Val _ _ _).mp hvl
    obtain ⟨_, vi0, _, _, evi0, cal0⟩ := evalExprN_call1_inv evCons
    obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv evi0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
    change Except.ok (.field (b0 : F)) = Except.ok vi0 at pr0
    obtain rfl := Except.ok.inj pr0
    obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal0)
    have hmod : limbsVal (l :: rest) % 256 = b0 := by
      rw [limbsVal_cons, hpack]
      unfold U64.base U64.pack
      omega
    rw [hmod]
    exact ⟨rfl, rfl⟩

/-! ### 4.5 Signed `Int` Multi-Limb Chip Contracts -/

theorem eval_int_norm (w : KernelPrimWorld world)
    {s : F} {n : Nat} {pm r : SourceValue F} {h h' : Heap F}
    (hs : s = 0 ∨ s = 1) (hm : RepLimbs h n pm)
    (ev : EvalFn world "KernelPrim::int_norm" [.field s, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (intOfSignMag s n) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vmag, _, evMag, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vm', _, _, evm', calN⟩ := evalExprN_call1_inv evMag
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext1, hmc⟩ := eval_klimbs_normalize w hm (evalFnN_to_evalFn calN)
  obtain ⟨vneg, _, evNeg, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨vs', v1mz, _, evs', ev1mz, opMul⟩ := evalExprN_binary_inv evNeg
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs'
  obtain ⟨v1, vz, _, ev1, evz, opSub⟩ := evalExprN_binary_inv ev1mz
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vmag', _, _, evmag', calZ⟩ := evalExprN_call1_inv evz
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmag'
  obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hmc.toRepLimbs (evalFnN_to_evalFn calZ)
  subst hz
  obtain rfl := binop_sub opSub
  obtain rfl := binop_mul opMul
  obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv k2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
  refine ⟨ext1, s * (1 - if n = 0 then (1 : F) else 0), vmag, n, ?_, rfl, hmc, ?_,
    intOfSignMag_norm_sign s n hs⟩
  · by_cases hn : n = 0
    · simp [hn]
    · simp [hn, hs]
  · intro hn; simp [hn]

theorem eval_int_neg_raw (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h z va)
    (ev : EvalFn world "KernelPrim::int_neg" [va] h r h') :
    Heap.Extends h h' ∧ RepInt h' (-z) r := by
  obtain ⟨s, p, n, hs, rfl, hmc, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vs, vm, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨_, vns, vm', _, _, _, evns, evm', calN⟩ := evalExprN_call2_inv k1
  obtain ⟨v1, vs', _, ev1, evs', opSub⟩ := evalExprN_binary_inv evns
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs'
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext, hr⟩ := eval_int_norm w (bit_sub_one hs) hmc (evalFnN_to_evalFn calN)
  have hneg : intOfSignMag (1 - s) n = -(intOfSignMag s n) := by
    rcases hs with rfl | rfl <;> simp [intOfSignMag_zero, intOfSignMag_one]
  exact ⟨ext, hneg ▸ hr⟩

theorem eval_int_neg (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h z va)
    (ev : EvalFn world "KernelPrim::int_neg" [va] h r h') :
    Heap.Extends h h' ∧ RepInt h' (-z) r :=
  eval_int_neg_raw w ha.toRaw ev

theorem eval_int_nat_abs_raw (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h z va)
    (ev : EvalFn world "KernelPrim::int_nat_abs" [va] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' z.natAbs r := by
  obtain ⟨s, p, n, hs, rfl, hmc, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vm, _, eva, k1⟩ := evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨_, rfl⟩ := hva
  obtain ⟨_, vm', _, _, evm', calN⟩ := evalExprN_call1_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext, hr⟩ := eval_klimbs_normalize w hmc (evalFnN_to_evalFn calN)
  exact ⟨ext, by rwa [intOfSignMag_natAbs s n hs]⟩

theorem eval_int_nat_abs (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h z va)
    (ev : EvalFn world "KernelPrim::int_nat_abs" [va] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' z.natAbs r :=
  eval_int_nat_abs_raw w ha.toRaw ev

theorem eval_int_add_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_add" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za + zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vsb, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨vs1, vs2, _, evs1, evs2, opSub⟩ := evalExprN_binary_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2
  obtain rfl := binop_sub opSub
  rcases hcase with ⟨hdiff0, evSame⟩ | ⟨hdiffNe, evDiff⟩
  · have hseq : sa = sb := sub_eq_zero.mp (Value.field.inj hdiff0)
    subst hseq
    obtain ⟨_, vsa', vsum, _, _, _, evsa', evsum, calN⟩ := evalExprN_call2_inv evSame
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨_, vma', vmb', _, _, _, evma', evmb', calAdd⟩ := evalExprN_call2_inv evsum
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
    obtain ⟨ext1, hadd⟩ := eval_klimbs_add fc w hma hmb (evalFnN_to_evalFn calAdd)
    obtain ⟨ext2, hr⟩ := eval_int_norm w hsa hadd (evalFnN_to_evalFn calN)
    exact ⟨ext1.trans ext2, (intOfSignMag_add_same sa na nb hsa) ▸ hr⟩
  · have hsne : sa ≠ sb := fun h => hdiffNe (by simp [h])
    obtain ⟨vle, _, evLe, hcase2⟩ := evalExprN_match_lit_wild_inv evDiff
    obtain ⟨_, vma', vmb', _, _, _, evma', evmb', calLe⟩ := evalExprN_call2_inv evLe
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
    obtain ⟨ext1, hle⟩ := eval_klimbs_le fc w hma hmb (evalFnN_to_evalFn calLe)
    rcases hcase2 with ⟨hv1, evLe1⟩ | ⟨hvne, evGt⟩
    · have hnab : na ≤ nb := by
        by_contra hlt; rw [ite_eq_right hlt] at hle; exact one_ne_zero (Value.field.inj (hv1.symm.trans hle))
      obtain ⟨_, vsb', vsub, _, _, _, evsb', evsub, calN⟩ := evalExprN_call2_inv evLe1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsb'
      obtain ⟨_, vmb'', vma'', _, _, _, evmb'', evma'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma''
      obtain ⟨ext2, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hmb)
        (repLimbs_mono ext1 hma) (evalFnN_to_evalFn calSub)
      obtain ⟨ext3, hr⟩ := eval_int_norm w hsb hsub.toRepLimbs (evalFnN_to_evalFn calN)
      exact ⟨(ext1.trans ext2).trans ext3, (intOfSignMag_add_diff_le hsa hsb hsne hnab) ▸ hr⟩
    · have hgt : ¬ na ≤ nb := by
        intro hle'; rw [ite_eq_left hle'] at hle; exact hvne hle
      obtain ⟨_, vsa', vsub, _, _, _, evsa', evsub, calN⟩ := evalExprN_call2_inv evGt
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
      obtain ⟨_, vma'', vmb'', _, _, _, evma'', evmb'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
      obtain ⟨ext2, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hma)
        (repLimbs_mono ext1 hmb) (evalFnN_to_evalFn calSub)
      obtain ⟨ext3, hr⟩ := eval_int_norm w hsa hsub.toRepLimbs (evalFnN_to_evalFn calN)
      exact ⟨(ext1.trans ext2).trans ext3, (intOfSignMag_add_diff_gt hsa hsb hsne hgt) ▸ hr⟩

theorem eval_int_add (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_add" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za + zb) r :=
  eval_int_add_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_sub_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_sub" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za - zb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, va', vnb, _, _, _, eva', evnb, calAdd⟩ := evalExprN_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨_, vb', _, _, evb', calNeg⟩ := evalExprN_call1_inv evnb
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext1, hneg⟩ := eval_int_neg_raw w hb (evalFnN_to_evalFn calNeg)
  obtain ⟨ext2, hr⟩ := eval_int_add_raw fc w (repIntRaw_mono ext1 ha) hneg.toRaw (evalFnN_to_evalFn calAdd)
  exact ⟨ext1.trans ext2, by rwa [Int.sub_eq_add_neg]⟩

theorem eval_int_sub (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_sub" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za - zb) r :=
  eval_int_sub_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_mul_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_mul" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za * zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vsb, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨vsx, _, evSx, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨vadd, v2ab, _, evAdd, ev2ab, opSub⟩ := evalExprN_binary_inv evSx
  obtain ⟨vs1, vs2, _, evs1, evs2, opAdd⟩ := evalExprN_binary_inv evAdd
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2
  obtain rfl := binop_add opAdd
  obtain ⟨v2a, vs3, _, ev2a, evs3, opM2⟩ := evalExprN_binary_inv ev2ab
  obtain ⟨v2, vs4, _, ev2, evs4, opM1⟩ := evalExprN_binary_inv ev2a
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs4
  obtain rfl := binop_mul opM1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs3
  obtain rfl := binop_mul opM2
  obtain rfl := binop_sub opSub
  obtain ⟨vs1', _, evS1, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨vsx', v1za, _, evsx', ev1za, opM3⟩ := evalExprN_binary_inv evS1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsx'
  obtain ⟨v1a, vza, _, ev1a, evza, opSub1⟩ := evalExprN_binary_inv ev1za
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1a
  obtain ⟨_, vma', _, _, evma', calZa⟩ := evalExprN_call1_inv evza
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
  obtain ⟨hza, rfl⟩ := eval_klimbs_is_zero w hma (evalFnN_to_evalFn calZa)
  subst hza; obtain rfl := binop_sub opSub1; obtain rfl := binop_mul opM3
  obtain ⟨vs2', _, evS2, k5⟩ := evalExprN_let_bind_inv k4
  obtain ⟨vs1'', v1zb, _, evs1'', ev1zb, opM4⟩ := evalExprN_binary_inv evS2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1''
  obtain ⟨v1b, vzb, _, ev1b, evzb, opSub2⟩ := evalExprN_binary_inv ev1zb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1b
  obtain ⟨_, vmb', _, _, evmb', calZb⟩ := evalExprN_call1_inv evzb
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
  obtain ⟨hzb, rfl⟩ := eval_klimbs_is_zero w hmb (evalFnN_to_evalFn calZb)
  subst hzb; obtain rfl := binop_sub opSub2; obtain rfl := binop_mul opM4
  obtain ⟨_, vs2'', vmul, _, _, _, evs2'', evmul, calN⟩ := evalExprN_call2_inv k5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2''
  obtain ⟨_, vma'', vmb'', _, _, _, evma'', evmb'', calMul⟩ := evalExprN_call2_inv evmul
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma''
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
  obtain ⟨ext1, hmul⟩ := eval_klimbs_mul fc w hma hmb (evalFnN_to_evalFn calMul)
  have hbit : (((sa + sb - (2 : F) * sa * sb) * (1 - if na = 0 then (1 : F) else 0)) *
      (1 - if nb = 0 then (1 : F) else 0) = 0) ∨
      (((sa + sb - (2 : F) * sa * sb) * (1 - if na = 0 then (1 : F) else 0)) *
      (1 - if nb = 0 then (1 : F) else 0) = 1) :=
    bit_mul_bit (bit_mul_bit (bit_xor_bit hsa hsb)
      (by by_cases h : na = 0 <;> simp [h])) (by by_cases h : nb = 0 <;> simp [h])
  obtain ⟨ext2, hr⟩ := eval_int_norm w (by simpa using hbit) hmul (evalFnN_to_evalFn calN)
  exact ⟨ext1.trans ext2, by simpa [intOfSignMag_mul sa sb na nb hsa hsb] using hr⟩

theorem eval_int_mul (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_mul" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za * zb) r :=
  eval_int_mul_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_emod_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_emod" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.emod zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  rw [intOfSignMag_emod_sign_indep sa sb na nb hsb]
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨_, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_wild_left_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨_, rfl⟩ := hvb
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨_, vmb', _, _, evmb', calZb⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
  obtain ⟨hzb, rfl⟩ := eval_klimbs_is_zero w hmb (evalFnN_to_evalFn calZb)
  rcases hcase with ⟨hv1, evB0⟩ | ⟨hvne, evBNz⟩
  · have hb0 : nb = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzb; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzb))
    subst hb0
    obtain ⟨_, vsa', vma', _, _, _, evsa', evma', calN⟩ := evalExprN_call2_inv evB0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨ext, hr⟩ := eval_int_norm w hsa hma (evalFnN_to_evalFn calN)
    have hmod0 : (intOfSignMag sa na).emod (intOfSignMag sb 0) = intOfSignMag sa na := by
      rw [intOfSignMag_zero_mag]; exact Int.emod_zero _
    exact ⟨ext, hmod0.symm ▸ hr⟩
  · have hbnz : nb ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzb; exact hvne hzb
    obtain ⟨vr0, _, evR0, k3⟩ := evalExprN_let_bind_inv evBNz
    obtain ⟨_, vma', vmb'', _, _, _, evma', evmb'', calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
    obtain ⟨ext1, hr0⟩ := eval_klimbs_mod fc w hma hmb (evalFnN_to_evalFn calMod)
    obtain ⟨vscr2, _, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv k3
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    subst hzr; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    rcases hcase2 with ⟨hnegNz, evSub⟩ | ⟨hother, evKeep⟩
    · have hcond : sa = 1 ∧ na % nb ≠ 0 := by
        have h1 := Value.field.inj hnegNz
        rcases hsa with rfl | rfl
        · simp at h1
        · by_cases hr : na % nb = 0
          · simp [hr] at h1
          · exact ⟨rfl, hr⟩
      obtain ⟨rfl, hrnz⟩ := hcond
      obtain ⟨_, v0, vsub, _, _, _, ev0, evsub, calN⟩ := evalExprN_call2_inv evSub
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
      obtain ⟨_, vmb3, vr0'', _, _, _, evmb3, evr0'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
      obtain ⟨ext2, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hmb) hr0.toRepLimbs
        (evalFnN_to_evalFn calSub)
      obtain ⟨ext3, hr⟩ := eval_int_norm w (.inl rfl) hsub.toRepLimbs (evalFnN_to_evalFn calN)
      rw [intOfSignMag_emod_pos_neg_nz hbnz hrnz, ← intOfSignMag_zero (F := F)]
      exact ⟨(ext1.trans ext2).trans ext3, hr⟩
    · have hcond : sa = 0 ∨ na % nb = 0 := by
        rcases hsa with rfl | rfl
        · exact .inl rfl
        · by_cases hr : na % nb = 0
          · exact .inr hr
          · exact absurd (by simp [hr]) hother
      obtain ⟨_, v0, vr0'', _, _, _, ev0, evr0'', calN⟩ := evalExprN_call2_inv evKeep
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
      obtain ⟨ext2, hr⟩ := eval_int_norm w (.inl rfl) hr0.toRepLimbs (evalFnN_to_evalFn calN)
      rw [intOfSignMag_emod_pos_other hsa hbnz hcond, ← intOfSignMag_zero (F := F)]
      exact ⟨ext1.trans ext2, hr⟩

theorem eval_int_emod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_emod" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.emod zb) r :=
  eval_int_emod_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_ediv_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_ediv" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.ediv zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vsb, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨_, vmb', _, _, evmb', calZb⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
  obtain ⟨hzb, rfl⟩ := eval_klimbs_is_zero w hmb (evalFnN_to_evalFn calZb)
  rcases hcase with ⟨hv1, evB0⟩ | ⟨hvne, evBNz⟩
  · have hb0 : nb = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzb; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzb))
    subst hb0
    obtain ⟨_, v0, vnil, _, _, _, ev0, evnil, calN⟩ := evalExprN_call2_inv evB0
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evnil
    obtain ⟨ext, hr⟩ := eval_int_norm w (.inl rfl) ⟨[], lrep_allocNil _, rfl⟩ (evalFnN_to_evalFn calN)
    have hdiv0 : (intOfSignMag sa na).ediv (intOfSignMag sb 0) = intOfSignMag (0 : F) (limbsVal []) := by
      rw [intOfSignMag_zero_mag, limbsVal_nil, intOfSignMag_zero_mag]; exact Int.ediv_zero _
    exact ⟨(Heap.Extends.snoc _ _).trans ext, hdiv0.symm ▸ hr⟩
  · have hbnz : nb ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzb; exact hvne hzb
    obtain ⟨vq0, _, evQ0, k3⟩ := evalExprN_let_bind_inv evBNz
    obtain ⟨_, vma1, vmb1, _, _, _, evma1, evmb1, calDiv⟩ := evalExprN_call2_inv evQ0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb1
    obtain ⟨ext1, hq0⟩ := eval_klimbs_div fc w hma hmb (evalFnN_to_evalFn calDiv)
    obtain ⟨vr0, _, evR0, k4⟩ := evalExprN_let_bind_inv k3
    obtain ⟨_, vma2, vmb2, _, _, _, evma2, evmb2, calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb2
    obtain ⟨ext2, hr0⟩ := eval_klimbs_mod fc w (repLimbs_mono ext1 hma)
      (repLimbs_mono ext1 hmb) (evalFnN_to_evalFn calMod)
    obtain ⟨vq, hmQ, evQ, k5⟩ := evalExprN_let_bind_inv k4
    obtain ⟨vscr2, hmS, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv evQ
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    rw [hzr] at opSub; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    set qNat : Nat := if sa = 1 ∧ na % nb ≠ 0 then na / nb + 1 else na / nb
    have ⟨ext3, hqRep⟩ : Heap.Extends hmS hmQ ∧ RepLimbs hmQ qNat vq := by
      rcases hcase2 with ⟨hnegNz, evSucc⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nb ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nb = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vq0', _, _, evq0', calS⟩ := evalExprN_call1_inv evSucc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq0'
        obtain ⟨extS, hqs⟩ := eval_klimbs_succ fc w (repLimbs_mono ext2 hq0.toRepLimbs)
          (evalFnN_to_evalFn calS)
        exact ⟨extS, by simpa [qNat, hcond] using hqs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nb ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [qNat, hnot] using repLimbs_mono ext2 hq0.toRepLimbs⟩
    obtain ⟨vsx, _, evSx, k6⟩ := evalExprN_let_bind_inv k5
    obtain ⟨vadd, v2ab, _, evAdd, ev2ab, opSubX⟩ := evalExprN_binary_inv evSx
    obtain ⟨vs1, vs2, _, evs1, evs2, opAddX⟩ := evalExprN_binary_inv evAdd
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2
    obtain rfl := binop_add opAddX
    obtain ⟨v2a, vs3, _, ev2a, evs3, opM2⟩ := evalExprN_binary_inv ev2ab
    obtain ⟨v2, vs4, _, ev2, evs4, opM1⟩ := evalExprN_binary_inv ev2a
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs4
    obtain rfl := binop_mul opM1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs3
    obtain rfl := binop_mul opM2
    obtain rfl := binop_sub opSubX
    obtain ⟨_, vqs, vq', _, _, _, evqs, evq', calN⟩ := evalExprN_call2_inv k6
    obtain ⟨vsx', v1zq, _, evsx', ev1zq, opMq⟩ := evalExprN_binary_inv evqs
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsx'
    obtain ⟨v1q, vzq, _, ev1q, evzq, opSubq⟩ := evalExprN_binary_inv ev1zq
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1q
    obtain ⟨_, vq'', _, _, evq'', calZq⟩ := evalExprN_call1_inv evzq
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq''
    obtain ⟨hzq, rfl⟩ := eval_klimbs_is_zero w hqRep (evalFnN_to_evalFn calZq)
    subst hzq; obtain rfl := binop_sub opSubq; obtain rfl := binop_mul opMq
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
    have hbit : ((sa + sb - (2 : F) * sa * sb) * (1 - if qNat = 0 then (1 : F) else 0) = 0) ∨
        ((sa + sb - (2 : F) * sa * sb) * (1 - if qNat = 0 then (1 : F) else 0) = 1) :=
      bit_mul_bit (bit_xor_bit hsa hsb) (by by_cases h : qNat = 0 <;> simp [h])
    obtain ⟨ext4, hr⟩ := eval_int_norm w (by simpa using hbit) hqRep (evalFnN_to_evalFn calN)
    have hed := intOfSignMag_ediv_pos (na := na) hsa hsb hbnz
    exact ⟨((ext1.trans ext2).trans ext3).trans ext4, by simpa [qNat, hed] using hr⟩

theorem eval_int_ediv (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_ediv" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.ediv zb) r :=
  eval_int_ediv_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_bmod_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bmod" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bmod nm) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨_, vm', _, _, evm', calZm⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨hzm, rfl⟩ := eval_klimbs_is_zero w hm (evalFnN_to_evalFn calZm)
  rcases hcase with ⟨hv1, evM0⟩ | ⟨hvne, evMNz⟩
  · have hm0 : nm = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzm; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzm))
    subst hm0
    obtain ⟨_, vsa', vma', _, _, _, evsa', evma', calN⟩ := evalExprN_call2_inv evM0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨ext, hr⟩ := eval_int_norm w hsa hma (evalFnN_to_evalFn calN)
    exact ⟨ext, by simpa [Int.bmod] using hr⟩
  · have hmnz : nm ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzm; exact hvne hzm
    obtain ⟨vr0, _, evR0, k2⟩ := evalExprN_let_bind_inv evMNz
    obtain ⟨_, vma1, vm1, _, _, _, evma1, evm1, calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm1
    obtain ⟨ext1, hr0⟩ := eval_klimbs_mod fc w hma hm (evalFnN_to_evalFn calMod)
    obtain ⟨vr, hmR, evR, k3⟩ := evalExprN_let_bind_inv k2
    obtain ⟨vscr2, hmS, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv evR
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    rw [hzr] at opSub; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    set rNat : Nat := if sa = 1 ∧ na % nm ≠ 0 then nm - na % nm else na % nm
    have ⟨ext2, hrRep⟩ : Heap.Extends hmS hmR ∧ RepLimbs hmR rNat vr := by
      rcases hcase2 with ⟨hnegNz, evSub⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nm ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nm = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vm2, vr0'', _, _, _, evm2, evr0'', calSub⟩ := evalExprN_call2_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
        obtain ⟨extS, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hm) hr0.toRepLimbs
          (evalFnN_to_evalFn calSub)
        exact ⟨extS, by simpa [rNat, hcond] using hsub.toRepLimbs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nm ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [rNat, hnot] using hr0.toRepLimbs⟩
    obtain ⟨vtwo, _, evTwo, k4⟩ := evalExprN_let_bind_inv k3
    obtain ⟨extTwo, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
    have htwo := htwoC.toRepLimbs
    obtain ⟨vhalf, hmH, evHalf, k5⟩ := evalExprN_let_bind_inv k4
    obtain ⟨_, vms, vt', _, _, _, evms, evt', calDiv⟩ := evalExprN_call2_inv evHalf
    obtain ⟨_, vm3, _, _, evm3, calSucc⟩ := evalExprN_call1_inv evms
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm3
    obtain ⟨ext3, hms⟩ := eval_klimbs_succ fc w (repLimbs_mono ((ext1.trans ext2).trans extTwo) hm)
      (evalFnN_to_evalFn calSucc)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
    obtain ⟨ext4, hhalf⟩ := eval_klimbs_div fc w hms (repLimbs_mono ext3 htwo) (evalFnN_to_evalFn calDiv)
    obtain ⟨vscr3, _, evScr3, hcase3⟩ := evalExprN_match_lit_wild_inv k5
    obtain ⟨_, vh', vr', _, _, _, evh', evr', calLe⟩ := evalExprN_call2_inv evScr3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    have extH : Heap.Extends hmR hmH := (extTwo.trans ext3).trans ext4
    obtain ⟨ext5, hle⟩ := eval_klimbs_le fc w hhalf.toRepLimbs (repLimbs_mono extH hrRep)
      (evalFnN_to_evalFn calLe)
    have hbm := intOfSignMag_bmod_pos (na := na) hsa hmnz
    rcases hcase3 with ⟨hv1', evHigh⟩ | ⟨hvne', evLow⟩
    · have hge : (nm + 1) / 2 ≤ rNat := by
        by_contra hlt; rw [ite_eq_right hlt] at hle; exact one_ne_zero (Value.field.inj (hv1'.symm.trans hle))
      obtain ⟨_, v1', vsub, _, _, _, ev1', evsub, calN⟩ := evalExprN_call2_inv evHigh
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
      obtain ⟨_, vm4, vr'', _, _, _, evm4, evr'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm4
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
      obtain ⟨ext6, hsub⟩ := eval_klimbs_sub fc w
        (repLimbs_mono (((ext1.trans ext2).trans extH).trans ext5) hm)
        (repLimbs_mono (extH.trans ext5) hrRep) (evalFnN_to_evalFn calSub)
      obtain ⟨ext7, hr⟩ := eval_int_norm w (.inr rfl) hsub.toRepLimbs (evalFnN_to_evalFn calN)
      exact ⟨((((ext1.trans ext2).trans extH).trans ext5).trans ext6).trans ext7,
        by simpa [rNat, hbm, hge] using hr⟩
    · have hlt : ¬ (nm + 1) / 2 ≤ rNat := by
        intro hge; rw [ite_eq_left hge] at hle; exact hvne' hle
      obtain ⟨_, v0', vr'', _, _, _, ev0', evr'', calN⟩ := evalExprN_call2_inv evLow
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
      obtain ⟨ext6, hr⟩ := eval_int_norm w (.inl rfl) (repLimbs_mono (extH.trans ext5) hrRep)
        (evalFnN_to_evalFn calN)
      exact ⟨(((ext1.trans ext2).trans extH).trans ext5).trans ext6,
        by simpa [rNat, hbm, hlt] using hr⟩

theorem eval_int_bmod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bmod" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bmod nm) r :=
  eval_int_bmod_raw fc w ha.toRaw hm ev

theorem eval_int_bdiv_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bdiv nm) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨_, vm', _, _, evm', calZm⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨hzm, rfl⟩ := eval_klimbs_is_zero w hm (evalFnN_to_evalFn calZm)
  rcases hcase with ⟨hv1, evM0⟩ | ⟨hvne, evMNz⟩
  · have hm0 : nm = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzm; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzm))
    subst hm0
    obtain ⟨_, v0, vnil, _, _, _, ev0, evnil, calN⟩ := evalExprN_call2_inv evM0
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evnil
    obtain ⟨ext, hr⟩ := eval_int_norm w (.inl rfl) ⟨[], lrep_allocNil _, rfl⟩ (evalFnN_to_evalFn calN)
    exact ⟨(Heap.Extends.snoc _ _).trans ext,
      by simpa [limbsVal_nil, intOfSignMag_zero_mag, Int.bdiv] using hr⟩
  · have hmnz : nm ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzm; exact hvne hzm
    obtain ⟨vr0, _, evR0, k2⟩ := evalExprN_let_bind_inv evMNz
    obtain ⟨_, vma1, vm1, _, _, _, evma1, evm1, calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm1
    obtain ⟨ext1, hr0⟩ := eval_klimbs_mod fc w hma hm (evalFnN_to_evalFn calMod)
    obtain ⟨vr, hmR, evR, k3⟩ := evalExprN_let_bind_inv k2
    obtain ⟨vscr2, hmS, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv evR
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    rw [hzr] at opSub; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    set rNat : Nat := if sa = 1 ∧ na % nm ≠ 0 then nm - na % nm else na % nm
    have ⟨ext2, hrRep⟩ : Heap.Extends hmS hmR ∧ RepLimbs hmR rNat vr := by
      rcases hcase2 with ⟨hnegNz, evSub⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nm ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nm = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vm2, vr0'', _, _, _, evm2, evr0'', calSub⟩ := evalExprN_call2_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
        obtain ⟨extS, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hm) hr0.toRepLimbs
          (evalFnN_to_evalFn calSub)
        exact ⟨extS, by simpa [rNat, hcond] using hsub.toRepLimbs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nm ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [rNat, hnot] using hr0.toRepLimbs⟩
    obtain ⟨vq0, _, evQ0, k4⟩ := evalExprN_let_bind_inv k3
    obtain ⟨_, vma2, vm2, _, _, _, evma2, evm2, calDiv0⟩ := evalExprN_call2_inv evQ0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
    obtain ⟨ext3, hq0⟩ := eval_klimbs_div fc w (repLimbs_mono (ext1.trans ext2) hma)
      (repLimbs_mono (ext1.trans ext2) hm) (evalFnN_to_evalFn calDiv0)
    obtain ⟨vqmag, hmQ, evQm, k5⟩ := evalExprN_let_bind_inv k4
    obtain ⟨vscr3, hmS2, evScr3, hcase3⟩ := evalExprN_match_lit_wild_inv evQm
    obtain ⟨vsa2, v1zr2, _, evsa2, ev1zr2, opMul2⟩ := evalExprN_binary_inv evScr3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa2
    obtain ⟨v1_2, vzr2, _, ev1_2, evzr2, opSub2⟩ := evalExprN_binary_inv ev1zr2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1_2
    obtain ⟨_, vr0_2, _, _, evr0_2, calZr2⟩ := evalExprN_call1_inv evzr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0_2
    obtain ⟨hzr2, rfl⟩ := eval_klimbs_is_zero w (repLimbs_mono (ext2.trans ext3) hr0.toRepLimbs)
      (evalFnN_to_evalFn calZr2)
    rw [hzr2] at opSub2; obtain rfl := binop_sub opSub2; obtain rfl := binop_mul opMul2
    set qNat : Nat := if sa = 1 ∧ na % nm ≠ 0 then na / nm + 1 else na / nm
    have ⟨ext4, hqmagC⟩ : Heap.Extends hmS2 hmQ ∧ RepLimbsC hmQ qNat vqmag := by
      rcases hcase3 with ⟨hnegNz, evSucc⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nm ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nm = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vq0', _, _, evq0', calS⟩ := evalExprN_call1_inv evSucc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq0'
        obtain ⟨extS, hqs⟩ := eval_klimbs_succ_canon fc w hq0 (evalFnN_to_evalFn calS)
        exact ⟨extS, by simpa [qNat, hcond] using hqs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nm ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [qNat, hnot] using hq0⟩
    obtain ⟨vqsign, _, evQs, k6⟩ := evalExprN_let_bind_inv k5
    obtain ⟨vsa3, v1zq, _, evsa3, ev1zq, opMul3⟩ := evalExprN_binary_inv evQs
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa3
    obtain ⟨v1_3, vzq, _, ev1_3, evzq, opSub3⟩ := evalExprN_binary_inv ev1zq
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1_3
    obtain ⟨_, vqm', _, _, evqm', calZq⟩ := evalExprN_call1_inv evzq
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqm'
    obtain ⟨hzq, rfl⟩ := eval_klimbs_is_zero w hqmagC.toRepLimbs (evalFnN_to_evalFn calZq)
    subst hzq; obtain rfl := binop_sub opSub3; obtain rfl := binop_mul opMul3
    set qsign : F := sa * (1 - if qNat = 0 then (1 : F) else 0)
    have hqsignBit : qsign = 0 ∨ qsign = 1 :=
      bit_mul_bit hsa (by by_cases h : qNat = 0 <;> simp [h])
    obtain ⟨vtwo, _, evTwo, k7⟩ := evalExprN_let_bind_inv k6
    obtain ⟨extTwo, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
    have htwo := htwoC.toRepLimbs
    obtain ⟨vhalf, hmH, evHalf, k8⟩ := evalExprN_let_bind_inv k7
    obtain ⟨_, vms, vt', _, _, _, evms, evt', calDivH⟩ := evalExprN_call2_inv evHalf
    obtain ⟨_, vm3, _, _, evm3, calSucc⟩ := evalExprN_call1_inv evms
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm3
    have extToQ := ((ext1.trans ext2).trans ext3).trans ext4
    obtain ⟨ext5, hms⟩ := eval_klimbs_succ fc w (repLimbs_mono (extToQ.trans extTwo) hm)
      (evalFnN_to_evalFn calSucc)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
    obtain ⟨ext6, hhalf⟩ := eval_klimbs_div fc w hms (repLimbs_mono ext5 htwo)
      (evalFnN_to_evalFn calDivH)
    have extQToH := (extTwo.trans ext5).trans ext6
    obtain ⟨vscr4, _, evScr4, hcase4⟩ := evalExprN_match_lit_wild_inv k8
    obtain ⟨_, vh', vr', _, _, _, evh', evr', calLe⟩ := evalExprN_call2_inv evScr4
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    obtain ⟨ext7, hle⟩ := eval_klimbs_le fc w hhalf.toRepLimbs
      (repLimbs_mono ((ext3.trans ext4).trans extQToH) hrRep) (evalFnN_to_evalFn calLe)
    have hbd := intOfSignMag_bdiv_pos (na := na) hsa hmnz
    rcases hcase4 with ⟨hv0', evLow⟩ | ⟨hvne', evHigh⟩
    · have hlt : ¬ (nm + 1) / 2 ≤ rNat := by
        intro hge; rw [ite_eq_left hge] at hle; exact zero_ne_one (Value.field.inj (hv0'.symm.trans hle))
      obtain ⟨_, vqs', vqm'', _, _, _, evqs', evqm'', calN⟩ := evalExprN_call2_inv evLow
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqm''
      obtain ⟨ext8, hr⟩ := eval_int_norm w hqsignBit
        (repLimbs_mono (extQToH.trans ext7) hqmagC.toRepLimbs) (evalFnN_to_evalFn calN)
      exact ⟨((extToQ.trans extQToH).trans ext7).trans ext8, by simpa [rNat, qNat, qsign, hbd, hlt] using hr⟩
    · have hge : (nm + 1) / 2 ≤ rNat := by
        by_contra hlt; rw [ite_eq_right hlt] at hle; exact hvne' hle
      obtain ⟨vone, _, evOne, k9⟩ := evalExprN_let_bind_inv evHigh
      obtain ⟨extOne, honeC⟩ := eval_const_single_limb fc w (b := 1) (by omega) (by omega) evOne
      obtain ⟨_, vqpair, v1pair, _, _, _, evqp, ev1p, calAdd⟩ := evalExprN_call2_inv k9
      obtain ⟨vqs', vqm'', _, evqs', evqm'', rfl⟩ := evalExprN_tuple2_inv evqp
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqm''
      obtain ⟨v0', vo', _, ev0', evo', rfl⟩ := evalExprN_tuple2_inv ev1p
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo'
      have hqInt : RepInt _ (intOfSignMag qsign qNat) (.tuple [.field qsign, vqmag]) :=
        ⟨qsign, vqmag, qNat, hqsignBit, rfl, repLimbsC_mono ((extQToH.trans ext7).trans extOne) hqmagC,
          fun h0 => by simp [qsign, h0], rfl⟩
      have h1Int : RepInt _ (1 : Int) (.tuple [.field 0, vone]) :=
        ⟨0, vone, 1, .inl rfl, rfl, honeC, fun h => by omega, intOfSignMag_zero 1⟩
      obtain ⟨ext8, hr⟩ := eval_int_add fc w hqInt h1Int (evalFnN_to_evalFn calAdd)
      exact ⟨(((extToQ.trans extQToH).trans ext7).trans extOne).trans ext8,
        by simpa [rNat, qNat, qsign, hbd, hge] using hr⟩

theorem eval_int_bdiv (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bdiv nm) r :=
  eval_int_bdiv_raw fc w ha.toRaw hm ev

theorem eval_int_pow_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {ne : Nat} {va pe r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (he : RepLimbs h ne pe)
    (ev : EvalFn world "KernelPrim::int_pow" [va, pe] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za ^ ne) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vtwo, _, evTwo, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨vodd, _, evOdd, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨v1, vz, _, ev1, evz, opSub⟩ := evalExprN_binary_inv evOdd
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vmod, _, _, evmod, calZ⟩ := evalExprN_call1_inv evz
  obtain ⟨_, ve', vt', _, _, _, eve', evt', calMod⟩ := evalExprN_call2_inv evmod
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨ext1, hmod⟩ := eval_klimbs_mod fc w (repLimbs_mono ext0 he) htwo (evalFnN_to_evalFn calMod)
  obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hmod.toRepLimbs (evalFnN_to_evalFn calZ)
  subst hz; obtain rfl := binop_sub opSub
  obtain ⟨_, vsign, vpow, _, _, _, evsign, evpow, calN⟩ := evalExprN_call2_inv k3
  obtain ⟨vsa', vodd', _, evsa', evodd', opMul⟩ := evalExprN_binary_inv evsign
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evodd'
  obtain rfl := binop_mul opMul
  obtain ⟨_, vma', ve'', _, _, _, evma', eve'', calPow⟩ := evalExprN_call2_inv evpow
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve''
  obtain ⟨ext2, hpow⟩ := eval_klimbs_pow fc w (repLimbs_mono (ext0.trans ext1) hma)
    (repLimbs_mono (ext0.trans ext1) he) (evalFnN_to_evalFn calPow)
  have hbit : sa * (1 - if ne % 2 = 0 then (1 : F) else 0) = 0 ∨
      sa * (1 - if ne % 2 = 0 then (1 : F) else 0) = 1 :=
    bit_mul_bit hsa (by by_cases h : ne % 2 = 0 <;> simp [h])
  obtain ⟨ext3, hr⟩ := eval_int_norm w hbit hpow (evalFnN_to_evalFn calN)
  exact ⟨((ext0.trans ext1).trans ext2).trans ext3,
    by simpa [intOfSignMag_pow sa na ne hsa] using hr⟩

theorem eval_int_pow (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {ne : Nat} {va pe r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (he : RepLimbs h ne pe)
    (ev : EvalFn world "KernelPrim::int_pow" [va, pe] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za ^ ne) r :=
  eval_int_pow_raw fc w ha.toRaw he ev

/-! ### 4.6 Arbitrary-Width `BitVec` Chip Contracts -/

theorem eval_bitvec_to_nat (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {nw nn : Nat} {pw pn r : SourceValue F} {h h' : Heap F}
    (hw : RepLimbs h nw pw) (hn : RepLimbs h nn pn)
    (ev : EvalFn world "KernelPrim::bitvec_to_nat" [pw, pn] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (nn % 2 ^ nw) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨vmod, _, evMod, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vt', vw', _, _, _, evt', evw', calPow⟩ := evalExprN_call2_inv evMod
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hw) (evalFnN_to_evalFn calPow)
  obtain ⟨_, vn', vm', _, _, _, evn', evm', calMod⟩ := evalExprN_call2_inv k2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext2, hr⟩ := eval_klimbs_mod fc w (repLimbs_mono (ext0.trans ext1) hn) hpow
    (evalFnN_to_evalFn calMod)
  exact ⟨(ext0.trans ext1).trans ext2, hr⟩

theorem eval_bitvec_ult (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {nw nl nr : Nat} {pw pl pr r : SourceValue F} {h h' : Heap F}
    (hw : RepLimbs h nw pw) (hl : RepLimbs h nl pl) (hr_in : RepLimbs h nr pr)
    (ev : EvalFn world "KernelPrim::bitvec_ult" [pw, pl, pr] h r h') :
    Heap.Extends h h' ∧ r = .field (if nl % 2 ^ nw < nr % 2 ^ nw then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨vmod, _, evMod, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vt', vw', _, _, _, evt', evw', calPow⟩ := evalExprN_call2_inv evMod
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hw) (evalFnN_to_evalFn calPow)
  obtain ⟨vln, _, evLn, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, vl', vm1, _, _, _, evl', evm1, calModL⟩ := evalExprN_call2_inv evLn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evl'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm1
  obtain ⟨ext2, hln⟩ := eval_klimbs_mod fc w (repLimbs_mono (ext0.trans ext1) hl) hpow
    (evalFnN_to_evalFn calModL)
  obtain ⟨vrn, _, evRn, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨_, vr', vm2, _, _, _, evr', evm2, calModR⟩ := evalExprN_call2_inv evRn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
  obtain ⟨ext3, hrn⟩ := eval_klimbs_mod fc w
    (repLimbs_mono ((ext0.trans ext1).trans ext2) hr_in) (repLimbs_mono ext2 hpow)
    (evalFnN_to_evalFn calModR)
  obtain ⟨v1, vle, _, ev1, evle, opSub⟩ := evalExprN_binary_inv k4
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vrn', vln', _, _, _, evrn', evln', calLe⟩ := evalExprN_call2_inv evle
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrn'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evln'
  obtain ⟨ext4, hle⟩ := eval_klimbs_le fc w hrn.toRepLimbs (repLimbs_mono ext3 hln.toRepLimbs)
    (evalFnN_to_evalFn calLe)
  subst hle; obtain rfl := binop_sub opSub
  refine ⟨(((ext0.trans ext1).trans ext2).trans ext3).trans ext4, ?_⟩
  by_cases hlt : nl % 2 ^ nw < nr % 2 ^ nw
  · have : ¬ (nr % 2 ^ nw ≤ nl % 2 ^ nw) := by omega
    simp [hlt, this]
  · have : nr % 2 ^ nw ≤ nl % 2 ^ nw := by omega
    simp [hlt, this]

/-! ### 4.7 `String` / `Bytes::Stream` & UTF-8 Chip Contracts -/

/-- Depth-indexed soundness of `KernelPrim::bytestream_eq`, additionally certifying that the
matching prefix length `bytesCommonPrefixLen sa sb` is bounded by the `EvalFnN` depth `d`. -/
theorem eval_bytestream_eq_N_bound (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h sa pa → ByteStreamRel h sb pb →
      EvalFnN world d "KernelPrim::bytestream_eq" [pa, pb] h r h' →
      r = .field (if sa = sb then 1 else 0) ∧ h' = h ∧ bytesCommonPrefixLen sa sb ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro sa sb pa pb r h h' hsa hsb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hsa body with
      ⟨rfl, evANil⟩ | ⟨ba, ra, vba, vra, rfl, hvba, hvra, evACons⟩
    · rcases evalExprN_match_list_nil_wild_var_inv (by simp) hsb evANil with
        ⟨rfl, ev1⟩ | ⟨hne, ev0⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
        exact ⟨by simp, rfl, Nat.zero_le _⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp [hne.symm], rfl, Nat.zero_le _⟩
    · rcases evalExprN_match_list_var_inv (by simp) hsb evACons with
        ⟨rfl, ev0⟩ | ⟨bb, rb, vbb, vrb, rfl, hvbb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp, rfl, Nat.zero_le _⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBCons
        obtain ⟨vl, vr, _, evl, evr, opSub⟩ := evalExprN_binary_inv evScr
        obtain ⟨_, vba', _, _, evba', calA⟩ := evalExprN_call1_inv evl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evba'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calA)
        obtain ⟨_, vbb', _, _, evbb', calB⟩ := evalExprN_call1_inv evr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbb'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calB)
        have hvba' : vl = .field (ba.toNat : F) := hvba
        have hvbb' : vr = .field (bb.toNat : F) := hvbb
        subst hvba' hvbb'
        obtain rfl := binop_sub opSub
        rcases hcase with ⟨h0, evRec⟩ | ⟨hne, evZero⟩
        · have heqB : ba = bb := UInt8.toNat_inj.mp <| fc.natCast_inj
            (by have := ba.toNat_lt; omega) (by have := bb.toNat_lt; omega)
            (sub_eq_zero.mp (Value.field.inj h0))
          subst heqB
          obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨hr, rfl, hpref⟩ := ih d' hlt hvra hvrb calRec
          exact ⟨by simp [hr], rfl, by simp [bytesCommonPrefixLen]; omega⟩
        · have hneB : ba ≠ bb := fun h => hne (by subst h; simp)
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
          exact ⟨by simp [hneB], rfl, by simp [bytesCommonPrefixLen, hneB]⟩

theorem eval_bytestream_eq (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h sa pa) (hb : ByteStreamRel h sb pb)
    (ev : EvalFn world "KernelPrim::bytestream_eq" [pa, pb] h r h') :
    r = .field (if sa = sb then 1 else 0) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  have ⟨hr, hh, _⟩ := eval_bytestream_eq_N_bound fc w d ha hb evN
  exact ⟨hr, hh⟩

/-- Depth-indexed soundness of `KernelPrim::bytestream_concat`, additionally certifying
`sa.length ≤ d`. -/
theorem eval_bytestream_concat_N_bound (w : KernelPrimWorld world) :
    ∀ (d : Nat) {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h sa pa → ByteStreamRel h sb pb →
      EvalFnN world d "KernelPrim::bytestream_concat" [pa, pb] h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' (sa ++ sb) r ∧ sa.length ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro sa sb pa pb r h h' hsa hsb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hsa body with
      ⟨rfl, evNil⟩ | ⟨hd, tl, vhd, vtl, rfl, hvhd, hvtl, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evNil
      exact ⟨Heap.Extends.refl _, hsb, Nat.zero_le _⟩
    · obtain ⟨v1, v2, _, _, ev1, ev2, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field evCons
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
      obtain ⟨d', vtl', vb', _, _, hlt, evtl', evb', calRec⟩ := evalExprN_call2_inv ev2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
      obtain ⟨ext1, hrec, hlen⟩ := ih d' hlt hvtl hsb calRec
      have hvhd' : vhd = bv hd := hvhd
      subst hvhd'
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), WitnessIO.ByteStreamRel.allocCons hrec,
        by simp only [List.length_cons]; omega⟩

theorem eval_bytestream_concat (w : KernelPrimWorld world)
    {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h sa pa) (hb : ByteStreamRel h sb pb)
    (ev : EvalFn world "KernelPrim::bytestream_concat" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (sa ++ sb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  have ⟨hext, hrel, _⟩ := eval_bytestream_concat_N_bound w d ha hb evN
  exact ⟨hext, hrel⟩

/-- Depth-indexed soundness of `KernelPrim::bytestream_len`, additionally certifying
`sa.length ≤ d`. -/
theorem eval_bytestream_len_N_bound (w : KernelPrimWorld world) :
    ∀ (d : Nat) {sa : List UInt8} {pa r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h sa pa →
      EvalFnN world d "KernelPrim::bytestream_len" [pa] h r h' →
      r = .field (sa.length : F) ∧ h' = h ∧ sa.length ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro sa pa r h h' hsa evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hsa body with
      ⟨rfl, evNil⟩ | ⟨_, tl, _, vtl, rfl, _, hvtl, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
      exact ⟨by simp, rfl, Nat.zero_le _⟩
    · obtain ⟨vl, v1, _, evl, ev1, opAdd⟩ := evalExprN_binary_inv evCons
      obtain ⟨d', vtl', _, hlt, evtl', calRec⟩ := evalExprN_call1_inv evl
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
      obtain ⟨rfl, rfl, hlen⟩ := ih d' hlt hvtl calRec
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
      obtain rfl := binop_add opAdd
      exact ⟨by simp [Nat.cast_add], rfl, by simp only [List.length_cons]; omega⟩

theorem eval_bytestream_len (w : KernelPrimWorld world)
    {sa : List UInt8} {pa r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h sa pa)
    (ev : EvalFn world "KernelPrim::bytestream_len" [pa] h r h') :
    r = .field (sa.length : F) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  have ⟨hr, hh, _⟩ := eval_bytestream_len_N_bound w d ha evN
  exact ⟨hr, hh⟩

private theorem u32_ltf_nat (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {a b : Nat} (ha : a < U32.base) (hb : b < U32.base) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::less_than_fields" [.field (a : F), .field (b : F)] h r h') :
    r = .field (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨a', b', ha', hb', heqa, heqb, hr, rfl⟩ := w.base.u32_less_than_fields _ _ _ _ _ ev
  have ha_eq : a = a' := fc.natCast_inj (lt_trans ha (by unfold U32.base; omega))
    (lt_trans ha' (by unfold U32.base; omega)) (Value.field.inj heqa)
  have hb_eq : b = b' := fc.natCast_inj (lt_trans hb (by unfold U32.base; omega))
    (lt_trans hb' (by unfold U32.base; omega)) (Value.field.inj heqb)
  subst ha_eq hb_eq
  exact ⟨hr, rfl⟩

theorem eval_utf8_cont (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KernelPrim::utf8_cont" [bv b] h r h') :
    128 ≤ b.toNat ∧ b.toNat < 192 ∧ r = .field ((b.toNat - 128 : Nat) : F) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vbf, _, evBf, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vb', _, _, evb', calTF⟩ := evalExprN_call1_inv evBf
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
  obtain ⟨_, evLt1, k2⟩ := evalExprN_match_lit_only_inv k1
  obtain ⟨_, vbf1, v128, _, _, _, evbf1, ev128, calLt1⟩ := evalExprN_call2_inv evLt1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128
  obtain ⟨h1, rfl⟩ := u32_ltf_nat fc w (lt_trans b.toNat_lt (by unfold U32.base; omega))
    (by unfold U32.base; omega) (evalFnN_to_evalFn calLt1)
  have hge128 : 128 ≤ b.toNat := by
    by_contra hlt; rw [ite_eq_left (by omega)] at h1; exact zero_ne_one (Value.field.inj h1)
  obtain ⟨_, evLt2, k3⟩ := evalExprN_match_lit_only_inv k2
  obtain ⟨_, vbf2, v192, _, _, _, evbf2, ev192, calLt2⟩ := evalExprN_call2_inv evLt2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev192
  obtain ⟨h2, rfl⟩ := u32_ltf_nat fc w (lt_trans b.toNat_lt (by unfold U32.base; omega))
    (by unfold U32.base; omega) (evalFnN_to_evalFn calLt2)
  have hlt192 : b.toNat < 192 := by
    by_contra hge; rw [ite_eq_right (by omega)] at h2; exact one_ne_zero (Value.field.inj h2)
  obtain ⟨vl, vr, _, evl, evr, opSub⟩ := evalExprN_binary_inv k3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evl
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr
  obtain rfl := binop_sub opSub
  exact ⟨hge128, hlt192, by rw [Nat.cast_sub hge128], rfl⟩

theorem eval_utf8_decode_one (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b0 : UInt8} {bs : List UInt8} {prest r : SourceValue F} {h h' : Heap F}
    (hrest : ByteStreamRel h bs prest)
    (ev : EvalFn world "KernelPrim::utf8_decode_one" [bv b0, prest] h r h') :
    h' = h ∧ ∃ (ch : Char) (rem : List UInt8) (prem : SourceValue F),
      r = .tuple [.field (ch.toNat : F), prem] ∧
      ByteStreamRel h rem prem ∧
      b0 :: bs = String.utf8EncodeChar ch ++ rem := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vbf0, _, evBf0, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vb0', _, _, evb0', calTF⟩ := evalExprN_call1_inv evBf0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
  have hb0_u32 : b0.toNat < U32.base := lt_trans b0.toNat_lt (by unfold U32.base; omega)
  obtain ⟨vscr1, _, evLt128, hcase1⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨_, v1, v128, _, _, _, ev1, ev128, cal128⟩ := evalExprN_call2_inv evLt128
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128
  obtain ⟨h128, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal128)
  rcases hcase1 with ⟨hv1, evAsc⟩ | ⟨hvne1, k2⟩
  · have hlt128 : b0.toNat < 128 := by
      by_contra hge; rw [ite_eq_right (by omega)] at h128; exact one_ne_zero (Value.field.inj (hv1.symm.trans h128))
    obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evAsc
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr
    obtain ⟨ch, hch, henc⟩ := encode_one hlt128
    exact ⟨rfl, ch, bs, prest, by rw [hch], hrest, by simp [henc]⟩
  · obtain ⟨_, evLt194, k3⟩ := evalExprN_match_lit_only_inv k2
    obtain ⟨_, v2, v194, _, _, _, ev2, ev194, cal194⟩ := evalExprN_call2_inv evLt194
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev194
    obtain ⟨h194, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal194)
    have hge194 : 194 ≤ b0.toNat := by
      by_contra hlt; rw [ite_eq_left (by omega)] at h194; exact zero_ne_one (Value.field.inj h194)
    obtain ⟨vscr2, _, evLt224, hcase2⟩ := evalExprN_match_lit_wild_inv k3
    obtain ⟨_, v3, v224, _, _, _, ev3, ev224, cal224⟩ := evalExprN_call2_inv evLt224
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev3
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev224
    obtain ⟨h224, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal224)
    rcases hcase2 with ⟨hv2, evTwo⟩ | ⟨hvne2, k4⟩
    · have hlt224 : b0.toNat < 224 := by
        by_contra hge; rw [ite_eq_right (by omega)] at h224; exact one_ne_zero (Value.field.inj (hv2.symm.trans h224))
      obtain ⟨b1, r1, vb1, vr1, rfl, hvb1, hvr1, ev2b⟩ :=
        evalExprN_match_list_cons_only_var_inv (by simp) hrest evTwo
      have hvb1' : vb1 = bv b1 := hvb1; subst hvb1'
      obtain ⟨vcp, _, evCp, evOut⟩ := evalExprN_let_bind_inv ev2b
      obtain ⟨vhi, vlo, _, evHi, evLo, opAdd⟩ := evalExprN_binary_inv evCp
      obtain ⟨vsub, v64, _, evSub, ev64, opMul⟩ := evalExprN_binary_inv evHi
      obtain ⟨vbf', v192, _, evbf', ev192, opSub⟩ := evalExprN_binary_inv evSub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf'
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev192
      obtain rfl := binop_sub opSub
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
      obtain rfl := binop_mul opMul
      obtain ⟨_, vb1', _, _, evb1', calC1⟩ := evalExprN_call1_inv evLo
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
      obtain ⟨hb1lo, hb1hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC1)
      obtain rfl := binop_add opAdd
      obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
      obtain ⟨ch, hch, henc⟩ := encode_two hge194 hlt224 hb1lo hb1hi
      refine ⟨rfl, ch, r1, vr1, ?_, hvr1, by simp [henc]⟩
      rw [hch]; congr 2
      rw [← Nat.cast_sub (show 192 ≤ b0.toNat by omega), ← Nat.cast_mul, ← Nat.cast_add]
    · have hge224 : 224 ≤ b0.toNat := by
        by_contra hlt; rw [ite_eq_left (by omega)] at h224; exact hvne2 h224
      obtain ⟨vscr3, _, evLt240, hcase3⟩ := evalExprN_match_lit_wild_inv k4
      obtain ⟨_, v4, v240, _, _, _, ev4, ev240, cal240⟩ := evalExprN_call2_inv evLt240
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev4
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev240
      obtain ⟨h240, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal240)
      rcases hcase3 with ⟨hv3, evThree⟩ | ⟨hvne3, evFour⟩
      · have hlt240 : b0.toNat < 240 := by
          by_contra hge; rw [ite_eq_right (by omega)] at h240; exact one_ne_zero (Value.field.inj (hv3.symm.trans h240))
        obtain ⟨b1, r1, vb1, vr1, rfl, hvb1, hvr1, ev3a⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hrest evThree
        obtain ⟨b2, r2, vb2, vr2, rfl, hvb2, hvr2, ev3b⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hvr1 ev3a
        have hvb1' : vb1 = bv b1 := hvb1; have hvb2' : vb2 = bv b2 := hvb2; subst hvb1' hvb2'
        obtain ⟨vcp, _, evCp, k3c⟩ := evalExprN_let_bind_inv ev3b
        obtain ⟨v12, vc2, _, ev12, evc2, opA2⟩ := evalExprN_binary_inv evCp
        obtain ⟨vt0, vt1, _, evt0, evt1, opA1⟩ := evalExprN_binary_inv ev12
        obtain ⟨vs0, v4096, _, evs0, ev4096, opM0⟩ := evalExprN_binary_inv evt0
        obtain ⟨vbf', v224', _, evbf', ev224', opS0⟩ := evalExprN_binary_inv evs0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev224'
        obtain rfl := binop_sub opS0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev4096
        obtain rfl := binop_mul opM0
        obtain ⟨vc1, v64, _, evc1, ev64, opM1⟩ := evalExprN_binary_inv evt1
        obtain ⟨_, vb1', _, _, evb1', calC1⟩ := evalExprN_call1_inv evc1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
        obtain ⟨hb1lo, hb1hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC1)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain rfl := binop_mul opM1
        obtain rfl := binop_add opA1
        obtain ⟨_, vb2', _, _, evb2', calC2⟩ := evalExprN_call1_inv evc2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2'
        obtain ⟨hb2lo, hb2hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC2)
        obtain rfl := binop_add opA2
        set cp3 : Nat := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)
        have hcp3_cast : (((b0.toNat : F) - ((224 : Nat) : F)) * ((4096 : Nat) : F) +
            ((b1.toNat - 128 : Nat) : F) * ((64 : Nat) : F)) +
            ((b2.toNat - 128 : Nat) : F) = (cp3 : F) := by
          rw [← Nat.cast_sub hge224, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
        have hcp3_u32 : cp3 < U32.base := by unfold U32.base; omega
        rw [hcp3_cast] at k3c
        obtain ⟨_, evLt2048, k3d⟩ := evalExprN_match_lit_only_inv k3c
        obtain ⟨_, vcp1, v2048, _, _, _, evcp1, ev2048, cal2048⟩ := evalExprN_call2_inv evLt2048
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2048
        obtain ⟨h2048, rfl⟩ := u32_ltf_nat fc w hcp3_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal2048)
        have hge2048 : 2048 ≤ cp3 := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h2048; exact zero_ne_one (Value.field.inj h2048)
        obtain ⟨vscrS, hmS, evLt55, hcaseS⟩ := evalExprN_match_lit_lit_inv k3d
        obtain ⟨_, vcp2, v55, _, _, _, evcp2, ev55, cal55⟩ := evalExprN_call2_inv evLt55
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev55
        obtain ⟨h55, rfl⟩ := u32_ltf_nat fc w hcp3_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal55)
        have hsur : (cp3 < 55296 ∨ 57344 ≤ cp3) ∧ r = .tuple [.field (cp3 : F), vr2] ∧ h' = hmS := by
          rcases hcaseS with ⟨hvS1, evOut1⟩ | ⟨hvS0, _, evS2⟩
          · have hlt55 : cp3 < 55296 := by
              by_contra hge; rw [ite_eq_right (by omega)] at h55; exact one_ne_zero (Value.field.inj (hvS1.symm.trans h55))
            obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
            exact ⟨.inl hlt55, rfl, rfl⟩
          · obtain ⟨_, evLt57, evOut2⟩ := evalExprN_match_lit_only_inv evS2
            obtain ⟨_, vcp3, v57, _, _, _, evcp3, ev57, cal57⟩ := evalExprN_call2_inv evLt57
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp3
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev57
            obtain ⟨h57, rfl⟩ := u32_ltf_nat fc w hcp3_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal57)
            have hge57 : 57344 ≤ cp3 := by
              by_contra hlt; rw [ite_eq_left (by omega)] at h57; exact zero_ne_one (Value.field.inj h57)
            obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut2
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
            exact ⟨.inr hge57, rfl, rfl⟩
        obtain ⟨hsurC, rfl, rfl⟩ := hsur
        obtain ⟨ch, hch, henc⟩ := encode_three hge224 hlt240 hb1lo hb1hi hb2lo hb2hi hge2048 hsurC
        exact ⟨rfl, ch, r2, vr2, by rw [hch], hvr2, by simp [henc]⟩
      · have hge240 : 240 ≤ b0.toNat := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h240; exact hvne3 h240
        obtain ⟨b1, r1, vb1, vr1, rfl, hvb1, hvr1, ev4a⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hrest evFour
        obtain ⟨b2, r2, vb2, vr2, rfl, hvb2, hvr2, ev4b⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hvr1 ev4a
        obtain ⟨b3, r3, vb3, vr3, rfl, hvb3, hvr3, ev4c⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hvr2 ev4b
        have hvb1' : vb1 = bv b1 := hvb1; have hvb2' : vb2 = bv b2 := hvb2; have hvb3' : vb3 = bv b3 := hvb3
        subst hvb1' hvb2' hvb3'
        obtain ⟨vcp, _, evCp, k4d⟩ := evalExprN_let_bind_inv ev4c
        obtain ⟨v012, vc3, _, ev012, evc3, opA3⟩ := evalExprN_binary_inv evCp
        obtain ⟨v01, vt2, _, ev01, evt2, opA2⟩ := evalExprN_binary_inv ev012
        obtain ⟨vt0, vt1, _, evt0, evt1, opA1⟩ := evalExprN_binary_inv ev01
        obtain ⟨vs0, v262, _, evs0, ev262, opM0⟩ := evalExprN_binary_inv evt0
        obtain ⟨vbf', v240', _, evbf', ev240', opS0⟩ := evalExprN_binary_inv evs0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev240'
        obtain rfl := binop_sub opS0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev262
        obtain rfl := binop_mul opM0
        obtain ⟨vc1, v4096, _, evc1, ev4096, opM1⟩ := evalExprN_binary_inv evt1
        obtain ⟨_, vb1', _, _, evb1', calC1⟩ := evalExprN_call1_inv evc1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
        obtain ⟨hb1lo, hb1hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC1)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev4096
        obtain rfl := binop_mul opM1
        obtain rfl := binop_add opA1
        obtain ⟨vc2, v64, _, evc2, ev64, opM2⟩ := evalExprN_binary_inv evt2
        obtain ⟨_, vb2', _, _, evb2', calC2⟩ := evalExprN_call1_inv evc2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2'
        obtain ⟨hb2lo, hb2hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC2)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain rfl := binop_mul opM2
        obtain rfl := binop_add opA2
        obtain ⟨_, vb3', _, _, evb3', calC3⟩ := evalExprN_call1_inv evc3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb3'
        obtain ⟨hb3lo, hb3hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC3)
        obtain rfl := binop_add opA3
        set cp4 : Nat := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
            (b2.toNat - 128) * 64 + (b3.toNat - 128)
        have hcp4_cast : ((((b0.toNat : F) - ((240 : Nat) : F)) * ((262144 : Nat) : F) +
            ((b1.toNat - 128 : Nat) : F) * ((4096 : Nat) : F)) +
            ((b2.toNat - 128 : Nat) : F) * ((64 : Nat) : F)) +
            ((b3.toNat - 128 : Nat) : F) = (cp4 : F) := by
          rw [← Nat.cast_sub hge240, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
            ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
        have hcp4_u32 : cp4 < U32.base := by have := b0.toNat_lt; unfold U32.base; omega
        rw [hcp4_cast] at k4d
        obtain ⟨_, evLt65, k4e⟩ := evalExprN_match_lit_only_inv k4d
        obtain ⟨_, vcp1, v65, _, _, _, evcp1, ev65, cal65⟩ := evalExprN_call2_inv evLt65
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨h65, rfl⟩ := u32_ltf_nat fc w hcp4_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal65)
        have hge65 : 65536 ≤ cp4 := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h65; exact zero_ne_one (Value.field.inj h65)
        obtain ⟨_, evLtMax, evOut4⟩ := evalExprN_match_lit_only_inv k4e
        obtain ⟨_, vcp2, vmax, _, _, _, evcp2, evmax, calMax⟩ := evalExprN_call2_inv evLtMax
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evmax
        obtain ⟨hmax, rfl⟩ := u32_ltf_nat fc w hcp4_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn calMax)
        have hltMax : cp4 < 1114112 := by
          by_contra hge; rw [ite_eq_right (by omega)] at hmax; exact one_ne_zero (Value.field.inj hmax)
        obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
        obtain ⟨ch, hch, henc⟩ := encode_four hge240 hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi hge65 hltMax
        exact ⟨rfl, ch, r3, vr3, by rw [hch], hvr3, by simp [henc]⟩

private theorem eval_utf8_validate_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs p →
      EvalFnN world d "KernelPrim::utf8_validate" [p] h r h' →
      r = .tuple [] ∧ h' = h ∧ ValidUtf8Bytes bs := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro bs p r h h' hbs evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hbs body with
      ⟨rfl, evNil⟩ | ⟨b0, rest, vb0, vrest, rfl, hvb0, hvrest, evCons⟩
    · cases evNil with
      | tuple hargs => cases hargs; exact ⟨rfl, rfl, [], rfl⟩
    · have hvb0' : vb0 = bv b0 := hvb0; subst hvb0'
      obtain ⟨_, vrem, _, evDec, k1⟩ := evalExprN_let_tuple2_wild_left_inv evCons
      obtain ⟨_, vb0', vr', _, _, _, evb0', evr', calDec⟩ := evalExprN_call2_inv evDec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
      obtain ⟨rfl, ch, rem, prem, hpair, hrem, henc⟩ :=
        eval_utf8_decode_one fc w hvrest (evalFnN_to_evalFn calDec)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨_, rfl⟩ := hpair
      obtain ⟨d', vrem', _, hlt, evrem', calRec⟩ := evalExprN_call1_inv k1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrem'
      obtain ⟨rfl, rfl, cs, hcs⟩ := ih d' hlt hrem calRec
      exact ⟨rfl, rfl, ch :: cs, by simp [List.flatMap_cons, hcs, henc]⟩

theorem eval_utf8_validate (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs p)
    (ev : EvalFn world "KernelPrim::utf8_validate" [p] h r h') :
    r = .tuple [] ∧ h' = h ∧ ValidUtf8Bytes bs := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_utf8_validate_N fc w d hbs evN

private theorem u32_from_field_to_bytes_exact (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
    {n : Nat} (hn : n < U32.base) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world [] locals
      (.call "UInt32::to_bytes" (some []) [.call "UInt32::from_field" (some []) [e]]) h r h')
    (hdet : ∀ v h1, EvalExpr world [] locals e h v h1 → v = .field (n : F) ∧ h1 = h) :
    r = .tuple [.field ((n % 256 : Nat) : F), .field (((n / 256) % 256 : Nat) : F),
                .field (((n / 65536) % 256 : Nat) : F), .field (((n / 16777216) % 256 : Nat) : F)] ∧
      h' = h := by
  obtain ⟨vw, _, evFF, calTB⟩ := evalExpr_call1_inv ev
  obtain ⟨ve, _, eve, calFF⟩ := evalExpr_call1_inv evFF
  obtain ⟨rfl, rfl⟩ := hdet _ _ eve
  obtain ⟨m, hm, heqm, hwm, rfl⟩ := w.base.u32_from_field _ _ _ _ calFF
  have hnm : n = m := fc.natCast_inj (lt_trans hn (by unfold U32.base; omega))
    (lt_trans hm (by unfold U32.base; omega)) (Value.field.inj heqm)
  subst hnm
  obtain ⟨rfl, rfl⟩ := w.base.u32_to_bytes n vw _ _ _ hwm calTB
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, hpack, rfl⟩ := hwm
  refine ⟨?_, rfl⟩
  rw [hpack]; unfold U32.pack
  have hb0 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) % 256 = b0 := by omega
  have hb1 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) / 256 % 256 = b1 := by omega
  have hb2 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) / 65536 % 256 = b2 := by omega
  have hb3 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) / 16777216 % 256 = b3 := by omega
  rw [hb0, hb1, hb2, hb3]

private theorem eval_u8_from_field_nat (w : KernelPrimWorld world)
    {n : Nat} (hn : n < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_field" [.field (n : F)] h r h') :
    r = bv (UInt8.ofNat n) ∧ h' = h := by
  obtain ⟨rfl, rfl, _, _, _⟩ := w.base.u8_from_field _ _ _ _ ev
  exact ⟨(bv_ofNat hn).symm, rfl⟩

theorem eval_utf8_encode_prepend (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {ch : Char} {bs : List UInt8} {ptail r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h bs ptail)
    (ev : EvalFn world "KernelPrim::utf8_encode_prepend" [.field (ch.toNat : F), ptail] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (String.utf8EncodeChar ch ++ bs) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  have hcp_lt : ch.toNat < 1114112 := char_toNat_lt ch
  have hcp_u32 : ch.toNat < U32.base := by unfold U32.base; omega
  obtain ⟨vscr1, _, evLt128, hcase1⟩ := evalExprN_match_lit_wild_inv body
  obtain ⟨_, vcp1, v128, _, _, _, evcp1, ev128, cal128⟩ := evalExprN_call2_inv evLt128
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128
  obtain ⟨h128, rfl⟩ := u32_ltf_nat fc w hcp_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal128)
  rcases hcase1 with ⟨hv1, ev1b⟩ | ⟨hvne1, k2⟩
  · have hlt128 : ch.toNat < 128 := by
      by_contra hge; rw [ite_eq_right (by omega)] at h128; exact one_ne_zero (Value.field.inj (hv1.symm.trans h128))
    obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
      evalExprN_store_listCons_inv ty_subst_nil_field ev1b
    obtain ⟨_, vcp', _, _, evcp', calFF⟩ := evalExprN_call1_inv evhd
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
    obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calFF)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
    rw [utf8EncodeChar_eq, ite_eq_left (by omega)]
    exact ⟨Heap.Extends.snoc _ _, WitnessIO.ByteStreamRel.allocCons htail⟩
  · have hge128 : 128 ≤ ch.toNat := by
      by_contra hlt; rw [ite_eq_left (by omega)] at h128; exact hvne1 h128
    obtain ⟨vscr2, _, evLt2048, hcase2⟩ := evalExprN_match_lit_wild_inv k2
    obtain ⟨_, vcp2, v2048, _, _, _, evcp2, ev2048, cal2048⟩ := evalExprN_call2_inv evLt2048
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2048
    obtain ⟨h2048, rfl⟩ := u32_ltf_nat fc w hcp_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal2048)
    -- Helper to invert `UInt32::to_bytes(UInt32::from_field(v * 4))` cleanly
    have hmul4 : ∀ {locals : Environment F Nat} {vname : String} {x : Nat}
        {h1 h2 : Heap F} {rv : SourceValue F},
        x * 4 < U32.base →
        locals.find? (·.1 == vname) = some (vname, .field (x : F)) →
        EvalExprN world d [] locals
          (.call "UInt32::to_bytes" (some [])
            [.call "UInt32::from_field" (some []) [.binary .mul (.var vname) (.literal ((4 : Nat) : F))]])
          h1 rv h2 →
        rv = .tuple [.field (((x * 4) % 256 : Nat) : F), .field (((x * 4 / 256) % 256 : Nat) : F),
                     .field (((x * 4 / 65536) % 256 : Nat) : F), .field (((x * 4 / 16777216) % 256 : Nat) : F)] ∧
          h2 = h1 := by
      intro locals vname x h1 h2 rv hlt hlk e
      have e0 := e.toEvalExpr
      exact u32_from_field_to_bytes_exact fc w hlt e0 fun v h' ev' => by
        obtain ⟨vx, v4, _, evx, ev4, opM⟩ := evalExpr_binary_inv ev'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evx
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev4
        obtain rfl := binop_mul opM
        exact ⟨by rw [← Nat.cast_mul], rfl⟩
    rcases hcase2 with ⟨hv2, ev2b⟩ | ⟨hvne2, k3⟩
    · have hlt2048 : ch.toNat < 2048 := by
        by_contra hge; rw [ite_eq_right (by omega)] at h2048; exact one_ne_zero (Value.field.inj (hv2.symm.trans h2048))
      obtain ⟨_, vx1, _, _, _, evM4, k2a⟩ := evalExprN_let_array4_wild1_inv ev2b
      obtain ⟨ht4, rfl⟩ := hmul4 (x := ch.toNat) (by unfold U32.base; omega) (by simp) evM4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4
      obtain ⟨_, rfl, _, _⟩ := ht4
      obtain ⟨vq1, _, evQ1, k2b⟩ := evalExprN_let_bind_inv k2a
      obtain ⟨_, vx1', _, _, evx1', calTF⟩ := evalExprN_call1_inv evQ1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx1'
      obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
      have hq1 : ch.toNat * 4 / 256 % 256 = ch.toNat / 64 := by omega
      rw [hq1] at k2b
      obtain ⟨vg0, _, evG0, k2c⟩ := evalExprN_let_bind_inv k2b
      obtain ⟨vcp', v64q, _, evcp', ev64q, opSub⟩ := evalExprN_binary_inv evG0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
      obtain ⟨v64, vq1', _, ev64, evq1', opMul⟩ := evalExprN_binary_inv ev64q
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
      obtain rfl := binop_mul opMul; obtain rfl := binop_sub opSub
      have hg0 : (ch.toNat : F) - ((64 : Nat) : F) * ((ch.toNat / 64 : Nat) : F) = ((ch.toNat % 64 : Nat) : F) := by
        rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.mul_div_le _ 64)]; congr 1; omega
      rw [hg0] at k2c
      obtain ⟨vl1, _, evL1, k2d⟩ := evalExprN_let_bind_inv k2c
      obtain ⟨_, va1, _, _, eva1, calL1⟩ := evalExprN_call1_inv evL1
      obtain ⟨vq1'', v192, _, evq1'', ev192, opA1⟩ := evalExprN_binary_inv eva1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1''
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev192
      obtain rfl := binop_add opA1
      rw [show ((ch.toNat / 64 : Nat) : F) + ((192 : Nat) : F) = ((ch.toNat / 64 % 32 + 192 : Nat) : F) by
        rw [← Nat.cast_add]; congr 1; omega] at calL1
      obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calL1)
      obtain ⟨vt1, _, evT1, k2e⟩ := evalExprN_let_bind_inv k2d
      obtain ⟨_, va2, _, _, eva2, calT1⟩ := evalExprN_call1_inv evT1
      obtain ⟨vg0', v128', _, evg0', ev128', opA2⟩ := evalExprN_binary_inv eva2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg0'
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128'
      obtain rfl := binop_add opA2
      rw [show ((ch.toNat % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat % 64 + 128 : Nat) : F) by
        rw [← Nat.cast_add]] at calT1
      obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT1)
      obtain ⟨vhd1, vtl1, _, _, evhd1, evtl1, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field k2e
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd1
      obtain ⟨vhd2, vtl2, _, _, evhd2, evtl2, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field evtl1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evtl2
      rw [utf8EncodeChar_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons htail)⟩
    · have hge2048 : 2048 ≤ ch.toNat := by
        by_contra hlt; rw [ite_eq_left (by omega)] at h2048; exact hvne2 h2048
      obtain ⟨vscr3, _, evLt65, hcase3⟩ := evalExprN_match_lit_wild_inv k3
      obtain ⟨_, vcp3, v65, _, _, _, evcp3, ev65, cal65⟩ := evalExprN_call2_inv evLt65
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp3
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨h65, rfl⟩ := u32_ltf_nat fc w hcp_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal65)
      rcases hcase3 with ⟨hv3, ev3b⟩ | ⟨hvne3, ev4b⟩
      · have hlt65 : ch.toNat < 65536 := by
          by_contra hge; rw [ite_eq_right (by omega)] at h65; exact one_ne_zero (Value.field.inj (hv3.symm.trans h65))
        obtain ⟨_, vx1, vx2, _, _, evM4, k3a⟩ := evalExprN_let_array4_wild12_inv ev3b
        obtain ⟨ht4, rfl⟩ := hmul4 (x := ch.toNat) (by unfold U32.base; omega) (by simp) evM4
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4
        obtain ⟨_, rfl, rfl, _⟩ := ht4
        obtain ⟨vq1, _, evQ1, k3b⟩ := evalExprN_let_bind_inv k3a
        obtain ⟨va1, vm1, _, eva1, evm1, opAq1⟩ := evalExprN_binary_inv evQ1
        obtain ⟨_, vx1', _, _, evx1', calTF1⟩ := evalExprN_call1_inv eva1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF1)
        obtain ⟨v256, vx2c, _, ev256, evx2c, opMq1⟩ := evalExprN_binary_inv evm1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vx2', _, _, evx2', calTF2⟩ := evalExprN_call1_inv evx2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx2'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF2)
        obtain rfl := binop_mul opMq1; obtain rfl := binop_add opAq1
        have hq1 : ((ch.toNat * 4 / 256 % 256 : Nat) : F) +
            ((256 : Nat) : F) * ((ch.toNat * 4 / 65536 % 256 : Nat) : F) =
            ((ch.toNat / 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; omega
        rw [hq1] at k3b
        obtain ⟨vg0, _, evG0, k3c⟩ := evalExprN_let_bind_inv k3b
        obtain ⟨vcp', v64q, _, evcp', ev64q, opSub0⟩ := evalExprN_binary_inv evG0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
        obtain ⟨v64, vq1', _, ev64, evq1', opMul0⟩ := evalExprN_binary_inv ev64q
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
        obtain rfl := binop_mul opMul0; obtain rfl := binop_sub opSub0
        have hg0 : (ch.toNat : F) - ((64 : Nat) : F) * ((ch.toNat / 64 : Nat) : F) = ((ch.toNat % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.mul_div_le _ 64)]; congr 1; omega
        rw [hg0] at k3c
        obtain ⟨_, vy1, _, _, _, evM4b, k3d⟩ := evalExprN_let_array4_wild1_inv k3c
        obtain ⟨ht4b, rfl⟩ := hmul4 (x := ch.toNat / 64) (by unfold U32.base; omega) (by simp) evM4b
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4b
        obtain ⟨_, rfl, _, _⟩ := ht4b
        obtain ⟨vq2, _, evQ2, k3e⟩ := evalExprN_let_bind_inv k3d
        obtain ⟨_, vy1', _, _, evy1', calTF3⟩ := evalExprN_call1_inv evQ2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evy1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF3)
        have hq2 : (ch.toNat / 64) * 4 / 256 % 256 = ch.toNat / 4096 := by omega
        rw [hq2] at k3e
        obtain ⟨vg1, _, evG1, k3f⟩ := evalExprN_let_bind_inv k3e
        obtain ⟨vq1'', v64q2, _, evq1'', ev64q2, opSub1⟩ := evalExprN_binary_inv evG1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1''
        obtain ⟨v64', vq2', _, ev64', evq2', opMul1⟩ := evalExprN_binary_inv ev64q2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2'
        obtain rfl := binop_mul opMul1; obtain rfl := binop_sub opSub1
        have hg1 : ((ch.toNat / 64 : Nat) : F) - ((64 : Nat) : F) * ((ch.toNat / 4096 : Nat) : F) =
            ((ch.toNat / 64 % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (show 64 * (ch.toNat / 4096) ≤ ch.toNat / 64 by omega)]
          congr 1; omega
        rw [hg1] at k3f
        obtain ⟨vl2, _, evL2, k3g⟩ := evalExprN_let_bind_inv k3f
        obtain ⟨_, val2, _, _, eval2, calL2⟩ := evalExprN_call1_inv evL2
        obtain ⟨vq2'', v224, _, evq2'', ev224, opAl2⟩ := evalExprN_binary_inv eval2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2''
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev224
        obtain rfl := binop_add opAl2
        rw [show ((ch.toNat / 4096 : Nat) : F) + ((224 : Nat) : F) = ((ch.toNat / 4096 % 16 + 224 : Nat) : F) by
          rw [← Nat.cast_add]; congr 1; omega] at calL2
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calL2)
        obtain ⟨vt1, _, evT1, k3h⟩ := evalExprN_let_bind_inv k3g
        obtain ⟨_, vat1, _, _, evat1, calT1⟩ := evalExprN_call1_inv evT1
        obtain ⟨vg1', v128', _, evg1', ev128', opAt1⟩ := evalExprN_binary_inv evat1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg1'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128'
        obtain rfl := binop_add opAt1
        rw [show ((ch.toNat / 64 % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat / 64 % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT1
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT1)
        obtain ⟨vt2, _, evT2, k3i⟩ := evalExprN_let_bind_inv k3h
        obtain ⟨_, vat2, _, _, evat2, calT2⟩ := evalExprN_call1_inv evT2
        obtain ⟨vg0', v128'', _, evg0', ev128'', opAt2⟩ := evalExprN_binary_inv evat2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg0'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128''
        obtain rfl := binop_add opAt2
        rw [show ((ch.toNat % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT2
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT2)
        obtain ⟨vhd1, vtl1, _, _, evhd1, evtl1, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field k3i
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd1
        obtain ⟨vhd2, vtl2, _, _, evhd2, evtl2, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd2
        obtain ⟨vhd3, vtl3, _, _, evhd3, evtl3, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evtl3
        rw [utf8EncodeChar_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact ⟨((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _),
          WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons htail))⟩
      · have hge65 : 65536 ≤ ch.toNat := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h65; exact hvne3 h65
        obtain ⟨_, vx1, vx2, _, _, evM4, k4a⟩ := evalExprN_let_array4_wild12_inv ev4b
        obtain ⟨ht4, rfl⟩ := hmul4 (x := ch.toNat) (by unfold U32.base; omega) (by simp) evM4
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4
        obtain ⟨_, rfl, rfl, _⟩ := ht4
        obtain ⟨vq1, _, evQ1, k4b⟩ := evalExprN_let_bind_inv k4a
        obtain ⟨va1, vm1, _, eva1, evm1, opAq1⟩ := evalExprN_binary_inv evQ1
        obtain ⟨_, vx1', _, _, evx1', calTF1⟩ := evalExprN_call1_inv eva1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF1)
        obtain ⟨v256, vx2c, _, ev256, evx2c, opMq1⟩ := evalExprN_binary_inv evm1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vx2', _, _, evx2', calTF2⟩ := evalExprN_call1_inv evx2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx2'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF2)
        obtain rfl := binop_mul opMq1; obtain rfl := binop_add opAq1
        have hq1 : ((ch.toNat * 4 / 256 % 256 : Nat) : F) +
            ((256 : Nat) : F) * ((ch.toNat * 4 / 65536 % 256 : Nat) : F) =
            ((ch.toNat / 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; omega
        rw [hq1] at k4b
        obtain ⟨vg0, _, evG0, k4c⟩ := evalExprN_let_bind_inv k4b
        obtain ⟨vcp', v64q, _, evcp', ev64q, opSub0⟩ := evalExprN_binary_inv evG0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
        obtain ⟨v64, vq1', _, ev64, evq1', opMul0⟩ := evalExprN_binary_inv ev64q
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
        obtain rfl := binop_mul opMul0; obtain rfl := binop_sub opSub0
        have hg0 : (ch.toNat : F) - ((64 : Nat) : F) * ((ch.toNat / 64 : Nat) : F) = ((ch.toNat % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.mul_div_le _ 64)]; congr 1; omega
        rw [hg0] at k4c
        obtain ⟨_, vy1, vy2, _, _, evM4b, k4d⟩ := evalExprN_let_array4_wild12_inv k4c
        obtain ⟨ht4b, rfl⟩ := hmul4 (x := ch.toNat / 64) (by unfold U32.base; omega) (by simp) evM4b
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4b
        obtain ⟨_, rfl, rfl, _⟩ := ht4b
        obtain ⟨vq2, _, evQ2, k4e⟩ := evalExprN_let_bind_inv k4d
        obtain ⟨vay1, vmy2, _, evay1, evmy2, opAq2⟩ := evalExprN_binary_inv evQ2
        obtain ⟨_, vy1', _, _, evy1', calTF3⟩ := evalExprN_call1_inv evay1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evy1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF3)
        obtain ⟨v256b, vy2c, _, ev256b, evy2c, opMq2⟩ := evalExprN_binary_inv evmy2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256b
        obtain ⟨_, vy2', _, _, evy2', calTF4⟩ := evalExprN_call1_inv evy2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evy2'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF4)
        obtain rfl := binop_mul opMq2; obtain rfl := binop_add opAq2
        have hq2 : (((ch.toNat / 64) * 4 / 256 % 256 : Nat) : F) +
            ((256 : Nat) : F) * (((ch.toNat / 64) * 4 / 65536 % 256 : Nat) : F) = ((ch.toNat / 4096 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; omega
        rw [hq2] at k4e
        obtain ⟨vg1, _, evG1, k4f⟩ := evalExprN_let_bind_inv k4e
        obtain ⟨vq1'', v64q2, _, evq1'', ev64q2, opSub1⟩ := evalExprN_binary_inv evG1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1''
        obtain ⟨v64', vq2', _, ev64', evq2', opMul1⟩ := evalExprN_binary_inv ev64q2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2'
        obtain rfl := binop_mul opMul1; obtain rfl := binop_sub opSub1
        have hg1 : ((ch.toNat / 64 : Nat) : F) - ((64 : Nat) : F) * ((ch.toNat / 4096 : Nat) : F) =
            ((ch.toNat / 64 % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (show 64 * (ch.toNat / 4096) ≤ ch.toNat / 64 by omega)]
          congr 1; omega
        rw [hg1] at k4f
        obtain ⟨_, vz1, _, _, _, evM4c, k4g⟩ := evalExprN_let_array4_wild1_inv k4f
        obtain ⟨ht4c, rfl⟩ := hmul4 (x := ch.toNat / 4096) (by unfold U32.base; omega) (by simp) evM4c
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4c
        obtain ⟨_, rfl, _, _⟩ := ht4c
        obtain ⟨vq3, _, evQ3, k4h⟩ := evalExprN_let_bind_inv k4g
        obtain ⟨_, vz1', _, _, evz1', calTF5⟩ := evalExprN_call1_inv evQ3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evz1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF5)
        have hq3 : (ch.toNat / 4096) * 4 / 256 % 256 = ch.toNat / 262144 := by omega
        rw [hq3] at k4h
        obtain ⟨vg2, _, evG2, k4i⟩ := evalExprN_let_bind_inv k4h
        obtain ⟨vq2'', v64q3, _, evq2'', ev64q3, opSub2⟩ := evalExprN_binary_inv evG2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2''
        obtain ⟨v64'', vq3', _, ev64'', evq3', opMul2⟩ := evalExprN_binary_inv ev64q3
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq3'
        obtain rfl := binop_mul opMul2; obtain rfl := binop_sub opSub2
        have hg2 : ((ch.toNat / 4096 : Nat) : F) - ((64 : Nat) : F) * ((ch.toNat / 262144 : Nat) : F) =
            ((ch.toNat / 4096 % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (show 64 * (ch.toNat / 262144) ≤ ch.toNat / 4096 by omega)]
          congr 1; omega
        rw [hg2] at k4i
        obtain ⟨vl3, _, evL3, k4j⟩ := evalExprN_let_bind_inv k4i
        obtain ⟨_, val3, _, _, eval3, calL3⟩ := evalExprN_call1_inv evL3
        obtain ⟨vq3'', v240, _, evq3'', ev240, opAl3⟩ := evalExprN_binary_inv eval3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq3''
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev240
        obtain rfl := binop_add opAl3
        rw [show ((ch.toNat / 262144 : Nat) : F) + ((240 : Nat) : F) = ((ch.toNat / 262144 % 8 + 240 : Nat) : F) by
          rw [← Nat.cast_add]; congr 1; omega] at calL3
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calL3)
        obtain ⟨vt1, _, evT1, k4k⟩ := evalExprN_let_bind_inv k4j
        obtain ⟨_, vat1, _, _, evat1, calT1⟩ := evalExprN_call1_inv evT1
        obtain ⟨vg2', v128a, _, evg2', ev128a, opAt1⟩ := evalExprN_binary_inv evat1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg2'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128a
        obtain rfl := binop_add opAt1
        rw [show ((ch.toNat / 4096 % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat / 4096 % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT1
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT1)
        obtain ⟨vt2, _, evT2, k4l⟩ := evalExprN_let_bind_inv k4k
        obtain ⟨_, vat2, _, _, evat2, calT2⟩ := evalExprN_call1_inv evT2
        obtain ⟨vg1', v128b, _, evg1', ev128b, opAt2⟩ := evalExprN_binary_inv evat2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg1'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128b
        obtain rfl := binop_add opAt2
        rw [show ((ch.toNat / 64 % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat / 64 % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT2
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT2)
        obtain ⟨vt3, _, evT3, k4m⟩ := evalExprN_let_bind_inv k4l
        obtain ⟨_, vat3, _, _, evat3, calT3⟩ := evalExprN_call1_inv evT3
        obtain ⟨vg0', v128c, _, evg0', ev128c, opAt3⟩ := evalExprN_binary_inv evat3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg0'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128c
        obtain rfl := binop_add opAt3
        rw [show ((ch.toNat % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT3
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT3)
        obtain ⟨vhd1, vtl1, _, _, evhd1, evtl1, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field k4m
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd1
        obtain ⟨vhd2, vtl2, _, _, evhd2, evtl2, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd2
        obtain ⟨vhd3, vtl3, _, _, evhd3, evtl3, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd3
        obtain ⟨vhd4, vtl4, _, _, evhd4, evtl4, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evtl4
        rw [utf8EncodeChar_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨(((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
            (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _),
          WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons
            (WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons htail)))⟩

private theorem eval_utf8_last_go_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {bs : List UInt8} {p prev r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs p →
      EvalFnN world d "KernelPrim::utf8_last_go" [p, prev] h r h' →
      h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d ∧
        r = match cs.getLast? with | some c => .field (c.toNat : F) | none => prev := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro bs p prev r h h' hbs evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hbs body with
      ⟨rfl, evNil⟩ | ⟨b0, rest, vb0, vrest, rfl, hvb0, hvrest, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evNil
      exact ⟨rfl, [], rfl, Nat.zero_le _, rfl⟩
    · have hvb0' : vb0 = bv b0 := hvb0; subst hvb0'
      obtain ⟨vcp, vrem, _, evDec, k1⟩ := evalExprN_let_tuple2_inv evCons
      obtain ⟨_, vb0', vr', _, _, _, evb0', evr', calDec⟩ := evalExprN_call2_inv evDec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
      obtain ⟨rfl, ch, rem, prem, hpair, hrem, henc⟩ :=
        eval_utf8_decode_one fc w hvrest (evalFnN_to_evalFn calDec)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨d', vrem', vcp', _, _, hlt, evrem', evcp', calRec⟩ := evalExprN_call2_inv k1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrem'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
      obtain ⟨rfl, cs, hcs, hlen, hr⟩ := ih d' hlt hrem calRec
      refine ⟨rfl, ch :: cs, by simp [List.flatMap_cons, hcs, henc],
        by simp only [List.length_cons]; omega, ?_⟩
      cases cs with
      | nil => simpa using hr
      | cons c2 cs2 => rw [List.getLast?_cons_cons]; exact hr

/-- Depth-indexed soundness of `KernelPrim::utf8_last_codepoint`, additionally certifying
`cs.length ≤ d` and `bs.length ≤ 4 * d`. -/
theorem eval_utf8_last_codepoint_N_bound (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {d : Nat} {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs p)
    (evN : EvalFnN world d "KernelPrim::utf8_last_codepoint" [p] h r h') :
    h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
      cs.length ≤ d ∧ bs.length ≤ 4 * d ∧ r = .field (utf8LastCodepoint cs : F) := by
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨d', vp', v65, _, _, hlt, evp', ev65, calGo⟩ := evalExprN_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
  obtain ⟨rfl, cs, hcs, hlen, hr⟩ := eval_utf8_last_go_N fc w d' hbs calGo
  have hbsLen : bs.length ≤ 4 * d := by
    rw [← hcs]
    have h4 := flatMap_utf8EncodeChar_length_le cs
    omega
  refine ⟨rfl, cs, hcs, by omega, hbsLen, ?_⟩
  cases hlast : cs.getLast? with
  | none => simp only [hlast] at hr; simp [utf8LastCodepoint, hlast, hr]
  | some c => simp only [hlast] at hr; simp [utf8LastCodepoint, hlast, hr]

theorem eval_utf8_last_codepoint (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs p)
    (ev : EvalFn world "KernelPrim::utf8_last_codepoint" [p] h r h') :
    h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
      r = .field (utf8LastCodepoint cs : F) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨hh, cs, hcs, _, _, hr⟩ := eval_utf8_last_codepoint_N_bound fc w hbs evN
  exact ⟨hh, cs, hcs, hr⟩

end ChipProofs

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

/-- Construct `KernelPrimContracts` from `KernelPrimWorld` over any `FieldCompatible F` field. -/
theorem KernelPrimContracts.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : KernelPrimWorld world) : KernelPrimContracts world where
  u64 := w.base.u64
  u8_to_field := w.base.u8_to_field
  u8_from_field := w.base.u8_from_field
  u64_from_fields := w.base.u64_from_fields
  u32_from_bytes := w.base.u32_from_bytes
  u64_byte := fun _ _ _ _ hb ev => by
    obtain ⟨hr, rfl⟩ := eval_u64_byte fc w hb ev
    have h0 := (repU64_iff_isU64Val _ _ _).mp hr
    exact ⟨rfl, by simpa [u64Mk_toNat] using h0⟩
  klimbs_nil := fun _ _ _ ev => eval_klimbs_nil w ev
  klimbs_cons := fun _ _ _ _ _ _ _ hw hp ev => eval_klimbs_cons w hw hp ev
  klimbs_step := fun _ _ _ _ _ hp ev => eval_klimbs_step fc w hp ev
  klimbs_of_u64 := fun _ _ _ _ _ hw ev => eval_klimbs_of_u64 w hw ev
  klimbs_to_u64 := fun _ _ _ _ _ hx ev => eval_klimbs_to_u64 fc w hx ev
  klimbs_of_field := fun _ _ _ _ ev => eval_klimbs_of_field w ev
  klimbs_to_field := fun _ _ _ _ _ hx ev => eval_klimbs_to_field fc w hx ev
  klimbs_of_u32 := fun _ _ _ _ _ hw ev => eval_klimbs_of_u32 w hw ev
  klimbs_to_u32 := fun _ _ _ _ _ hx ev => eval_klimbs_to_u32 fc w hx ev
  klimbs_low_u64 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u64 fc w hx ev
  klimbs_low_u32 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u32 w hx ev
  klimbs_low_u16 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u16 w hx ev
  klimbs_low_u8 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u8 w hx ev
  nat_is_zero := fun _ _ _ _ _ hp ev => eval_klimbs_is_zero w hp ev
  nat_normalize := fun _ _ _ _ _ hp ev => eval_klimbs_normalize w hp ev
  nat_succ := fun _ _ _ _ _ hp ev => eval_klimbs_succ fc w hp ev
  nat_pred := fun _ _ _ _ _ hp ev => eval_klimbs_dec fc w hp ev
  nat_add := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_add fc w ha hb ev
  nat_sub := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_sub fc w ha hb ev
  nat_mul := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_mul fc w ha hb ev
  nat_div_mod := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_div_mod fc w ha hb ev
  nat_div := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_div fc w ha hb ev
  nat_mod := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_mod fc w ha hb ev
  nat_gcd := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_gcd fc w ha hb ev
  nat_pow := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_pow fc w ha hb ev
  nat_beq := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_beq w ha hb ev
  nat_ble := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_le fc w ha hb ev
  nat_blt := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_lt fc w ha hb ev
  nat_land := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_land w ha hb ev
  nat_lor := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_lor w ha hb ev
  nat_xor := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_xor w ha hb ev
  nat_shl := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_shl fc w ha hb ev
  nat_shr := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_shr fc w ha hb ev
  int_neg := fun _ _ _ _ _ ha ev => eval_int_neg w ha ev
  int_nat_abs := fun _ _ _ _ _ ha ev => eval_int_nat_abs w ha ev
  int_add := fun _ _ _ _ _ _ _ ha hb ev => eval_int_add fc w ha hb ev
  int_sub := fun _ _ _ _ _ _ _ ha hb ev => eval_int_sub fc w ha hb ev
  int_mul := fun _ _ _ _ _ _ _ ha hb ev => eval_int_mul fc w ha hb ev
  int_emod := fun _ _ _ _ _ _ _ ha hb ev => eval_int_emod fc w ha hb ev
  int_ediv := fun _ _ _ _ _ _ _ ha hb ev => eval_int_ediv fc w ha hb ev
  int_bmod := fun _ _ _ _ _ _ _ ha hm ev => eval_int_bmod fc w ha hm ev
  int_bdiv := fun _ _ _ _ _ _ _ ha hm ev => eval_int_bdiv fc w ha hm ev
  int_pow := fun _ _ _ _ _ _ _ ha he ev => eval_int_pow fc w ha he ev
  bitvec_to_nat := fun _ _ _ _ _ _ _ hw hn ev => eval_bitvec_to_nat fc w hw hn ev
  bitvec_ult := fun _ _ _ _ _ _ _ _ _ hw hl hr ev => eval_bitvec_ult fc w hw hl hr ev
  str_eq := fun _ _ _ _ _ _ _ ha hb ev => eval_bytestream_eq fc w ha hb ev
  str_append := fun _ _ _ _ _ _ _ ha hb ev => eval_bytestream_concat w ha hb ev
  str_byte_size := fun _ _ _ _ _ ha ev => eval_bytestream_len w ha ev
  str_utf8_valid := fun _ _ _ _ _ hbs ev => eval_utf8_validate fc w hbs ev
  str_utf8_encode := fun _ _ _ _ _ _ htail ev => eval_utf8_encode_prepend fc w htail ev
  str_last_char := fun _ _ _ _ _ hbs ev => eval_utf8_last_codepoint fc w hbs ev

/-- **Top-level computable check → operational `KernelPrimContracts`** over ANY prime field
`[Field F] [DecidableEq F]` satisfying `FieldCompatible F`. -/
theorem KernelPrimContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofWorld fc (kernelPrimWorld_of_check fc h)

theorem fieldCompatible_bn254 : FieldCompatible Aiur.Library.Field.BN254.F :=
  FieldCompatible.of_charP Aiur.Library.Field.BN254.F Aiur.Library.Field.BN254.modulus (by decide)

theorem fieldCompatible_bls12381 : FieldCompatible Aiur.Library.Field.BLS12381.F :=
  FieldCompatible.of_charP Aiur.Library.Field.BLS12381.F Aiur.Library.Field.BLS12381.modulus (by decide)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `KernelPrimContracts.ofCheck`. -/
theorem KernelPrimContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck goldilocks_fieldCompatible h

/-- Concrete BN254 `Fr` instantiation of `KernelPrimContracts.ofCheck`. -/
theorem KernelPrimContracts.ofCheckBN254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck fieldCompatible_bn254 h

/-- Concrete BLS12-381 `Fr` instantiation of `KernelPrimContracts.ofCheck`. -/
theorem KernelPrimContracts.ofCheckBLS12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck fieldCompatible_bls12381 h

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

/-! ### Section 5.5: Direct Bridge from `KernelPrimContracts` to `IxCK` `PrimOps` (All 17 `ixvm.prim.*` Bindings, `C3-6`) -/

/-- Heap representation of a Lean `Ix.Kernel.SignedNat` via its canonical `Int` denotation
`RepInt h a.toInt v`.

Domain / negative-zero note (`C3b-7`): `RepInt` enforces canonical zero (`n = 0 → s = 0`) on the
circuit representation `(s, p)`, so `RepSignedNat` relates `v` to `a.toInt` rather than the raw
unnormalized pair `(a.neg, a.mag)`. In particular, `⟨true, 0⟩` and `⟨false, 0⟩` share the same
`toInt = 0` and satisfy `repSignedNat_norm_iff`; every `Ix.Kernel.primInt*` operation depends only
on `a.toInt` and outputs a normalized `SignedNat` (`SignedNat.norm`). -/
def RepSignedNat (h : Heap F) (a : Ix.Kernel.SignedNat) (v : SourceValue F) : Prop :=
  RepInt h a.toInt v

theorem repSignedNat_norm_iff {h : Heap F} {a : Ix.Kernel.SignedNat} {v : SourceValue F} :
    RepSignedNat h (Ix.Kernel.SignedNat.norm a.neg a.mag) v ↔ RepSignedNat h a v := by
  simp only [RepSignedNat, Ix.Kernel.SignedNat.toInt_norm]

theorem repSignedNat_mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {a : Ix.Kernel.SignedNat} {v : SourceValue F} (r : RepSignedNat h₁ a v) :
    RepSignedNat h₂ a v :=
  repInt_mono ext r

theorem repSignedNat_of_parts {h : Heap F} {a : Ix.Kernel.SignedNat} {p : SourceValue F}
    (hnorm : a.mag = 0 → a.neg = false) (hmag : RepLimbsC h a.mag p) :
    RepSignedNat h a (.tuple [.field (if a.neg then 1 else 0), p]) := by
  refine ⟨if a.neg then 1 else 0, p, a.mag, ?_, rfl, hmag, ?_, ?_⟩
  · cases a.neg <;> simp
  · intro h0; simp [hnorm h0]
  · unfold intOfSignMag Ix.Kernel.SignedNat.toInt
    cases ha : a.neg
    · by_cases h0 : a.mag = 0 <;> simp [h0]
    · by_cases h0 : a.mag = 0 <;> simp [h0, one_ne_zero]

theorem repSignedNat_to_norm {h : Heap F} {a : Ix.Kernel.SignedNat} {v : SourceValue F}
    (hr : RepSignedNat h a v) :
    ∃ (a' : Ix.Kernel.SignedNat) (p : SourceValue F),
      (a'.mag = 0 → a'.neg = false) ∧
      a'.toInt = a.toInt ∧
      v = .tuple [.field (if a'.neg then 1 else 0), p] ∧
      RepLimbsC h a'.mag p := by
  obtain ⟨s, p, n, hs, rfl, hrc, hz, heq⟩ := hr
  refine ⟨⟨decide (s ≠ 0), n⟩, p, ?_, ?_, ?_, hrc⟩
  · intro h0; simp [hz h0]
  · unfold Ix.Kernel.SignedNat.toInt
    unfold intOfSignMag at heq
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte] at heq ⊢; exact heq
    · simp only [h0, ↓reduceIte] at heq ⊢
      rcases hs with rfl | rfl
      · simp at heq ⊢; exact heq
      · simp [one_ne_zero] at heq ⊢; exact heq
  · rcases hs with rfl | rfl
    · simp
    · simp [one_ne_zero]

omit [Field F] [DecidableEq F] in
theorem signedNat_eq_of_toInt_eq {a b : Ix.Kernel.SignedNat}
    (ha : a.mag = 0 → a.neg = false) (hb : b.mag = 0 → b.neg = false)
    (heq : a.toInt = b.toInt) : a = b := by
  cases a with | mk na ma =>
  cases b with | mk nb mb =>
  simp only at ha hb
  unfold Ix.Kernel.SignedNat.toInt at heq
  simp only at heq
  by_cases hma : ma = 0
  · subst hma
    have hna : na = false := ha rfl
    subst hna
    simp only [↓reduceIte] at heq
    by_cases hmb : mb = 0
    · subst hmb; have hnb := hb rfl; subst hnb; rfl
    · simp only [hmb, ↓reduceIte] at heq
      cases nb <;> simp at heq <;> omega
  · by_cases hmb : mb = 0
    · subst hmb
      have hnb := hb rfl; subst hnb
      simp only [hma, ↓reduceIte] at heq
      cases na <;> simp at heq <;> omega
    · simp only [hma, hmb, ↓reduceIte] at heq
      cases na <;> cases nb <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at heq
      · have : ma = mb := by omega
        subst this; rfl
      · omega
      · omega
      · have : ma = mb := by omega
        subst this; rfl

omit [Field F] [DecidableEq F] in
private theorem utf8LastCodepoint_eq_getLastD :
    ∀ (cs : List Char), utf8LastCodepoint cs = (cs.getLastD 'A').toNat
  | [] => rfl
  | [_] => rfl
  | _ :: d :: ds => utf8LastCodepoint_eq_getLastD (d :: ds)

/-- **Direct chip-to-`IxCK` operational contracts for all 17 `ixvm.prim.*` bindings (`C3-6`)**,
joining `KernelPrimContracts` (`KernelPrimSpec.lean`) directly to the pure first-order kernel
primitives `Ix.Kernel.primInt*`, `primBitVec*`, `primBytes*`, `primUtf8*`
(`IxCK/Kernel/Verify/PrimOps.lean`). -/
structure KernelPrimIxCKContracts (world : World F) : Prop where
  -- 10 `Int` bindings (`ixvm.prim.int_*`)
  primIntNeg : ∀ a va h r h', RepSignedNat h a va →
    EvalFn world "KernelPrim::int_neg" [va] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntNeg a) r
  primIntNatAbs : ∀ a va h r h', RepSignedNat h a va →
    EvalFn world "KernelPrim::int_nat_abs" [va] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primIntNatAbs a) r
  primIntAdd : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_add" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntAdd a b) r
  primIntSub : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_sub" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntSub a b) r
  primIntMul : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_mul" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntMul a b) r
  primIntEdiv : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_ediv" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEdiv a b) r
  primIntEmod : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_emod" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEmod a b) r
  primIntBdiv : ∀ a m va pm h r h', RepSignedNat h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBdiv a m) r
  primIntBmod : ∀ a m va pm h r h', RepSignedNat h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bmod" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBmod a m) r
  primIntPow : ∀ a e va pe h r h', RepSignedNat h a va → RepLimbs h e pe →
    EvalFn world "KernelPrim::int_pow" [va, pe] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntPow a e) r
  -- 2 `BitVec` bindings (`ixvm.prim.bitvec_*`)
  primBitVecToNat : ∀ w n pw pn h r h', RepLimbs h w pw → RepLimbs h n pn →
    EvalFn world "KernelPrim::bitvec_to_nat" [pw, pn] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primBitVecToNat w n) r
  primBitVecUlt : ∀ w l r_ pw pl pr h res h',
    RepLimbs h w pw → RepLimbs h l pl → RepLimbs h r_ pr →
    EvalFn world "KernelPrim::bitvec_ult" [pw, pl, pr] h res h' →
    Heap.Extends h h' ∧ res = .field (if Ix.Kernel.primBitVecUlt w l r_ then 1 else 0)
  -- 5 `String` / UTF-8 byte-list bindings (`ixvm.prim.str_*`)
  primBytesEq : ∀ sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFn world "KernelPrim::bytestream_eq" [pa, pb] h r h' →
    r = .field (if Ix.Kernel.primBytesEq sa sb then 1 else 0) ∧ h' = h
  primBytesAppend : ∀ sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFn world "KernelPrim::bytestream_concat" [pa, pb] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (Ix.Kernel.primBytesAppend sa sb) r
  primBytesLen : ∀ sa pa h r h', ByteStreamRel h sa pa →
    EvalFn world "KernelPrim::bytestream_len" [pa] h r h' →
    r = .field ((Ix.Kernel.primBytesLen sa : Nat) : F) ∧ h' = h
  primUtf8LastChar : ∀ bs p h r h', ByteStreamRel h bs p →
    EvalFn world "KernelPrim::utf8_last_codepoint" [p] h r h' →
    h' = h ∧ ValidUtf8Bytes bs ∧ r = .field ((Ix.Kernel.primUtf8LastChar bs : Nat) : F)
  primUtf8EncodePrepend : ∀ (ch : Char) bs ptail h r h', ByteStreamRel h bs ptail →
    EvalFn world "KernelPrim::utf8_encode_prepend" [.field (ch.toNat : F), ptail] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs) r

/-- Construct `KernelPrimIxCKContracts` (all 17 `ixvm.prim.*` bindings) directly from
`KernelPrimContracts` using the proved `IxCK/Kernel/Verify/PrimOps.lean` equations. -/
theorem KernelPrimIxCKContracts.ofContracts {world : World F}
    (c : KernelPrimContracts world) : KernelPrimIxCKContracts world where
  primIntNeg := fun a va h r h' ha ev => by
    obtain ⟨ext, hr⟩ := c.int_neg a.toInt va h r h' ha ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntNeg_toInt]; exact hr⟩
  primIntNatAbs := fun a va h r h' ha ev => by
    rw [Ix.Kernel.primIntNatAbs_eq]
    exact c.int_nat_abs a.toInt va h r h' ha ev
  primIntAdd := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_add a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntAdd_toInt]; exact hr⟩
  primIntSub := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_sub a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntSub_toInt]; exact hr⟩
  primIntMul := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_mul a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntMul_toInt]; exact hr⟩
  primIntEdiv := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_ediv a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEdiv_toInt]; exact hr⟩
  primIntEmod := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_emod a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEmod_toInt]; exact hr⟩
  primIntBdiv := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := c.int_bdiv a.toInt m va pm h r h' ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBdiv_toInt]; exact hr⟩
  primIntBmod := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := c.int_bmod a.toInt m va pm h r h' ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBmod_toInt]; exact hr⟩
  primIntPow := fun a e va pe h r h' ha he ev => by
    obtain ⟨ext, hr⟩ := c.int_pow a.toInt e va pe h r h' ha he ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntPow_toInt]; exact hr⟩
  primBitVecToNat := fun w n pw pn h r h' hw hn ev => by
    rw [Ix.Kernel.primBitVecToNat_eq]
    exact c.bitvec_to_nat w n pw pn h r h' hw hn ev
  primBitVecUlt := fun w l r_ pw pl pr h res h' hw hl hr ev => by
    obtain ⟨ext, rfl⟩ := c.bitvec_ult w l r_ pw pl pr h res h' hw hl hr ev
    refine ⟨ext, ?_⟩
    rw [Ix.Kernel.primBitVecUlt_eq]
    by_cases hlt : l % 2 ^ w < r_ % 2 ^ w <;> simp [hlt]
  primBytesEq := fun sa sb pa pb h r h' ha hb ev => by
    obtain ⟨rfl, rfl⟩ := c.str_eq sa sb pa pb h r h' ha hb ev
    refine ⟨?_, rfl⟩
    unfold Ix.Kernel.primBytesEq
    rw [Ix.Kernel.uint8ListEq_eq]
    by_cases heq : sa = sb <;> simp [heq]
  primBytesAppend := fun sa sb pa pb h r h' ha hb ev => by
    rw [Ix.Kernel.primBytesAppend_eq]
    exact c.str_append sa sb pa pb h r h' ha hb ev
  primBytesLen := fun sa pa h r h' ha ev => by
    rw [Ix.Kernel.primBytesLen_list]
    exact c.str_byte_size sa pa h r h' ha ev
  primUtf8LastChar := fun bs p h r h' hbs ev => by
    obtain ⟨rfl, cs, hcs, rfl⟩ := c.str_last_char bs p h r h' hbs ev
    refine ⟨rfl, ⟨cs, hcs⟩, ?_⟩
    have hlast : utf8LastCodepoint cs = Ix.Kernel.primUtf8LastChar bs := by
      have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
      have hba : (String.ofList cs).toByteArray.data.toList = bs := by
        rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
      rw [hba, String.toList_ofList] at hs
      rw [hs]
      exact utf8LastCodepoint_eq_getLastD cs
    rw [hlast]
  primUtf8EncodePrepend := fun ch bs ptail h r h' htail ev => by
    rw [Ix.Kernel.primUtf8EncodePrepend_char]
    exact c.str_utf8_encode ch bs ptail h r h' htail ev

/-- Top-level decidable world check (`checkKernelPrimWorld`) → `KernelPrimIxCKContracts`
for all 17 `ixvm.prim.*` bindings over any `FieldCompatible F` field. -/
theorem KernelPrimIxCKContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContracts s.world :=
  KernelPrimIxCKContracts.ofContracts (KernelPrimContracts.ofCheck fc h)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `KernelPrimIxCKContracts.ofCheck`. -/
theorem KernelPrimIxCKContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContracts s.world :=
  KernelPrimIxCKContracts.ofCheck goldilocks_fieldCompatible h

/-- **Depth-indexed chip-to-`IxCK` contracts (`KernelPrimIxCKContractsN`, `C3b-2`/`H7`)**:
extends `KernelPrimIxCKContracts` with `EvalFnN`-depth input-size bounds for all 4 recursive
`ixvm.prim.str_*` chips (`bytestream_eq`, `bytestream_concat`, `bytestream_len`,
`utf8_last_codepoint`). All 10 `int_*`, 2 `bitvec_*`, and `str_utf8_encode` chips correspond
to O(1) non-recursive `Fir` primitive bodies. -/
structure KernelPrimIxCKContractsN (world : World F) : Prop extends KernelPrimIxCKContracts world where
  primBytesEq_N : ∀ d sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFnN world d "KernelPrim::bytestream_eq" [pa, pb] h r h' →
    r = .field (if Ix.Kernel.primBytesEq sa sb then 1 else 0) ∧ h' = h ∧
      bytesCommonPrefixLen sa sb ≤ d
  primBytesAppend_N : ∀ d sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFnN world d "KernelPrim::bytestream_concat" [pa, pb] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (Ix.Kernel.primBytesAppend sa sb) r ∧ sa.length ≤ d
  primBytesLen_N : ∀ d sa pa h r h', ByteStreamRel h sa pa →
    EvalFnN world d "KernelPrim::bytestream_len" [pa] h r h' →
    r = .field ((Ix.Kernel.primBytesLen sa : Nat) : F) ∧ h' = h ∧ sa.length ≤ d
  primUtf8LastChar_N : ∀ d bs p h r h', ByteStreamRel h bs p →
    EvalFnN world d "KernelPrim::utf8_last_codepoint" [p] h r h' →
    h' = h ∧ (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
        cs.length ≤ d ∧ bs.length ≤ 4 * d) ∧
      r = .field ((Ix.Kernel.primUtf8LastChar bs : Nat) : F)

/-- Construct `KernelPrimIxCKContractsN` directly from `KernelPrimWorld`. -/
theorem KernelPrimIxCKContractsN.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : KernelPrimWorld world) : KernelPrimIxCKContractsN world where
  toKernelPrimIxCKContracts := KernelPrimIxCKContracts.ofContracts (KernelPrimContracts.ofWorld fc w)
  primBytesEq_N := fun d sa sb pa pb h r h' ha hb evN => by
    obtain ⟨rfl, rfl, hpref⟩ := eval_bytestream_eq_N_bound fc w d ha hb evN
    refine ⟨?_, rfl, hpref⟩
    unfold Ix.Kernel.primBytesEq
    rw [Ix.Kernel.uint8ListEq_eq]
    by_cases heq : sa = sb <;> simp [heq]
  primBytesAppend_N := fun d sa sb pa pb h r h' ha hb evN => by
    rw [Ix.Kernel.primBytesAppend_eq]
    exact eval_bytestream_concat_N_bound w d ha hb evN
  primBytesLen_N := fun d sa pa h r h' ha evN => by
    rw [Ix.Kernel.primBytesLen_list]
    exact eval_bytestream_len_N_bound w d ha evN
  primUtf8LastChar_N := fun d bs p h r h' hbs evN => by
    obtain ⟨rfl, cs, hcs, hcsLen, hbsLen, rfl⟩ := eval_utf8_last_codepoint_N_bound fc w hbs evN
    refine ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, ?_⟩
    have hlast : utf8LastCodepoint cs = Ix.Kernel.primUtf8LastChar bs := by
      have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
      have hba : (String.ofList cs).toByteArray.data.toList = bs := by
        rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
      rw [hba, String.toList_ofList] at hs
      rw [hs]
      exact utf8LastCodepoint_eq_getLastD cs
    rw [hlast]

/-- Top-level decidable world check (`checkKernelPrimWorld`) → depth-indexed
`KernelPrimIxCKContractsN` over any `FieldCompatible F` field. -/
theorem KernelPrimIxCKContractsN.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContractsN s.world :=
  KernelPrimIxCKContractsN.ofWorld fc (kernelPrimWorld_of_check fc h)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `KernelPrimIxCKContractsN.ofCheck`. -/
theorem KernelPrimIxCKContractsN.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContractsN s.world :=
  KernelPrimIxCKContractsN.ofCheck goldilocks_fieldCompatible h

/-- Relaxed heap representation of `Ix.Kernel.SignedNat` (`RepIntRaw h a.toInt v`), accepting
arbitrary non-canonical limb representations and unnormalized negative zero `(true, 0)` from
`BTVR` on a 2-field lowered `SignedNat` struct. -/
def RepSignedNatRaw (h : Heap F) (a : Ix.Kernel.SignedNat) (v : SourceValue F) : Prop :=
  RepIntRaw h a.toInt v

theorem repSignedNatRaw_of_parts {h : Heap F} {a : Ix.Kernel.SignedNat} {p : SourceValue F}
    (hmag : RepLimbs h a.mag p) :
    RepSignedNatRaw h a (.tuple [.field (if a.neg then 1 else 0), p]) := by
  refine ⟨if a.neg then 1 else 0, p, a.mag, ?_, rfl, hmag, ?_⟩
  · cases a.neg <;> simp
  · unfold intOfSignMag Ix.Kernel.SignedNat.toInt
    cases a.neg
    · by_cases h0 : a.mag = 0 <;> simp [h0]
    · by_cases h0 : a.mag = 0 <;> simp [h0, one_ne_zero]

/-- **Relaxed-input `IxCK` operational contracts (`KernelPrimIxCKContractsRaw`, `S7-3`/`C3d-1`/`C3d-6`):**
extends `KernelPrimIxCKContractsN` with `RepSignedNatRaw`-input contracts for all 10
`KernelPrim::int_*` chips (matching `BTVR` on lowered 2-field `SignedNat` structs with zero
unproved input-normalization preconditions) and depth-bounded `bytestream_len` + `klimbs_of_field`
soundness (`C3d-5`). -/
structure KernelPrimIxCKContractsRaw (world : World F) : Prop
    extends KernelPrimIxCKContractsN world where
  primIntNeg_raw : ∀ a va h r h', RepSignedNatRaw h a va →
    EvalFn world "KernelPrim::int_neg" [va] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntNeg a) r
  primIntNatAbs_raw : ∀ a va h r h', RepSignedNatRaw h a va →
    EvalFn world "KernelPrim::int_nat_abs" [va] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primIntNatAbs a) r
  primIntAdd_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_add" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntAdd a b) r
  primIntSub_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_sub" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntSub a b) r
  primIntMul_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_mul" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntMul a b) r
  primIntEdiv_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_ediv" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEdiv a b) r
  primIntEmod_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_emod" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEmod a b) r
  primIntBdiv_raw : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBdiv a m) r
  primIntBmod_raw : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bmod" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBmod a m) r
  primIntPow_raw : ∀ a e va pe h r h', RepSignedNatRaw h a va → RepLimbs h e pe →
    EvalFn world "KernelPrim::int_pow" [va, pe] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntPow a e) r
  primBytesLen_klimbs_N : ∀ d sa pa h vLen h1 r h',
    d < natLimit → ByteStreamRel h sa pa →
    EvalFnN world d "KernelPrim::bytestream_len" [pa] h vLen h1 →
    EvalFn world "KernelPrim::klimbs_of_field" [vLen] h1 r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primBytesLen sa) r ∧ sa.length ≤ d

theorem KernelPrimIxCKContractsRaw.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : KernelPrimWorld world) : KernelPrimIxCKContractsRaw world where
  toKernelPrimIxCKContractsN := KernelPrimIxCKContractsN.ofWorld fc w
  primIntNeg_raw := fun a va h r h' ha ev => by
    obtain ⟨ext, hr⟩ := eval_int_neg_raw w ha ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntNeg_toInt]; exact hr⟩
  primIntNatAbs_raw := fun a va h r h' ha ev => by
    rw [Ix.Kernel.primIntNatAbs_eq]
    exact eval_int_nat_abs_raw w ha ev
  primIntAdd_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_add_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntAdd_toInt]; exact hr⟩
  primIntSub_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_sub_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntSub_toInt]; exact hr⟩
  primIntMul_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_mul_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntMul_toInt]; exact hr⟩
  primIntEdiv_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_ediv_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEdiv_toInt]; exact hr⟩
  primIntEmod_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_emod_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEmod_toInt]; exact hr⟩
  primIntBdiv_raw := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := eval_int_bdiv_raw fc w ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBdiv_toInt]; exact hr⟩
  primIntBmod_raw := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := eval_int_bmod_raw fc w ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBmod_toInt]; exact hr⟩
  primIntPow_raw := fun a e va pe h r h' ha he ev => by
    obtain ⟨ext, hr⟩ := eval_int_pow_raw fc w ha he ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntPow_toInt]; exact hr⟩
  primBytesLen_klimbs_N := fun d sa pa h vLen h1 r h' hdLt hsa evLen evKof => by
    obtain ⟨rfl, rfl, hlen⟩ := eval_bytestream_len_N_bound w d hsa evLen
    have hlt : sa.length < natLimit := lt_of_le_of_lt hlen hdLt
    obtain ⟨ext, hrc⟩ :=
      (KernelPrimContracts.ofWorld fc w).klimbs_of_field_nat fc hlt evKof
    rw [Ix.Kernel.primBytesLen_list]
    exact ⟨ext, hrc, hlen⟩

theorem KernelPrimIxCKContractsRaw.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContractsRaw s.world :=
  KernelPrimIxCKContractsRaw.ofWorld fc (kernelPrimWorld_of_check fc h)

end BundledContracts

/-! ## Section 6: Elaboration Smoke Check & Kernel-Checked Axiom Fences -/

/-- Smoke-test helper assembling `UInt8` (templates) + `UInt32` + `UInt64` + `Lists` + `Bytes`
+ `KernelPrim` + a field-typed entry shim and verifying `Aiur.Modules.prepare` succeeds and matches
both `checkKernelPrimBaseFns` and all 62 functions in `checkKernelPrimFunctions`. -/
def smokeCheckKernelPrimElab (_ : Unit) : String :=
  let smokeEntryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "KernelPrimSmoke"
        body := .definitions { program := {
          functions := [{
            name := "roundtrip"
            params := [("x", .field)]
            result := .field
            isInline := false
            body := callE "KernelPrim::klimbs_to_field" [callE "KernelPrim::klimbs_of_field" [vE "x"]]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    (((((Aiur.Library.U8.templates.append Aiur.Library.U32.declarations).append
        Aiur.Library.U64.declarations).append
        Aiur.Library.List.declarations).append
        Aiur.Library.Bytes.declarations).append kernelPrimModule).append smokeEntryMod |>.toField _
  match Aiur.Modules.prepare prog ["KernelPrimSmoke::roundtrip"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !checkU64Functions s then "fail: checkU64Functions"
    else if !checkFnBody s "UInt64::from_fields" ["raw"] u64FromFieldsBody then "fail: UInt64::from_fields"
    else if !checkFnBody s "UInt64::add" ["a", "b"] u64AddBody then "fail: UInt64::add"
    else if !checkFnBody s "UInt64::eq" ["a", "b"] u64EqBody then "fail: UInt64::eq"
    else if !checkFnBody s "UInt32::from_bytes" ["bytes"] TypedWorld.u32FromBytesBody then "fail: UInt32::from_bytes"
    else if !checkFnBody s "UInt32::to_bytes" ["word"] TypedWorld.u32ToBytesBody then "fail: UInt32::to_bytes"
    else if !checkFnBody s "UInt32::compact" ["word"] TypedWorld.u32CompactBody then "fail: UInt32::compact"
    else if !checkFnBody s "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody then "fail: UInt32::from_fields"
    else if !checkFnBody s "UInt32::from_field" ["value"] TypedWorld.u32FromFieldBody then "fail: UInt32::from_field"
    else if !checkFnBody s "UInt32::less_than_fields" ["a", "b"] u32LessThanFieldsBody then "fail: UInt32::less_than_fields"
    else
      match (expectedKernelPrimFns (F := Aiur.Library.U32.Goldilocks.F)).find? fun entry =>
          !(decide (entry.1.toList.head? ≠ some '$') && checkFnBody s entry.1 entry.2.1 entry.2.2) with
      | some bad => s!"fail: kp fn {bad.1}"
      | none =>
        if checkKernelPrimBaseFns s && checkKernelPrimFunctions s then "ok"
        else "fail: aggregate check"

#guard smokeCheckKernelPrimElab () == "ok"

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheck

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheckBN254

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheckBLS12381

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.evalExprN_natToKlimbsExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_natToKlimbsExpr_sound

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContracts.ofCheck

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContractsN.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContractsN.ofCheck

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContractsN.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContractsN.ofCheckGoldilocks

end IxCC.AiurBackend.KernelPrimSpec

import IxCCAiur.BigNatLower
import IxCCAiur.TypedBackward
import IxCCAiur.KernelPrimSpec
import IxCCAiur.KernelPrimWorldCheck

/-! # Zero-TCB Operational Soundness for Arbitrary-Precision `BigNat` Lowering (`IxCCAiur.BigNatProof`)

Proves backward operational soundness directly from `KernelPrimSpec.KernelPrimContracts`
(discharged from `checkKernelPrimWorld` / `KernelPrimLink.checkKernelPrimLinkedWorld`
over Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`) for every construct emitted by
`IxCCAiur.BigNatLower`:

1. **Arbitrary-precision constant lowering (`natToKlimbsExpr`)**: exact equality with
   `KernelPrimSpec.natToKlimbsExpr`, plainness (`Lower.isPlainExpr = true`), and
   `EvalExprN` / `EvalExpr` soundness for ANY `n : Nat` (including `n ≥ 2^56` / `2^64`+).
2. **All coercions (`BigRep.bigNat ↔ Field / UInt8 / UInt16 / UInt32 / UInt64 / Obj`)**:
   exact sound widen/narrow contracts and lossless `Obj::BN` boxing/unboxing (handling
   both `Obj::BN` and `Obj::N`).
3. **All 16 `Lam.Prim` `Nat` primitives on `bigNat`**: exact mathematical `Lam.Prim`
   semantics for arbitrary `a b : Nat` (zero 56-bit overflow cap), including the
   `klimbs_succ` / `klimbs_dec` fast paths.
4. **All 4 O(1) modular `word.{w8,w16,w32,w64}.ofNat` conversions on `bigNat`**:
   exact `n % 2^w` without division via `klimbs_low_u{8,16,32,64}`.
5. **`Nat.zero` / `Nat.succ` `case` (`klimbs_is_zero`) and `proj` (`klimbs_dec`)**.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr natLimit objQName pN pC callE vE matchE qualifyExprF isPlainExpr)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible isU64Val evalExpr_var_inv evalExpr_call1_inv)
open IxCC.AiurBackend.Backward (EvalExprN)
open IxCC.AiurBackend.Blake3Spec (evalExpr_match_inv selectArm_cons_inv)
open IxCC.AiurBackend.TypedWorld (isU32Word)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC KernelPrimContracts
   evalExprN_natToKlimbsExpr_sound evalExpr_natToKlimbsExpr_sound)
open IxCC.AiurBackend.BigNatLower

section Soundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ## 1. Constant Builder Equivalence, Plainness & Arbitrary-Precision Soundness -/

theorem natToLimbs_eq (n : Nat) :
    BigNatLower.natToLimbs n = KernelPrimSpec.natToLimbs n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [BigNatLower.natToLimbs, KernelPrimSpec.natToLimbs_zero]
      rfl
    · rw [BigNatLower.natToLimbs, KernelPrimSpec.natToLimbs_pos h0]
      simp only [h0, ↓reduceIte]
      have hbase : U64.base = 2 ^ 64 := by unfold U64.base; norm_num
      rw [hbase]
      congr 1
      exact ih (n / 2 ^ 64) (by omega)

theorem limbsToKlimbsExpr_eq : ∀ ls : List UInt64,
    BigNatLower.limbsToKlimbsExpr ls = KernelPrimSpec.limbsToKlimbsExpr ls
  | [] => rfl
  | w :: rest => by
    simp only [BigNatLower.limbsToKlimbsExpr, KernelPrimSpec.limbsToKlimbsExpr,
      limbsToKlimbsExpr_eq rest]

theorem natToKlimbsExpr_eq (n : Nat) :
    BigNatLower.natToKlimbsExpr n = KernelPrimSpec.natToKlimbsExpr n := by
  simp only [BigNatLower.natToKlimbsExpr, KernelPrimSpec.natToKlimbsExpr,
    natToLimbs_eq, limbsToKlimbsExpr_eq]

theorem isPlainExpr_natToKlimbsExpr (n : Nat) :
    isPlainExpr (BigNatLower.natToKlimbsExpr n) = true := by
  rw [natToKlimbsExpr_eq]
  exact KernelPrimSpec.isPlainExpr_natToKlimbsExpr n

theorem evalExprN_bigNatLit_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {d : Nat} {locals : Environment F Nat}
    (n : Nat) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (BigNatLower.natToKlimbsExpr n)) h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  rw [natToKlimbsExpr_eq] at ev
  exact evalExprN_natToKlimbsExpr_sound fc c n ev

theorem evalExpr_bigNatLit_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {locals : Environment F Nat}
    (n : Nat) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (BigNatLower.natToKlimbsExpr n)) h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  rw [natToKlimbsExpr_eq] at ev
  exact evalExpr_natToKlimbsExpr_sound fc c n ev

/-! ## 2. Exact Coercion & `Obj::BN` Boxing Soundness -/

theorem eval_bigCoerce_field_to_bigNat (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {n : Nat} (hn : n < natLimit)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_of_field" [.field (n : F)] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨ext, m, hm, heq, hr⟩ := c.klimbs_of_field (.field (n : F)) h r h' ev
  injection heq with hcast
  have hnm : n = m := fc.natCast_inj56 hn hm hcast
  exact ⟨ext, hnm ▸ hr⟩

theorem eval_bigCoerce_u32_to_bigNat {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {w : SourceValue F} (hw : isU32Word n w)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_of_u32" [w] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r :=
  c.klimbs_of_u32 n w h r h' hw ev

theorem eval_bigCoerce_u64_to_bigNat {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {w : SourceValue F} (hw : isU64Val n w)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "KernelPrim::klimbs_of_u64" [w] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r :=
  c.klimbs_of_u64 n w h r h' hw ev

theorem eval_bigCoerce_bigNat_to_field {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_to_field" [p] h r h') :
    Heap.Extends h h' ∧ n < natLimit ∧ r = .field (n : F) :=
  c.klimbs_to_field n p h r h' hp ev

theorem eval_bigCoerce_bigNat_to_u32 {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_to_u32" [p] h r h') :
    Heap.Extends h h' ∧ n < U32.base ∧ isU32Word n r :=
  c.klimbs_to_u32 n p h r h' hp ev

theorem eval_bigCoerce_bigNat_to_u64 {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_to_u64" [p] h r h') :
    Heap.Extends h h' ∧ n < U64.base ∧ isU64Val n r :=
  c.klimbs_to_u64 n p h r h' hp ev

/-- Unboxing `Obj::BN(p)` or `Obj::N(n)` to `RepLimbs` via `bigObjToDataFieldExpr .bigNat`
is exact for arbitrary `n : Nat` (`Obj::BN`) and `< 2^56` naturals (`Obj::N`). -/
theorem eval_bigUnbox_obj_sound (fc : FieldCompatible F) {world : World F}
    (c : KernelPrimContracts world) {locals : Environment F Nat}
    {raw : Expr} {vObj : SourceValue F} {n : Nat} {h hm h' : Heap F} {r : SourceValue F}
    (hObj : (∃ p, vObj = .construct objQName "BN" [p] ∧ RepLimbs hm n p) ∨
            (n < natLimit ∧ vObj = .construct objQName "N" [.field (n : F)]))
    (ev : EvalExpr world [] locals
      (qualifyExprF F (matchE raw
        [(pC "BN" [.bind "v"], vE "v"),
         (pN (.bind "v"), callE "KernelPrim::klimbs_of_field" [vE "v"])])) h r h')
    (hDet : ∀ {v1 h1}, EvalExpr world [] locals (qualifyExprF F raw) h v1 h1 → v1 = vObj ∧ h1 = hm) :
    Heap.Extends hm h' ∧ RepLimbs h' n r := by
  have hQualObj : Lower.qualifyName Lower.objName = objQName := by decide
  have hQualKof : Lower.qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := by
    decide
  have hObjNm : constructorName [] (.named objQName []) = objQName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hEv : EvalExpr world [] locals
      (.matchValue (qualifyExprF F raw)
        [(.construct (.named objQName []) "BN" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "N" [.bind "v"],
           .call "KernelPrim::klimbs_of_field" (some []) [.var "v"])]) h r h' := by
    simpa [matchE, pC, pN, vE, callE, Lower.objTy, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      hQualObj, hQualKof] using ev
  obtain ⟨vs, hs, bs, body, evS, hsel, evB⟩ := evalExpr_match_inv hEv
  obtain ⟨rfl, rfl⟩ := hDet evS
  rcases hObj with ⟨p, rfl, hp⟩ | ⟨hn, rfl⟩
  · rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
    · simp [World.matchPattern, matchPatternWith, hObjNm,
        matchListWith, bind, Except.bind, pure, Except.pure] at hm1
      subst hm1
      obtain ⟨hlu, hheq⟩ := evalExpr_var_inv evB
      rw [hheq]
      simp at hlu
      subst hlu
      exact ⟨Heap.Extends.refl _, hp⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hObjNm,
        matchListWith, bind, Except.bind, pure, Except.pure] at hno1
  · rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hrest1⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hObjNm, pure, Except.pure] at hm1
    · rcases selectArm_cons_inv hrest1 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
      · simp [World.matchPattern, matchPatternWith, hObjNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm2
        subst hm2
        obtain ⟨vx, hmid, evArg, evCal⟩ := evalExpr_call1_inv evB
        obtain ⟨hlu, hheq⟩ := evalExpr_var_inv evArg
        rw [hheq] at evCal
        simp at hlu
        subst hlu
        obtain ⟨ext, hrc⟩ := eval_bigCoerce_field_to_bigNat fc c hn evCal
        exact ⟨ext, hrc.toRepLimbs⟩
      · exfalso
        simp [World.matchPattern, matchPatternWith, hObjNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-! ## 3. All 16 `Lam.Prim` `Nat` Operations on `BigNat` (Zero 56-bit Overflow Cap) -/

/-- Mathematical semantics of the 13 arithmetic `Nat` primitives on arbitrary `a b : Nat`. -/
def bigNatArithSem : IxCC.Lam.Prim → Nat → Nat → Option Nat
  | .natPred, a, _ => some (a - 1)
  | .natAdd, a, b => some (a + b)
  | .natSub, a, b => some (a - b)
  | .natMul, a, b => some (a * b)
  | .natDiv, a, b => some (a / b)
  | .natMod, a, b => some (a % b)
  | .natPow, a, b => some (a ^ b)
  | .natGcd, a, b => some (Nat.gcd a b)
  | .natLand, a, b => some (Nat.land a b)
  | .natLor, a, b => some (Nat.lor a b)
  | .natXor, a, b => some (Nat.xor a b)
  | .natShl, a, b => some (Nat.shiftLeft a b)
  | .natShr, a, b => some (Nat.shiftRight a b)
  | _, _, _ => none

/-- Qualified `KernelPrim` chip name for each binary arithmetic `Nat` primitive. -/
def bigNatBinChip : IxCC.Lam.Prim → Option String
  | .natAdd => some "KernelPrim::klimbs_add"
  | .natSub => some "KernelPrim::klimbs_sub"
  | .natMul => some "KernelPrim::klimbs_mul"
  | .natDiv => some "KernelPrim::klimbs_div"
  | .natMod => some "KernelPrim::klimbs_mod"
  | .natPow => some "KernelPrim::klimbs_pow"
  | .natGcd => some "KernelPrim::klimbs_gcd"
  | .natLand => some "KernelPrim::klimbs_land"
  | .natLor => some "KernelPrim::klimbs_lor"
  | .natXor => some "KernelPrim::klimbs_xor"
  | .natShl => some "KernelPrim::klimbs_shl"
  | .natShr => some "KernelPrim::klimbs_shr"
  | _ => none

/-- **Unified Binary Arithmetic Soundness**: every binary `Nat` primitive lowered to
`KernelPrim::klimbs_*` computes exact arbitrary-precision `Nat` arithmetic with monotonic
heap extension and zero 56-bit cap. -/
theorem eval_bigNatBinArith_sound {world : World F}
    (c : KernelPrimContracts world) {op : IxCC.Lam.Prim} {chipName : String}
    (hChip : bigNatBinChip op = some chipName)
    {a b : Nat} {pa pb : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world chipName [pa, pb] h r h') :
    ∃ res, bigNatArithSem op a b = some res ∧ Heap.Extends h h' ∧ RepLimbs h' res r := by
  cases op with
  | natAdd =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_add a b pa pb h r h' ha hb ev
    exact ⟨a + b, rfl, ext, hr⟩
  | natSub =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_sub a b pa pb h r h' ha hb ev
    exact ⟨a - b, rfl, ext, hr.toRepLimbs⟩
  | natMul =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_mul a b pa pb h r h' ha hb ev
    exact ⟨a * b, rfl, ext, hr⟩
  | natDiv =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_div a b pa pb h r h' ha hb ev
    exact ⟨a / b, rfl, ext, hr.toRepLimbs⟩
  | natMod =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_mod a b pa pb h r h' ha hb ev
    exact ⟨a % b, rfl, ext, hr.toRepLimbs⟩
  | natPow =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_pow a b pa pb h r h' ha hb ev
    exact ⟨a ^ b, rfl, ext, hr⟩
  | natGcd =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_gcd a b pa pb h r h' ha hb ev
    exact ⟨Nat.gcd a b, rfl, ext, hr⟩
  | natLand =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_land a b pa pb h r h' ha hb ev
    exact ⟨Nat.land a b, rfl, ext, hr⟩
  | natLor =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_lor a b pa pb h r h' ha hb ev
    exact ⟨Nat.lor a b, rfl, ext, hr⟩
  | natXor =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_xor a b pa pb h r h' ha hb ev
    exact ⟨Nat.xor a b, rfl, ext, hr⟩
  | natShl =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_shl a b pa pb h r h' ha hb ev
    exact ⟨Nat.shiftLeft a b, rfl, ext, hr⟩
  | natShr =>
    simp only [bigNatBinChip, Option.some.injEq] at hChip; subst hChip
    obtain ⟨ext, hr⟩ := c.nat_shr a b pa pb h r h' ha hb ev
    exact ⟨Nat.shiftRight a b, rfl, ext, hr.toRepLimbs⟩
  | _ => simp [bigNatBinChip] at hChip

/-- Unary `natPred` / `a - 1` (`klimbs_dec`) and `a + 1` (`klimbs_succ`) soundness. -/
theorem eval_bigNatPred_sound {world : World F}
    (c : KernelPrimContracts world) {a : Nat} {pa : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (ha : RepLimbs h a pa)
    (ev : EvalFn world "KernelPrim::klimbs_dec" [pa] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (a - 1) r := by
  obtain ⟨ext, hr⟩ := c.nat_pred a pa h r h' ha ev
  exact ⟨ext, hr.toRepLimbs⟩

theorem eval_bigNatSucc_sound {world : World F}
    (c : KernelPrimContracts world) {a : Nat} {pa : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (ha : RepLimbs h a pa)
    (ev : EvalFn world "KernelPrim::klimbs_succ" [pa] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (a + 1) r :=
  c.nat_succ a pa h r h' ha ev

/-- **Unified Comparison Soundness (`natBeq`, `natBle`, `natBlt`)** on arbitrary `a b : Nat`. -/
theorem eval_bigNatCmp_sound {world : World F}
    (c : KernelPrimContracts world) {op : IxCC.Lam.Prim}
    {a b : Nat} {pa pb : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb) :
    (op = .natBeq → EvalFn world "KernelPrim::klimbs_beq" [pa, pb] h r h' →
      Heap.Extends h h' ∧ r = .field (if a = b then 1 else 0)) ∧
    (op = .natBle → EvalFn world "KernelPrim::klimbs_le" [pa, pb] h r h' →
      Heap.Extends h h' ∧ r = .field (if a ≤ b then 1 else 0)) ∧
    (op = .natBlt → EvalFn world "KernelPrim::klimbs_lt" [pa, pb] h r h' →
      Heap.Extends h h' ∧ r = .field (if a < b then 1 else 0)) :=
  ⟨fun _ ev => c.nat_beq a b pa pb h r h' ha hb ev,
   fun _ ev => c.nat_ble a b pa pb h r h' ha hb ev,
   fun _ ev => c.nat_blt a b pa pb h r h' ha hb ev⟩

/-! ## 4. O(1) Modular `word.{w8,w16,w32,w64}.ofNat` on `BigNat` -/

theorem eval_bigNat_wordOfNat_w8_sound {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_low_u8" [p] h r h') :
    h' = h ∧ r = .field ((n % 256 : Nat) : F) :=
  c.klimbs_low_u8 n p h r h' hp ev

theorem eval_bigNat_wordOfNat_w16_sound {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_low_u16" [p] h r h') :
    h' = h ∧ r = .field ((n % 65536 : Nat) : F) :=
  c.klimbs_low_u16 n p h r h' hp ev

theorem eval_bigNat_wordOfNat_w32_sound {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_low_u32" [p] h r h') :
    h' = h ∧ isU32Word (n % U32.base) r :=
  c.klimbs_low_u32 n p h r h' hp ev

theorem eval_bigNat_wordOfNat_w64_sound {world : World F}
    (c : KernelPrimContracts world) {n : Nat} {p : SourceValue F}
    {h h' : Heap F} {r : SourceValue F} (hp : RepLimbs h n p)
    (ev : EvalFn world "KernelPrim::klimbs_low_u64" [p] h r h') :
    h' = h ∧ isU64Val (n % U64.base) r :=
  c.klimbs_low_u64 n p h r h' hp ev

/-! ## 5. `Nat.zero` / `Nat.succ` `case` & `proj` Soundness on `BigNat` -/

/-- Exact soundness of `tCaseBigE` on `.bigNat`:
`match KernelPrim::klimbs_is_zero(nx) { 0 => sBody, _ => zBody }` evaluates `zBody`
when `n = 0` and `sBody` when `n > 0`. -/
theorem eval_bigNat_case_sound {world : World F}
    (c : KernelPrimContracts world) {locals : Environment F Nat}
    {nx : String} {n : Nat} {p : SourceValue F} {zBody sBody : Expr}
    {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == nx) = some (nx, p)) (hp : RepLimbs h n p)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE nx])
        [(.literal 0, sBody), (.wildcard, zBody)])) h r h') :
    (n = 0 ∧ EvalExpr world [] locals (qualifyExprF F zBody) h r h') ∨
    (n ≠ 0 ∧ EvalExpr world [] locals (qualifyExprF F sBody) h r h') := by
  have hQualKiz : Lower.qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := by
    decide
  have hEv : EvalExpr world [] locals
      (.matchValue (.call "KernelPrim::klimbs_is_zero" (some []) [.var nx])
        [(.literal (0 : F), qualifyExprF F sBody),
         (.wildcard, qualifyExprF F zBody)]) h r h' := by
    simpa [matchE, callE, vE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      hQualKiz] using ev
  obtain ⟨vs, hs, bs, body, evS, hsel, evB⟩ := evalExpr_match_inv hEv
  obtain ⟨vx, hmid, evVar, evCal⟩ := evalExpr_call1_inv evS
  obtain ⟨hlu, hheq⟩ := evalExpr_var_inv evVar
  rw [hheq] at evCal
  rw [hlook, Option.some.injEq, Prod.mk.injEq] at hlu
  obtain ⟨_, rfl⟩ := hlu
  obtain ⟨rfl, rfl⟩ := c.nat_is_zero n p h vs hs hp evCal
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte] at hsel
    rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hrest1⟩
    · exfalso
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        pure, Except.pure] at hm1
      split at hm1
      · next heq => exact one_ne_zero heq.symm
      · simp at hm1
    · rcases selectArm_cons_inv hrest1 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hm2
        subst hm2
        exact Or.inl ⟨hn, evB⟩
      · exfalso
        simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hno2
  · simp only [hn, ↓reduceIte] at hsel
    rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
    · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm1
      subst hm1
      exact Or.inr ⟨hn, evB⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        pure, Except.pure] at hno1

/-- `checkKernelPrimLinkedWorld` directly yields `KernelPrimContracts` for any
program referencing `KernelPrim::*` over Goldilocks, BN254 `Fr`, or BLS12-381 `Fr`. -/
theorem contracts_of_checkKernelPrimLinkedWorld (fc : FieldCompatible F)
    {s : Generic.Source F} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (hw : KernelPrimLink.checkKernelPrimLinkedWorld s lp aliasSpec? = true)
    (hu : KernelPrimLink.usesKernelPrimLibrary lp.program.functions = true) :
    KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck fc ((KernelPrimLink.checkKernelPrimLinkedWorld_sound hw).2 hu)

/-- Bundled end-to-end operational soundness of `BigNatLower` discharged directly
from `KernelPrimLink.checkKernelPrimLinkedWorld` over any `FieldCompatible F`. -/
theorem bigNatLower_sound_of_check (fc : FieldCompatible F)
    {s : Generic.Source F} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (hw : KernelPrimLink.checkKernelPrimLinkedWorld s lp aliasSpec? = true)
    (hu : KernelPrimLink.usesKernelPrimLibrary lp.program.functions = true) :
    (∀ (n : Nat) {d : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      EvalExprN s.world d [] locals (qualifyExprF F (BigNatLower.natToKlimbsExpr n)) h r h' →
      Heap.Extends h h' ∧ RepLimbsC h' n r) ∧
    (∀ {op : IxCC.Lam.Prim} {chipName : String}, bigNatBinChip op = some chipName →
      ∀ {a b : Nat} {pa pb : SourceValue F} {h h' : Heap F} {r : SourceValue F},
      RepLimbs h a pa → RepLimbs h b pb →
      EvalFn s.world chipName [pa, pb] h r h' →
      ∃ res, bigNatArithSem op a b = some res ∧ Heap.Extends h h' ∧ RepLimbs h' res r) ∧
    (∀ {locals : Environment F Nat} {nx : String} {n : Nat} {p : SourceValue F}
      {zBody sBody : Expr} {h h' : Heap F} {r : SourceValue F},
      locals.find? (·.1 == nx) = some (nx, p) → RepLimbs h n p →
      EvalExpr s.world [] locals
        (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE nx])
          [(.literal 0, sBody), (.wildcard, zBody)])) h r h' →
      (n = 0 ∧ EvalExpr s.world [] locals (qualifyExprF F zBody) h r h') ∨
      (n ≠ 0 ∧ EvalExpr s.world [] locals (qualifyExprF F sBody) h r h')) := by
  have c := contracts_of_checkKernelPrimLinkedWorld fc hw hu
  exact ⟨fun n _ _ _ _ _ ev => evalExprN_bigNatLit_sound fc c n ev,
         fun hChip _ _ _ _ _ _ _ ha hb ev => eval_bigNatBinArith_sound c hChip ha hb ev,
         fun hlook hp ev => eval_bigNat_case_sound c hlook hp ev⟩

/-! ### Pointer-Boxed `&D<d>` and `LoadedMap` Single-Load Soundness for `BigNatLower` -/

omit [Field F] [DecidableEq F] in
theorem preloadBigProj?_some {cx : BigCx} {vm : BVarMap} {loaded : TypedLower.LoadedMap}
    {x : IxCC.Fir.Var} {r : IxCC.Fir.Rhs} {k : IxCC.Fir.Code}
    {z : IxCC.Fir.Var} {nzNm : String} {d : Nat}
    (h : preloadBigProj? cx vm loaded x r k = some (z, nzNm, d)) :
    vm.lookup z = some (nzNm, .base (.data d)) ∧ cx.isPtrData d = true := by
  unfold preloadBigProj? at h
  cases r with
  | arg _ | ctor _ _ | prim _ _ | call _ _ => simp at h
  | proj z0 _ _ =>
    simp only at h
    split at h
    · cases hlook : vm.lookup z0 with
      | none => simp [hlook] at h
      | some nr =>
        rcases nr with ⟨nm, rep⟩
        cases rep with
        | bigNat => simp [hlook] at h
        | base br =>
          cases br with
          | data d0 =>
            simp only [hlook] at h
            split at h
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true] at hcond
              exact ⟨hlook, hcond.1⟩
            · cases h
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj => simp [hlook] at h
    · cases h

/-- Storing an unboxed `D<d>` constructor node produces a valid `&D<d>` pointer-boxed
`TypedBackward.TVR.dataPtrVal` value on the extended heap. -/
theorem eval_bigData_store_sound {world : World F} {dDepth : Nat}
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {feat : TypedRep.Features}
    {locals : Environment F Nat} {e : Expr} {d : Nat} {v : IxCC.Fir.Val}
    {h h' : Heap F} {r : SourceValue F}
    (hptr : TypedRep.dataIsPtr P cert feat d = true)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (.store e)) h r h')
    (he : ∀ node hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h node hm →
      Heap.Extends h hm ∧ TypedBackward.TVRDataNode P cert feat hm d v node) :
    Heap.Extends h h' ∧ TypedBackward.TVR P cert feat h' (.data d) v r := by
  simp only [qualifyExprF, Lower.qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨node, hm, evNode, rfl, rfl⟩ := Backward.evalExprN_store_inv ev
  obtain ⟨ext1, hnd⟩ := he node hm evNode
  obtain ⟨D, c, fl, idx, entry, fs, ws, hD, hc, hget, hkey, har, hfl, hfs, rfl, rfl⟩ := hnd
  have extSt : Heap.Extends hm (hm ++ [.construct (TypedRep.dataQName d) (Lower.ctorNameOf idx c.key) ws]) :=
    Heap.Extends.append_right hm _
  have hat : (hm ++ [.construct (TypedRep.dataQName d) (Lower.ctorNameOf idx c.key) ws])[hm.length]? =
      some (.construct (TypedRep.dataQName d) (Lower.ctorNameOf idx c.key) ws) := by simp
  have hty : (Value.construct (TypedRep.dataQName d) (Lower.ctorNameOf idx c.key) ws).type =
      .enum (TypedRep.dataQName d) := by simp only [Value.type]
  rw [hty]
  exact ⟨ext1.trans extSt, .dataPtrVal hptr hat hD hc hget hkey har hfl (hfs.extend extSt)⟩

/-- Dereferencing a pointer-boxed `&D<d>` local via `.load (vE nx)` leaves the heap unchanged
and yields the unboxed `D<d>` node (`TVRDataNode`). -/
theorem eval_bigData_load_sound {world : World F} {dDepth : Nat}
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {feat : TypedRep.Features}
    {locals : Environment F Nat} {nx : String} {d : Nat} {v : IxCC.Fir.Val}
    {p node : SourceValue F} {h h' : Heap F}
    (hptr : TypedRep.dataIsPtr P cert feat d = true)
    (hloc : locals.find? (·.1 == nx) = some (nx, p))
    (htvr : TypedBackward.TVR P cert feat h (.data d) v p)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (.load (vE nx))) h node h') :
    h' = h ∧ TypedBackward.TVRDataNode P cert feat h d v node := by
  simp only [vE, qualifyExprF, Lower.qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vp, evV, hload⟩ := Backward.evalExprN_load_inv ev
  obtain ⟨hl', rfl⟩ := Backward.evalExprN_var_inv evV
  rw [hloc, Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨_, rfl⟩ := hl'
  obtain ⟨addr, nd0, rfl, hat, hnd0⟩ := TypedBackward.TVR_data_ptr_inv hptr htvr
  have htyEq : nd0.type = .enum (TypedRep.dataQName d) := by
    rcases hnd0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [Value.type]
  simp [loadValue, hat, htyEq] at hload
  subst hload
  exact ⟨rfl, hnd0⟩

/-- Single-load hoisting soundness for `BigNatLower`: binding `let vx = *nx in body`
evaluates `body` at the exact same heap `h` with `vx` bound to the unboxed `TVRDataNode`. -/
theorem eval_bigData_preload_let_sound {world : World F} {dDepth : Nat}
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {feat : TypedRep.Features}
    {locals : Environment F Nat} {nx vx : String} {body : Expr} {d : Nat} {v : IxCC.Fir.Val}
    {p r : SourceValue F} {h h' : Heap F}
    (hptr : TypedRep.dataIsPtr P cert feat d = true)
    (hloc : locals.find? (·.1 == nx) = some (nx, p))
    (htvr : TypedBackward.TVR P cert feat h (.data d) v p)
    (ev : EvalExprN world dDepth [] locals
      (qualifyExprF F (Lower.letE vx (.load (vE nx)) body)) h r h') :
    ∃ node,
      TypedBackward.TVRDataNode P cert feat h d v node ∧
      EvalExprN world dDepth [] ((vx, node) :: locals) (qualifyExprF F body) h r h' := by
  simp only [Lower.letE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
  obtain ⟨node, hm, evLoad, evBody⟩ := Backward.evalExprN_let_bind_inv ev
  obtain ⟨rfl, hnd⟩ := eval_bigData_load_sound hptr hloc htvr
    (by simpa only [qualifyExprF, Lower.qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
  exact ⟨node, hnd, evBody⟩

/-- Combined end-to-end operational soundness of `BigNatLower` including `&D<d>` pointer-boxing
and `LoadedMap` single-load hoisting, discharged directly from `checkKernelPrimLinkedWorld`. -/
theorem bigNatLower_ptrData_sound_of_check (fc : FieldCompatible F)
    {s : Generic.Source F} {lp : TypedLower.LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (hw : KernelPrimLink.checkKernelPrimLinkedWorld s lp aliasSpec? = true)
    (hu : KernelPrimLink.usesKernelPrimLibrary lp.program.functions = true) :
    (∀ (n : Nat) {d : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      EvalExprN s.world d [] locals (qualifyExprF F (BigNatLower.natToKlimbsExpr n)) h r h' →
      Heap.Extends h h' ∧ RepLimbsC h' n r) ∧
    (∀ {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {feat : TypedRep.Features}
      {dDepth : Nat} {locals : Environment F Nat} {e : Expr} {d : Nat} {v : IxCC.Fir.Val}
      {h h' : Heap F} {r : SourceValue F},
      TypedRep.dataIsPtr P cert feat d = true →
      EvalExprN s.world dDepth [] locals (qualifyExprF F (.store e)) h r h' →
      (∀ node hm, EvalExprN s.world dDepth [] locals (qualifyExprF F e) h node hm →
        Heap.Extends h hm ∧ TypedBackward.TVRDataNode P cert feat hm d v node) →
      Heap.Extends h h' ∧ TypedBackward.TVR P cert feat h' (.data d) v r) ∧
    (∀ {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {feat : TypedRep.Features}
      {dDepth : Nat} {locals : Environment F Nat} {nx vx : String} {body : Expr} {d : Nat}
      {v : IxCC.Fir.Val} {p r : SourceValue F} {h h' : Heap F},
      TypedRep.dataIsPtr P cert feat d = true →
      locals.find? (·.1 == nx) = some (nx, p) →
      TypedBackward.TVR P cert feat h (.data d) v p →
      EvalExprN s.world dDepth [] locals
        (qualifyExprF F (Lower.letE vx (.load (vE nx)) body)) h r h' →
      ∃ node,
        TypedBackward.TVRDataNode P cert feat h d v node ∧
        EvalExprN s.world dDepth [] ((vx, node) :: locals) (qualifyExprF F body) h r h') :=
  ⟨(bigNatLower_sound_of_check fc hw hu).1,
   fun hptr ev he => eval_bigData_store_sound hptr ev he,
   fun hptr hloc htvr ev => eval_bigData_preload_let_sound hptr hloc htvr ev⟩

/-! ### Heap-Equality Injectivity on `BigNat` Limbs & `ptrEq` Fast-Path Soundness -/

omit [DecidableEq F] in
/-- `HeapValueEq` on `RepU64` values implies exact `UInt64` equality. -/
theorem repU64_heapValueEq_inj (fc : FieldCompatible F) {h : Heap F}
    {w₁ w₂ : UInt64} {v₁ v₂ : SourceValue F}
    (h1 : RepU64 h w₁ v₁) (h2 : RepU64 h w₂ v₂) (heq : HeapValueEq h v₁ v₂) :
    w₁ = w₂ := by
  have hw1 := (KernelPrimSpec.repU64_iff_isU64Val h w₁ v₁).mp h1
  have hw2 := (KernelPrimSpec.repU64_iff_isU64Val h w₂ v₂).mp h2
  exact UInt64.toNat_inj.mp (TypedBackward.isU64Val_heapValueEq_unique fc hw1 hw2 heq)

omit [DecidableEq F] in
/-- `HeapValueEq` on heap-allocated `Lists::List<UInt64::U64>` pointers implies
exact limb-list equality. -/
theorem lrep_heapValueEq_inj (fc : FieldCompatible F) {h : Heap F} :
    ∀ {ls₁ ls₂ : List UInt64} {p₁ p₂ : SourceValue F},
      KernelPrimSpec.LRep h ls₁ p₁ → KernelPrimSpec.LRep h ls₂ p₂ →
      HeapValueEq h p₁ p₂ → ls₁ = ls₂
  | _, _, _, _, .nil _, .nil _, _ => rfl
  | _, _, _, _, .nil cell1, .cons cell2 _ _, heq => by
    have hnd := (TypedBackward.heapValueEq_ptr_inv heq cell1 cell2).2
    obtain ⟨_, hc, _⟩ := TypedBackward.heapValueEq_construct_inv hnd
    exact absurd hc (by decide)
  | _, _, _, _, .cons cell1 _ _, .nil cell2, heq => by
    have hnd := (TypedBackward.heapValueEq_ptr_inv heq cell1 cell2).2
    obtain ⟨_, hc, _⟩ := TypedBackward.heapValueEq_construct_inv hnd
    exact absurd hc (by decide)
  | _, _, _, _, .cons cell1 hd1 tl1, .cons cell2 hd2 tl2, heq => by
    have hnd := (TypedBackward.heapValueEq_ptr_inv heq cell1 cell2).2
    obtain ⟨_, _, hfor⟩ := TypedBackward.heapValueEq_construct_inv hnd
    cases hfor with
    | cons hhd hrest =>
      cases hrest with
      | cons htl hnil =>
        cases hnil
        rw [repU64_heapValueEq_inj fc hd1 hd2 hhd,
          lrep_heapValueEq_inj fc tl1 tl2 htl]

omit [DecidableEq F] in
/-- `HeapValueEq` on multi-limb `BigNat` pointers (`RepLimbs`) implies exact
mathematical `Nat` equality. -/
theorem RepLimbs_heapValueEq_inj (fc : FieldCompatible F) {h : Heap F}
    {n₁ n₂ : Nat} {p₁ p₂ : SourceValue F}
    (h1 : RepLimbs h n₁ p₁) (h2 : RepLimbs h n₂ p₂) (heq : HeapValueEq h p₁ p₂) :
    n₁ = n₂ := by
  obtain ⟨ls₁, hl₁, rfl⟩ := h1
  obtain ⟨ls₂, hl₂, rfl⟩ := h2
  rw [lrep_heapValueEq_inj fc hl₁ hl₂ heq]

omit [DecidableEq F] in
/-- `HeapValueEq` on canonical multi-limb `BigNat` pointers (`RepLimbsC`) implies
exact mathematical `Nat` equality. -/
theorem RepLimbsC_heapValueEq_inj (fc : FieldCompatible F) {h : Heap F}
    {n₁ n₂ : Nat} {p₁ p₂ : SourceValue F}
    (h1 : RepLimbsC h n₁ p₁) (h2 : RepLimbsC h n₂ p₂) (heq : HeapValueEq h p₁ p₂) :
    n₁ = n₂ :=
  RepLimbs_heapValueEq_inj fc h1.toRepLimbs h2.toRepLimbs heq

/-- **Operational Soundness of `BigNatLower`'s `ptrEq` Fast-Path Wrapper**:
for any value relation `R` injective up to `HeapValueEq` (covering both standard
`TVR` and `BigNat`-upgraded `DataDecl`s backed by `RepLimbs_heapValueEq_inj`),
evaluating `TypedLower.ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1` either
short-circuits soundly via `PtrEqReflect.evalCall_refl_of_checkReflEq` or delegates
to `slowFunName w.fid` at strictly smaller call depth `d'' < d`. -/
theorem eval_bigPtrEq_wrapper_sound
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {feat : TypedRep.Features}
    {world : World F} {d : Nat}
    {cands : List PtrEqReflect.PtrEqCand} {w : PtrEqReflect.PtrEqWrapSpec}
    {pfxNames : List String} {p0 p1 : String}
    {R : Heap F → IxCC.Fir.Val → SourceValue F → Prop}
    {pfxVs : List IxCC.Fir.Val} {v1 v2 : IxCC.Fir.Val}
    {pfxWs : List (SourceValue F)} {w1 w2 r : SourceValue F} {h h' : Heap F}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgram P cert cands = true)
    (hwrap : PtrEqReflect.checkWrapSpec P cert feat cands w = true)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (hR1 : R h v1 w1) (hR2 : R h v2 w2)
    (hInj : ∀ {u1 u2 a1 a2}, R h u1 a1 → R h u2 a2 → HeapValueEq h a1 a2 →
      PtrEqReflect.FirValKeyEq u1 u2)
    (hvsOk : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (ev : EvalExprN world d [] ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]))
      (qualifyExprF F (TypedLower.ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)) h r h') :
    (h' = h ∧ ∃ k v, IxCC.Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v ∧
      TypedBackward.TVR P cert feat h' (.enum w.retEnumId) v r) ∨
    (∃ d'', d'' < d ∧
      Backward.EvalFnN world d'' (Lower.qualified (PtrEqReflect.slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h') := by
  unfold TypedLower.ptrEqWrapperBody at ev
  obtain ⟨_, hmid, evPtr, hArm⟩ := TypedBackward.evalExprN_match_lit_wild_inv ev
  simp only [qualifyExprF, Lower.qualifyExpr, vE, Aiur.Generic.Expr.map, List.map] at evPtr
  obtain ⟨_, _, _, hm, equal, evL, evR, _, _, rfl, hsound⟩ := Backward.evalExprN_ptrEq_inv evPtr
  obtain ⟨hloc1, hhm⟩ := Backward.evalExprN_var_inv evL
  subst hm
  obtain ⟨hloc2, hhmid⟩ := Backward.evalExprN_var_inv evR
  subst hmid
  have hzipEq : (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]) =
      pfxNames.zip pfxWs ++ [(p0, w1), (p1, w2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2])).find? (·.1 == p0) = some (p0, w1) :=
    TypedBackward.find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2])).find? (·.1 == p1) = some (p1, w2) :=
    TypedBackward.find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  rw [hfind0, Option.some.injEq, Prod.mk.injEq] at hloc1
  obtain ⟨_, hw1Eq⟩ := hloc1
  rw [hfind1, Option.some.injEq, Prod.mk.injEq] at hloc2
  obtain ⟨_, hw2Eq⟩ := hloc2
  rcases hArm with ⟨hv1, evArm1⟩ | ⟨_, evArm2⟩
  · left
    have heqTrue : equal = true := by
      cases equal with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.field.injEq, Nat.cast_one] at hv1
        exact absurd hv1 (zero_ne_one (α := F))
    have hveq : HeapValueEq h w1 w2 := by rw [hw1Eq, hw2Eq]; exact hsound heqTrue
    have hkeq : PtrEqReflect.FirValKeyEq v1 v2 := hInj hR1 hR2 hveq
    unfold PtrEqReflect.checkWrapSpec at hwrap
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwrap
    obtain ⟨⟨⟨⟨⟨cand, hcandMem, ⟨hcandFid, hcandTc⟩, hcandPfx⟩, _⟩, _⟩, henumCheck⟩, hctorCheck⟩ := hwrap
    cases henum : cert.enum? w.retEnumId with
    | none => simp [henum] at henumCheck
    | some ks =>
      simp only [henum, List.contains_iff_mem] at henumCheck
      cases hatIdx : P.ctors[w.trueIdx]? with
      | none => simp [hatIdx] at hctorCheck
      | some entry =>
        simp only [hatIdx, Bool.and_eq_true, beq_iff_eq] at hctorCheck
        obtain ⟨⟨hentryKey, hentryAr⟩, hnmEq⟩ := hctorCheck
        have hvsOk' : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
          hcandFid.symm ▸ hvsOk
        obtain ⟨k, ci, hcall, hkci⟩ :=
          PtrEqReflect.evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hcandPfx.symm) hvsOk' hkeq
        simp only [qualifyExprF, Lower.qualifyExpr, TypedBackward.qualifyName_enumName,
          Option.map_some, List.map_nil, Aiur.Generic.Expr.map] at evArm1
        obtain ⟨_, evArgs, rfl⟩ := Backward.evalExprN_construct_inv evArm1
        cases evArgs
        refine ⟨rfl, k, .ctor ci [], hcandFid ▸ hcall, ?_⟩
        have hciKey : ci.key = w.trueCtor := hkci.trans hcandTc
        rw [hnmEq, ← hciKey]
        exact .enumVal henum (hciKey.symm ▸ henumCheck) hatIdx (hentryKey.trans hciKey.symm) hentryAr
  · right
    simp only [callE, qualifyExprF, Lower.qualifyExpr, TypedBackward.qualifyName_slowFunName,
      Option.map_some, Aiur.Generic.Expr.map, TypedBackward.map_qualifyExprF_vE] at evArm2
    obtain ⟨d'', _, _, hd'', evArgs, evSlow⟩ := Backward.evalExprN_call_inv evArm2
    have hallLen : (pfxNames ++ [p0, p1]).length = (pfxWs ++ [w1, w2]).length := by
      simp [hpfxWLen]
    obtain ⟨rfl, rfl⟩ := TypedBackward.evalArgsN_map_var hallLen
      (fun p hp => TypedBackward.find?_zip_of_nodup hpnsNd hp) evArgs
    exact ⟨d'', hd'', evSlow⟩

/-! ### Whole-Program Fast-Path Soundness of `lowerProgramWithBigNat`

`lowerProgramWithBigNat` first infers a `BigNatPlan`; when the inferred plan is empty it
returns exactly `TypedLower.lowerProgram P cert sched` paired with `BigNatPlan.empty`.
The lemmas below make that fast path explicit and lift `TypedBackward.typed_entry_backward_sound`
to whole programs lowered by `lowerProgramWithBigNat` whose recorded plan is empty.

Scope: only the fast path (`plan.isEmpty = true`) is covered. The slow path (a non-empty
plan, i.e. `KernelPrim::Limbs` slots in `tFunBigE`/`tCodeBigE`/`tRhsBigE`) has no whole-program
backward theorem yet; the per-construct lemmas above cover its building blocks only. -/

variable {fieldLower : Bool} {profileRows : Std.HashMap String Nat}

/-- On the fast path (empty inferred `BigNatPlan`), `lowerProgramWithBigNat` is exactly
`TypedLower.lowerProgram` paired with `BigNatPlan.empty` (under any PGO `profileRows`). -/
theorem lowerProgramWithBigNat_of_inferredEmpty {P : IxCC.Fir.Program}
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    (hEmpty : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower).isEmpty = true) :
    lowerProgramWithBigNat P cert sched fieldLower profileRows =
      (TypedLower.lowerProgram P cert sched profileRows).map (fun lp => (lp, BigNatPlan.empty)) := by
  unfold lowerProgramWithBigNat
  simp only [hEmpty, ↓reduceIte]
  cases TypedLower.lowerProgram P cert sched profileRows <;> rfl

/-- Any successful `lowerProgramWithBigNat` run whose *inferred* plan is empty yields
`TypedLower.lowerProgram P cert sched = .ok lp`. -/
theorem lowerProgramWithBigNat_lowered_of_inferredEmpty {P : IxCC.Fir.Program}
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hEmpty : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower).isEmpty = true) :
    TypedLower.lowerProgram P cert sched profileRows = .ok lp := by
  rw [lowerProgramWithBigNat_of_inferredEmpty hEmpty] at hBig
  cases hL : TypedLower.lowerProgram P cert sched profileRows with
  | error e => rw [hL] at hBig; cases hBig
  | ok lp' =>
    rw [hL] at hBig
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hBig
    rw [hBig.1]

/-- **Whole-program fast-path backward soundness of `lowerProgramWithBigNat`**: for every
program with an empty inferred `BigNatPlan`, satisfying `TypedBackward.natCoreProgram`, and
lowered into a world accepted by `TypedWorld.checkTypedWorld`, every `EvalFn` derivation of the
exported entry `Prog::main<i>` yields a terminating `Fir.run` whose result is `TVR`-related to
the circuit output (the conclusion of `TypedBackward.typed_entry_backward_sound`). -/
theorem lowerProgramWithBigNat_entry_backward_of_inferredEmpty
    (fc : TypedGadgets.FieldCompatible64 F)
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hEmpty : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower).isEmpty = true)
    (hnc : TypedBackward.natCoreProgram P cert = true)
    (s : Aiur.Generic.Source F) (hchk : TypedWorld.checkTypedWorld s lp = true)
    {i : Nat} {f : IxCC.Fir.FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : IxCC.Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      IxCC.Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) ∧
      TypedBackward.TVR P cert (TypedRep.scanFeatures P) h'
        (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) v r :=
  TypedBackward.typed_entry_backward_sound fc
    (TypedBackward.typedLoweredWorld_of_check_all fc
      (lowerProgramWithBigNat_lowered_of_inferredEmpty hBig hEmpty) s hchk)
    hnc hexp ev

/-- On the slow path (non-empty inferred plan), any successful run returns the inferred plan. -/
theorem lowerProgramWithBigNat_plan_of_inferredNonempty {P : IxCC.Fir.Program}
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hne : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower).isEmpty = false) :
    plan = inferBigNatPlanFast P cert sched (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower := by
  unfold lowerProgramWithBigNat at hBig
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hBig
  repeat (split at hBig)
  all_goals first
    | (cases hBig; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at hBig; exact hBig.2.symm)

/-- Any successful `lowerProgramWithBigNat` run whose *returned* plan is empty (the
`bigNatPlan` recorded by `Driver.lowerTyped`) yields `TypedLower.lowerProgram P cert sched = .ok lp`. -/
theorem lowerProgramWithBigNat_lowered_of_planEmpty {P : IxCC.Fir.Program}
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hPlan : plan.isEmpty = true) :
    TypedLower.lowerProgram P cert sched profileRows = .ok lp := by
  cases hE : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower).isEmpty with
  | true => exact lowerProgramWithBigNat_lowered_of_inferredEmpty hBig hE
  | false =>
    have hpl := lowerProgramWithBigNat_plan_of_inferredNonempty hBig hE
    rw [hpl, hE] at hPlan
    cases hPlan

/-- `lowerProgramWithBigNat_entry_backward_of_inferredEmpty` stated over the *returned*
(recorded) plan: applies directly to `Driver.TypedLoweredResult.bigNatPlan`. -/
theorem lowerProgramWithBigNat_entry_backward_of_planEmpty
    (fc : TypedGadgets.FieldCompatible64 F)
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hPlan : plan.isEmpty = true)
    (hnc : TypedBackward.natCoreProgram P cert = true)
    (s : Aiur.Generic.Source F) (hchk : TypedWorld.checkTypedWorld s lp = true)
    {i : Nat} {f : IxCC.Fir.FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : IxCC.Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      IxCC.Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) ∧
      TypedBackward.TVR P cert (TypedRep.scanFeatures P) h'
        (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) v r :=
  TypedBackward.typed_entry_backward_sound fc
    (TypedBackward.typedLoweredWorld_of_check_all fc
      (lowerProgramWithBigNat_lowered_of_planEmpty hBig hPlan) s hchk)
    hnc hexp ev

end Soundness

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.BigNatProof.evalExprN_bigNatLit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_bigNatLit_sound

/-- info: 'IxCC.AiurBackend.BigNatProof.contracts_of_checkKernelPrimLinkedWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contracts_of_checkKernelPrimLinkedWorld

/-- info: 'IxCC.AiurBackend.BigNatProof.bigNatLower_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigNatLower_sound_of_check

/-- info: 'IxCC.AiurBackend.BigNatProof.bigNatLower_ptrData_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigNatLower_ptrData_sound_of_check

/-- info: 'IxCC.AiurBackend.BigNatProof.RepLimbsC_heapValueEq_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RepLimbsC_heapValueEq_inj

/-- info: 'IxCC.AiurBackend.BigNatProof.eval_bigPtrEq_wrapper_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_bigPtrEq_wrapper_sound

/-- info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_of_inferredEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_of_inferredEmpty

/-- info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_entry_backward_of_inferredEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_entry_backward_of_inferredEmpty

/-- info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_entry_backward_of_planEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_entry_backward_of_planEmpty

end IxCC.AiurBackend.BigNatProof

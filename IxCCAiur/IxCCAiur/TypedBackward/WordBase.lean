import IxCCAiur.TypedBackward.Peephole

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedBackward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs VR_N_inv VR_E_inv VR_S_inv VR_ctor_inv
   EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE eval_projE EvalCapArgs find?_eq_of_evalCapArgs eval_capNames
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets

/-! ## Section 10: Self-Contained Word-World & Full Word-Primitive Support (`WordSupport`) -/

namespace WordSupport

section WordBaseHelpers

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem bind_ok_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

omit [Field F] [DecidableEq F] in
theorem coerceE_same {cx : TCx} {r : Rep} {e res : Lower.Expr} {st st' : TState}
    (h : coerceE cx r r e st = .ok (res, st')) : res = e := by
  unfold coerceE at h
  simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1.symm


/-- Shared Fir-side computation: a binary word primitive on two in-range literal variables. -/
theorem evalRhs_word2 {P : Program} {ρ : Env} {x y : IxCC.Fir.Var} {a b : Nat}
    {w : IxCC.Src.Width} {op : IxCC.Src.WordOp}
    (hx : ρ.get? x = some (.lit (.nat a))) (hy : ρ.get? y = some (.lit (.nat b)))
    (har : op.arity = 2) (hdec : op.isDecision = false)
    (ha : a < w.size) (hb : b < w.size) :
    evalRhs P ρ (.prim (.word w op) [.var x, .var y]) =
      .ok (.lit (.nat (op.eval w a b).val)) := by
  simp [evalRhs, evalArgs, IxCC.Fir.Arg.eval, hx, hy, primResult, natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, har, hdec, ha, hb]

omit [DecidableEq F] in
theorem isU32Word_lt {n : Nat} {w : SourceValue F} (h : isU32Word n w) :
    n < IxCC.Src.Width.w32.size := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, _⟩ := h
  have := U32.pack_lt h0 h1 h2 h3
  simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using this

omit [DecidableEq F] in
theorem isU64Val_lt {n : Nat} {w : SourceValue F} (h : isU64Val n w) :
    n < IxCC.Src.Width.w64.size := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl, _⟩ := h
  have := U64.pack_lt h0 h1 h2 h3 h4 h5 h6 h7
  simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using this


end WordBaseHelpers

section WordWorldAndHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Tier-aware word world bundle extending `TypedLoweredWorld` with `U32LibraryContracts`
(on `.u32` and `.u64` tiers) and `Gadgets.U64ExtraContracts` (`UInt64::{from_fields, add, eq}`
on `.u64` tier). Discharged directly from `TypedWorld.checkTypedWorld` across ALL 4 tiers! -/
structure WordWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (world : World F) : Prop where
  lw : TypedBackward.TypedLoweredWorld P cert sched lp world
  u32Lib : (lp.tier = .u32 ∨ lp.tier = .u64) → U32LibraryContracts world
  u64Extra : lp.tier = .u64 → Gadgets.U64ExtraContracts world

/-- Discharge `WordWorld` directly from `TypedWorld.checkTypedWorld` across ALL 4 tiers
(`.none`, `.byte256`, `.u32`, `.u64`), with ZERO additional world checks! -/
theorem wordWorld_of_checkTypedWorld (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Aiur.Generic.Source F) (hTyped : TypedWorld.checkTypedWorld s lp = true) :
    WordWorld P cert sched lp s.world := by
  have hlw := TypedBackward.typedLoweredWorld_of_check_all fc hlow s hTyped
  refine ⟨hlw, ?_, fun h64 => TypedWorld.typedWorld_u64ExtraContracts_of_check fc.toFieldCompatible h64 hTyped⟩
  intro ht
  rcases ht with h32 | h64
  · unfold TypedWorld.checkTypedWorld at hTyped
    simp only [h32, Bool.and_eq_true] at hTyped
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible hTyped.1.1 hTyped.1.2
  · exact hlw.u32Lib h64


/-- Discharge `WordWorld` from `TypedWorld.checkTypedWorld` (kept for backwards compatibility;
`wordWorld_of_checkTypedWorld` already works unconditionally on all tiers including `.u64`). -/
theorem wordWorld_of_checkTypedWorld_noU64 (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (_hne64 : lp.tier ≠ .u64)
    (s : Aiur.Generic.Source F) (hTyped : TypedWorld.checkTypedWorld s lp = true) :
    WordWorld P cert sched lp s.world :=
  wordWorld_of_checkTypedWorld fc hlow s hTyped

/-- Project `TypedGadgets.U32Contracts` from `TypedWorld.U32LibraryContracts`. -/
theorem u32Contracts_of_lib {world : World F} (lib : U32LibraryContracts world) :
    TypedGadgets.U32Contracts world where
  u8_to_field := lib.u8_to_field
  to_bytes := lib.to_bytes
  compact := lib.compact
  compact_field := lib.compact_field
  from_fields := lib.from_fields
  from_field := lib.from_field

/-- Helper membership extraction from `demandedHelpers` into `TypedLoweredWorld.hasFn`. -/
private theorem hasFn_of_demandedHelper {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world) {g : Lower.Fn}
    (hmem : g ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64)) :
    WorldHasFn world (Lower.qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body) := by
  obtain ⟨_, hlowE⟩ := lw.lowered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ :=
    TypedBackward.typedLowerProgram_inv hlowE
  apply lw.hasFn g
  rw [hfuncs]
  apply List.mem_append_right
  apply List.mem_append_left
  rw [← hdem']
  exact hmem

theorem hasU32Mul {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Mul = true) :
    WorldHasFn world (Lower.qualified "u32_mul") ["a", "b"] (qualifyExprF F u32MulFn.body) := by
  simpa [u32MulFn] using hasFn_of_demandedHelper lw (g := u32MulFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Comp {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Comp = true) :
    WorldHasFn world (Lower.qualified "u32_complement") ["a"] (qualifyExprF F u32ComplementFn.body) := by
  simpa [u32ComplementFn] using hasFn_of_demandedHelper lw (g := u32ComplementFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Div {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Div = true) :
    WorldHasFn world (Lower.qualified "u32_div") ["a", "b"] (qualifyExprF F u32DivFn.body) := by
  simpa [u32DivFn] using hasFn_of_demandedHelper lw (g := u32DivFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Mod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Mod = true) :
    WorldHasFn world (Lower.qualified "u32_mod") ["a", "b"] (qualifyExprF F u32ModFn.body) := by
  simpa [u32ModFn] using hasFn_of_demandedHelper lw (g := u32ModFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Shl {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Shl = true) :
    WorldHasFn world (Lower.qualified "u32_shl") ["a", "b"] (qualifyExprF F u32ShlFn.body) := by
  simpa [u32ShlFn] using hasFn_of_demandedHelper lw (g := u32ShlFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Shr {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32Shr = true) :
    WorldHasFn world (Lower.qualified "u32_shr") ["a", "b"] (qualifyExprF F u32ShrFn.body) := by
  simpa [u32ShrFn] using hasFn_of_demandedHelper lw (g := u32ShrFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32OfField {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU32OfField = true) :
    WorldHasFn world (Lower.qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body) := by
  simpa [u32OfFieldFn] using hasFn_of_demandedHelper lw (g := u32OfFieldFn) (by unfold demandedHelpers; simp [hd])

theorem hasU64Shl {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64Shl = true) :
    WorldHasFn world (Lower.qualified "u64_shl") ["a", "b"] (qualifyExprF F u64ShlFn.body) := by
  simpa [u64ShlFn] using hasFn_of_demandedHelper lw (g := u64ShlFn) (by unfold demandedHelpers; simp [hd])

theorem hasU64Shr {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64Shr = true) :
    WorldHasFn world (Lower.qualified "u64_shr") ["a", "b"] (qualifyExprF F u64ShrFn.body) := by
  simpa [u64ShrFn] using hasFn_of_demandedHelper lw (g := u64ShrFn) (by unfold demandedHelpers; simp [hd])

theorem hasWAdd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64DivMod = true) :
    WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body) := by
  simpa [Lower.wAdd, Lower.helper] using hasFn_of_demandedHelper lw (g := Lower.wAdd) (by unfold demandedHelpers; simp [hd])

theorem hasWDivmod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedBackward.TypedLoweredWorld P cert sched lp world)
    (hd : lp.demand.needU64DivMod = true) :
    WorldHasFn world (Lower.qualified "w_divmod") ["x", "y"] (qualifyExprF F Lower.wDivmod.body) := by
  simpa [Lower.wDivmod, Lower.helper] using hasFn_of_demandedHelper lw (g := Lower.wDivmod) (by unfold demandedHelpers; simp [hd])

end WordWorldAndHelpers

/-! ## Word Arithmetic & Bitwise Identities -/

section WordArith

theorem allOnes_xor_eq_sub : ∀ {k a : Nat}, a < 2 ^ k → (2 ^ k - 1) ^^^ a = 2 ^ k - 1 - a
  | 0, a, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | k + 1, a, ha => by
    have hq : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have ih := allOnes_xor_eq_sub hq
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have hpos : 0 < k + 1 := Nat.succ_pos k
      simp only [hpos, decide_true, Bool.true_xor, Nat.testBit_zero]
      have hpow : 2 ^ (k + 1) ≥ 2 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
      have hpow2 : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      by_cases hm : a % 2 = 1
      · simp [hm]; omega
      · simp [hm]; omega
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_succ]
      have hsubDiv : (2 ^ (k + 1) - 1 - a) / 2 = 2 ^ k - 1 - a / 2 := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
      rw [Nat.testBit_succ, hsubDiv, ← ih, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have : (j + 1 < k + 1) ↔ (j < k) := by omega
      simp [this]

theorem u64_complement_pack {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    U64.pack (255 - b0) (255 - b1) (255 - b2) (255 - b3)
      (255 - b4) (255 - b5) (255 - b6) (255 - b7) =
    U64.base - 1 - U64.pack b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold U64.pack U64.base
  omega

private theorem testBit_add_two_pow_mul : ∀ (n : Nat) {lo hi : Nat}, lo < 2 ^ n → ∀ (i : Nat),
    (lo + 2 ^ n * hi).testBit i = if i < n then lo.testBit i else hi.testBit (i - n)
  | 0, lo, hi, hlo, i => by
    have : lo = 0 := by omega
    subst this; simp
  | n + 1, lo, hi, hlo, i => by
    have hq : lo / 2 < 2 ^ n := by rw [Nat.pow_succ] at hlo; omega
    cases i with
    | zero =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.testBit_zero]
      have hmul : 2 ^ (n + 1) * hi = (2 ^ n * hi) * 2 := by rw [Nat.pow_succ]; ring
      have hmod : (lo + 2 ^ (n + 1) * hi) % 2 = lo % 2 := by rw [hmul]; omega
      rw [hmod]
    | succ j =>
      have hmul : 2 ^ (n + 1) * hi = (2 ^ n * hi) * 2 := by rw [Nat.pow_succ]; ring
      have hdiv : (lo + 2 ^ (n + 1) * hi) / 2 = lo / 2 + 2 ^ n * hi := by rw [hmul]; omega
      rw [Nat.testBit_succ, hdiv, testBit_add_two_pow_mul n hq j]
      by_cases hj : j < n
      · have hj1 : j + 1 < n + 1 := by omega
        simp [hj, hj1, Nat.testBit_succ]
      · have hj1 : ¬(j + 1 < n + 1) := by omega
        have hsub : j + 1 - (n + 1) = j - n := by omega
        simp [hj, hj1, hsub]

private theorem testBit_add_mul_256 {lo hi : Nat} (hlo : lo < 256) (i : Nat) :
    (lo + 256 * hi).testBit i = if i < 8 then lo.testBit i else hi.testBit (i - 8) :=
  testBit_add_two_pow_mul 8 hlo i

theorem u16_land_split {a b : Nat} :
    (a % 256 &&& b % 256) + 256 * (a / 256 &&& b / 256) = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : a % 256 &&& b % 256 < 256 := lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  rw [testBit_add_mul_256 hlo, Nat.testBit_and]
  have haS : a = a % 256 + 256 * (a / 256) := by omega
  have hbS : b = b % 256 + 256 * (b / 256) := by omega
  conv_rhs => rw [haS, hbS, Nat.testBit_and]
  rw [testBit_add_mul_256 (Nat.mod_lt _ (by decide)), testBit_add_mul_256 (Nat.mod_lt _ (by decide))]
  split <;> simp [Nat.testBit_and]

theorem u16_lor_split {a b : Nat} :
    (a % 256 ||| b % 256) + 256 * (a / 256 ||| b / 256) = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : a % 256 ||| b % 256 < 256 :=
    Nat.or_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [testBit_add_mul_256 hlo, Nat.testBit_or]
  have haS : a = a % 256 + 256 * (a / 256) := by omega
  have hbS : b = b % 256 + 256 * (b / 256) := by omega
  conv_rhs => rw [haS, hbS, Nat.testBit_or]
  rw [testBit_add_mul_256 (Nat.mod_lt _ (by decide)), testBit_add_mul_256 (Nat.mod_lt _ (by decide))]
  split <;> simp [Nat.testBit_or]

theorem u16_xor_split {a b : Nat} :
    (a % 256 ^^^ b % 256) + 256 * (a / 256 ^^^ b / 256) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : a % 256 ^^^ b % 256 < 256 :=
    Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [testBit_add_mul_256 hlo, Nat.testBit_xor]
  have haS : a = a % 256 + 256 * (a / 256) := by omega
  have hbS : b = b % 256 + 256 * (b / 256) := by omega
  conv_rhs => rw [haS, hbS, Nat.testBit_xor]
  rw [testBit_add_mul_256 (Nat.mod_lt _ (by decide)), testBit_add_mul_256 (Nat.mod_lt _ (by decide))]
  split <;> simp [Nat.testBit_xor]

theorem u64_pack_split32 {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} :
    U64.pack b0 b1 b2 b3 b4 b5 b6 b7 =
      U32.pack b0 b1 b2 b3 + U32.base * U32.pack b4 b5 b6 b7 := by
  unfold U64.pack U32.pack U32.base; omega

theorem u64_shr_ge32 {lo hi k : Nat} (hlo : lo < U32.base) (hk : 32 ≤ k) :
    (lo + U32.base * hi) >>> k = hi / 2 ^ (k - 32) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hkEq : 2 ^ k = U32.base * 2 ^ (k - 32) := by
    have hbase : U32.base = 2 ^ 32 := rfl
    rw [hbase, ← Nat.pow_add]
    congr 1; omega
  rw [hkEq, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.mul_comm U32.base hi, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem u64_shr_lt32 {lo hi k : Nat} (hlo : lo < U32.base)
    (hk0 : 0 < k) (hk32 : k < 32) :
    lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) < U32.base ∧
    lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) + U32.base * (hi / 2 ^ k) =
      (lo + U32.base * hi) >>> k := by
  have hpowEq : 2 ^ k * 2 ^ (32 - k) = U32.base := by
    rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]; rfl
  have hqloLt : lo / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hpowEq]; exact hlo
  have hrhiLe : hi % 2 ^ k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))
  have hresLt : lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) < U32.base := by
    have h1 : lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) < (hi % 2 ^ k + 1) * 2 ^ (32 - k) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (hi % 2 ^ k + 1) * 2 ^ (32 - k) ≤ 2 ^ k * 2 ^ (32 - k) :=
      Nat.mul_le_mul_right _ hrhiLe
    rw [hpowEq] at h2
    exact lt_of_lt_of_le h1 h2
  refine ⟨hresLt, ?_⟩
  rw [Nat.shiftRight_eq_div_pow]
  have hdecomp : lo + U32.base * hi = lo + 2 ^ k * (hi * 2 ^ (32 - k)) := by
    rw [← hpowEq]; ring
  rw [hdecomp, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  have hhiSplit : hi = hi % 2 ^ k + 2 ^ k * (hi / 2 ^ k) := (Nat.mod_add_div hi (2 ^ k)).symm
  calc
    lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) + U32.base * (hi / 2 ^ k)
        = lo / 2 ^ k + (hi % 2 ^ k + 2 ^ k * (hi / 2 ^ k)) * 2 ^ (32 - k) := by
          rw [← hpowEq]; ring
    _ = lo / 2 ^ k + hi * 2 ^ (32 - k) := by rw [← hhiSplit]

private theorem u64_shl_ge32 {lo hi k : Nat} (hk32 : 32 ≤ k) :
    U32.base * ((lo * 2 ^ (k - 32)) % U32.base) =
      ((lo + U32.base * hi) <<< k) % U64.base := by
  rw [Nat.shiftLeft_eq]
  have hkEq : 2 ^ k = U32.base * 2 ^ (k - 32) := by
    have hbase : U32.base = 2 ^ 32 := rfl
    rw [hbase, ← Nat.pow_add]; congr 1; omega
  have h64 : U64.base = U32.base * U32.base := by decide
  rw [hkEq, h64]
  have hmul : (lo + U32.base * hi) * (U32.base * 2 ^ (k - 32)) =
      U32.base * (lo * 2 ^ (k - 32)) + (hi * 2 ^ (k - 32)) * (U32.base * U32.base) := by ring
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mul_mod_mul_left]

private theorem u64_shl_lt32 {lo hi k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (lo * 2 ^ k) % U32.base +
      U32.base * (((hi * 2 ^ k) % U32.base + lo / 2 ^ (32 - k)) % U32.base) =
      ((lo + U32.base * hi) <<< k) % U64.base := by
  rw [Nat.shiftLeft_eq]
  have hpowEq : 2 ^ (32 - k) * 2 ^ k = U32.base := by
    rw [← Nat.pow_add, show 32 - k + k = 32 by omega]; rfl
  have hloDecomp : lo * 2 ^ k = (lo * 2 ^ k) % U32.base + U32.base * (lo / 2 ^ (32 - k)) := by
    have h1 := (Nat.mod_add_div lo (2 ^ (32 - k))).symm
    have hlt : lo % 2 ^ (32 - k) * 2 ^ k < U32.base := by
      have hm := Nat.mod_lt lo (Nat.two_pow_pos (32 - k))
      have hmul : lo % 2 ^ (32 - k) * 2 ^ k < 2 ^ (32 - k) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos k)
      rwa [hpowEq] at hmul
    have heq : lo * 2 ^ k = lo % 2 ^ (32 - k) * 2 ^ k + U32.base * (lo / 2 ^ (32 - k)) := by
      calc lo * 2 ^ k = (lo % 2 ^ (32 - k) + 2 ^ (32 - k) * (lo / 2 ^ (32 - k))) * 2 ^ k := by rw [← h1]
        _ = lo % 2 ^ (32 - k) * 2 ^ k + (2 ^ (32 - k) * 2 ^ k) * (lo / 2 ^ (32 - k)) := by ring
        _ = lo % 2 ^ (32 - k) * 2 ^ k + U32.base * (lo / 2 ^ (32 - k)) := by rw [hpowEq]
    have hmod : (lo * 2 ^ k) % U32.base = lo % 2 ^ (32 - k) * 2 ^ k := by
      rw [heq, Nat.mul_comm U32.base, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]; exact heq
  have h64 : U64.base = U32.base * U32.base := by decide
  have hfull : (lo + U32.base * hi) * 2 ^ k =
      (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k)) := by
    calc (lo + U32.base * hi) * 2 ^ k
        = lo * 2 ^ k + U32.base * (hi * 2 ^ k) := by ring
      _ = ((lo * 2 ^ k) % U32.base + U32.base * (lo / 2 ^ (32 - k))) + U32.base * (hi * 2 ^ k) := by
          conv_lhs => rw [hloDecomp]
      _ = (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k)) := by ring
  rw [hfull, h64]
  have hmodInner : (hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base =
      ((hi * 2 ^ k) % U32.base + lo / 2 ^ (32 - k)) % U32.base := by
    simp [Nat.add_mod]
  rw [← hmodInner]
  have hremLt : (lo * 2 ^ k) % U32.base +
      U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base) < U32.base * U32.base := by
    have h1 := Nat.mod_lt (lo * 2 ^ k) (by decide : 0 < U32.base)
    have h2 := Nat.mod_lt (hi * 2 ^ k + lo / 2 ^ (32 - k)) (by decide : 0 < U32.base)
    unfold U32.base at h1 h2 ⊢; omega
  have hdivSplit := (Nat.mod_add_div (hi * 2 ^ k + lo / 2 ^ (32 - k)) U32.base).symm
  have hrewrite : (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k)) =
      ((lo * 2 ^ k) % U32.base + U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base)) +
      ((hi * 2 ^ k + lo / 2 ^ (32 - k)) / U32.base) * (U32.base * U32.base) := by
    calc (lo * 2 ^ k) % U32.base + U32.base * (hi * 2 ^ k + lo / 2 ^ (32 - k))
        = (lo * 2 ^ k) % U32.base + U32.base *
            ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base +
              U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) / U32.base)) := by rw [← hdivSplit]
      _ = ((lo * 2 ^ k) % U32.base + U32.base * ((hi * 2 ^ k + lo / 2 ^ (32 - k)) % U32.base)) +
            ((hi * 2 ^ k + lo / 2 ^ (32 - k)) / U32.base) * (U32.base * U32.base) := by ring
  rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]

end WordArith

/-! ## Standalone Word Gadget Soundness (`w_add`, `w_divmod`, `u64_shr`, `u64_shl`, word literals) -/

section WordGadgets

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_var_find {world : World F} {locals : Environment F Nat} {nm : String}
    {v : SourceValue F} (hl : locals.find? (·.1 == nm) = some (nm, v))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.var nm) h r h') : r = v ∧ h' = h := by
  obtain ⟨l, rfl⟩ := Gadgets.evalExpr_var_inv ev
  rw [hl] at l
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at l
  exact ⟨l.symm, rfl⟩

private theorem evalExpr_u32ToField_var {world : World F} (u32 : TypedGadgets.U32Contracts world)
    {locals : Environment F Nat} {nm : String} {n : Nat} {w r : SourceValue F}
    {h h' : Heap F} (hw : isU32Word n w)
    (hlook : locals.find? (·.1 == nm) = some (nm, w))
    (ev : EvalExpr world [] locals
      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var nm]])
      h r h') :
    r = .field (n : F) ∧ h' = h := by
  obtain ⟨vc, _, evc, ccf⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨vw, _, evw, cc⟩ := Gadgets.evalExpr_call1_inv evc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find hlook evw
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hw cc
  exact u32.compact_field _ _ _ _ ccf

private theorem evalExpr_u64_lit {world : World F} (fc : Gadgets.FieldCompatible F)
    (u64 : U64Contracts world) {locals : Environment F Nat} {n : Nat} (hn : n < natLimit)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (Lower.wordE (Lower.litE n))) h r h') :
    isU64Val n r ∧ h' = h := by
  simp only [Lower.wordE, callE, Lower.litE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨va, _, eva, hcal⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eva
  obtain ⟨m, hm, heq, hu, rfl⟩ := u64.from_field _ _ _ _ hcal
  have : n = m := fc.natCast_inj56 hn hm (Value.field.inj heq)
  subst this
  exact ⟨hu, rfl⟩

private theorem evalExpr_wordE_any_u64 {world : World F} (u64 : U64Contracts world)
    {locals : Environment F Nat} {nm : String} {v : SourceValue F}
    (hl : locals.find? (·.1 == nm) = some (nm, v))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (Lower.wordE (vE nm))) h r h') :
    ∃ n, n < natLimit ∧ v = .field (n : F) ∧ isU64Val n r ∧ h' = h := by
  simp only [Lower.wordE, callE, vE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨va, _, eva, hcal⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find hl eva
  obtain ⟨n, hn, heq, hu, rfl⟩ := u64.from_field _ _ _ _ hcal
  exact ⟨n, hn, heq, hu, rfl⟩

omit [DecidableEq F] in
private theorem isPlain_wAdd : Lower.isPlainExpr (qualifyExprF F Lower.wAdd.body) = true := by
  rw [Lower.isPlainExpr_qualifyExprF]
  simp [Lower.wAdd, Lower.letE, Lower.matchE, callE, Lower.wordE, vE, Lower.litE,
    Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

omit [DecidableEq F] in
private theorem isPlain_wDivmod : Lower.isPlainExpr (qualifyExprF F Lower.wDivmod.body) = true := by
  rw [Lower.isPlainExpr_qualifyExprF]
  simp [Lower.wDivmod, Lower.joinE, Lower.letE, Lower.matchE, callE, Lower.wordE,
    vE, Lower.litE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

/-- Standalone soundness of `Prog::w_add` directly from `U64Contracts` + `WorldHasFn`. -/
theorem eval_w_add {world : World F} (fc : Gadgets.FieldCompatible F) (u64 : U64Contracts world)
    (hfn : WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body))
    {a b : Nat} {xw yw r : SourceValue F} {h h' : Heap F}
    (hxa : isU64Val a xw) (hyb : isU64Val b yw)
    (ev : EvalFn world (Lower.qualified "w_add") [xw, yw] h r h') :
    isU64Val ((a + b) % U64.base) r ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn isPlain_wAdd ev
  simp only [Lower.wAdd, Lower.letE, Lower.matchE, callE, vE, qualifyExprF,
    qualifyExpr, Lower.qualifyPat,
    show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨zw, _, evz, k1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨hzw, rfl⟩ := evalExpr_u64_lit fc u64 (by unfold natLimit; omega) evz
  cases k1 with
  | matchValue ev1 hsel1 hbr1 =>
    obtain ⟨v1, v2, _, _, ev1a, ev1b, c1⟩ := Gadgets.evalExpr_call2_inv ev1
    obtain ⟨l1, rfl⟩ := Gadgets.evalExpr_var_inv ev1a
    obtain ⟨l2, rfl⟩ := Gadgets.evalExpr_var_inv ev1b
    simp at l1 l2; subst l1 l2
    obtain ⟨nw, hnw, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hzw hyb c1
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel1
    obtain ⟨rfl, rfl⟩ := hsel1
    cases hbr1 with
    | matchValue ev2 hsel2 hbr2 =>
      obtain ⟨v3, v4, _, _, ev2a, ev2b, c2⟩ := Gadgets.evalExpr_call2_inv ev2
      obtain ⟨l3, rfl⟩ := Gadgets.evalExpr_var_inv ev2a
      obtain ⟨l4, rfl⟩ := Gadgets.evalExpr_var_inv ev2b
      simp at l3 l4; subst l3 l4
      obtain ⟨sw, hsw, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hxa hnw c2
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel2
      obtain ⟨rfl, rfl⟩ := hsel2
      obtain ⟨ls, rfl⟩ := Gadgets.evalExpr_var_inv hbr2
      simp at ls; subst ls
      have hadd : (a + U64.base - (0 + U64.base - b) % U64.base) % U64.base = (a + b) % U64.base := by
        have haLt := isU64Val_lt hxa
        have hbLt := isU64Val_lt hyb
        simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at haLt hbLt
        unfold U64.base at *
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : 0 + 18446744073709551616 - b < 18446744073709551616)]
          congr 1; omega
      rw [← hadd]
      exact ⟨hsw, rfl⟩

private theorem evalExpr_joinE_u64 {world : World F} (fc : Gadgets.FieldCompatible F)
    (u64 : U64Contracts world)
    (hwAdd : WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body))
    {locals : Environment F Nat} {lo hi : String} {vlo vhi : SourceValue F}
    (hlo : locals.find? (·.1 == lo) = some (lo, vlo))
    (hhi : locals.find? (·.1 == hi) = some (hi, vhi)) (hlou : lo ≠ "u")
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (Lower.joinE lo hi)) h r h') :
    ∃ n, isU64Val n r ∧ h' = h := by
  have hlo' : ∀ v : SourceValue F, (("u", v) :: locals).find? (·.1 == lo) = some (lo, vlo) := by
    intro v
    rw [List.find?_cons_of_neg (by simpa using Ne.symm hlou)]
    exact hlo
  simp only [Lower.joinE, Lower.matchE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | matchValue evm hsel hbr =>
    simp only [callE, qualifyExpr,
      show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at evm
    obtain ⟨whi, wt, _, _, evwhi, evwt, cmul⟩ := Gadgets.evalExpr_call2_inv evm
    obtain ⟨n1, _, rfl, hw1, rfl⟩ := evalExpr_wordE_any_u64 u64 hhi evwhi
    obtain ⟨hwt, rfl⟩ := evalExpr_u64_lit (n := 4294967296) fc u64 (by unfold natLimit; omega) evwt
    obtain ⟨wlo, _, hwlo, _, rfl, rfl⟩ := u64.mul _ _ _ _ _ _ _ hw1 hwt cmul
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    simp only [callE, vE, qualifyExpr,
      show qualifyName "w_add" = Lower.qualified "w_add" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at hbr
    obtain ⟨v1, v2, _, _, ev1, ev2, cadd⟩ := Gadgets.evalExpr_call2_inv hbr
    obtain ⟨n2, _, rfl, hw2, rfl⟩ := evalExpr_wordE_any_u64 u64 (hlo' wlo) ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (v := wlo) (by simp) ev2
    obtain ⟨hres, rfl⟩ := eval_w_add fc u64 hwAdd hw2 hwlo cadd
    exact ⟨_, hres, rfl⟩

/-- Standalone soundness of `Prog::w_divmod` directly from `U64Contracts` + `WorldHasFn`. -/
theorem eval_w_divmod {world : World F} (fc : Gadgets.FieldCompatible F) (u64 : U64Contracts world)
    (hwAdd : WorldHasFn world (Lower.qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body))
    (hfn : WorldHasFn world (Lower.qualified "w_divmod") ["x", "y"] (qualifyExprF F Lower.wDivmod.body))
    {a b : Nat} {xw yw r : SourceValue F} {h h' : Heap F}
    (hxa : isU64Val a xw) (hyb : isU64Val b yw)
    (ev : EvalFn world (Lower.qualified "w_divmod") [xw, yw] h r h') :
    0 < b ∧ ∃ qw rw, isU64Val (a / b) qw ∧ isU64Val (a % b) rw ∧ r = .tuple [qw, rw] ∧ h' = h := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn isPlain_wDivmod ev
  simp only [Lower.wDivmod, Lower.letE, Lower.matchE, callE, vE, qualifyExprF,
    qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
    show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
    show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨v0, v1, v2, v3, _, evhint, k1⟩ := Gadgets.evalExpr_let_tuple4_inv body
  obtain ⟨_, evkey⟩ := Gadgets.evalExpr_hint_inv evhint
  obtain ⟨_, _, _, ekx, eky, _⟩ := Gadgets.evalExpr_tuple2_inv evkey
  obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv ekx
  obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv eky
  obtain ⟨wq, _, evq, k2⟩ := Gadgets.evalExpr_let_bind_inv k1
  obtain ⟨qn, hwq, rfl⟩ := evalExpr_joinE_u64 (vlo := v0) (vhi := v1) fc u64 hwAdd (by simp) (by simp) (by decide) evq
  obtain ⟨wr, _, evr, k3⟩ := Gadgets.evalExpr_let_bind_inv k2
  obtain ⟨rn, hwr, rfl⟩ := evalExpr_joinE_u64 (vlo := v2) (vhi := v3) fc u64 hwAdd (by simp) (by simp) (by decide) evr
  have hqb : qn < U64.base := by
    have := isU64Val_lt hwq; simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at this; unfold U64.base; exact this
  have hrb : rn < U64.base := by
    have := isU64Val_lt hwr; simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at this; unfold U64.base; exact this
  have hab : a < U64.base := by
    have := isU64Val_lt hxa; simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at this; unfold U64.base; exact this
  cases k3 with
  | matchValue evmul hsel1 hbr1 =>
    obtain ⟨vq, vy, _, _, evq', evy, cmul⟩ := Gadgets.evalExpr_call2_inv evmul
    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wq) (by simp) evq'; subst vq
    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := yw) (by simp) evy; subst vy
    obtain ⟨wlo, whi, hwlo, hwhi, rfl, rfl⟩ := u64.mul _ _ _ _ _ _ _ hwq hyb cmul
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith] at hsel1
    obtain ⟨rfl, rfl⟩ := hsel1
    cases hbr1 with
    | matchValue eviz hsel2 hbr2 =>
      obtain ⟨vhi, _, evhi, ciz⟩ := Gadgets.evalExpr_call1_inv eviz
      obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := whi) (by simp) evhi; subst vhi
      obtain ⟨rfl, rfl⟩ := u64.is_zero _ _ _ _ _ hwhi ciz
      by_cases hhi0 : qn * b / U64.base = 0
      · simp [hhi0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings] at hsel2
        obtain ⟨rfl, rfl⟩ := hsel2
        cases hbr2 with
        | matchValue evs1 hsel3 hbr3 =>
          obtain ⟨vx, vlo, _, _, evx, evlo, cs1⟩ := Gadgets.evalExpr_call2_inv evs1
          obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := xw) (by simp) evx; subst vx
          obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wlo) (by simp) evlo; subst vlo
          obtain ⟨wd, hwd, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hxa hwlo cs1
          generalize hdn : (a + U64.base - qn * b % U64.base) % U64.base = dn at hwd
          by_cases hlt1 : a < qn * b % U64.base
          · simp [hlt1, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              matchListWith, Aiur.Pattern.bindings] at hsel3
          · simp [hlt1, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              matchListWith, Aiur.Pattern.bindings] at hsel3
            obtain ⟨rfl, rfl⟩ := hsel3
            cases hbr3 with
            | matchValue evs2 hsel4 hbr4 =>
              obtain ⟨vd, vr, _, _, evd, evr', cs2⟩ := Gadgets.evalExpr_call2_inv evs2
              obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wd) (by simp) evd; subst vd
              obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wr) (by simp) evr'; subst vr
              obtain ⟨we, hwe, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hwd hwr cs2
              generalize hen : (dn + U64.base - rn) % U64.base = en at hwe
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                matchListWith] at hsel4
              obtain ⟨rfl, rfl⟩ := hsel4
              cases hbr4 with
              | matchValue eviz2 hsel5 hbr5 =>
                obtain ⟨ve, _, eve, ciz2⟩ := Gadgets.evalExpr_call1_inv eviz2
                obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := we) (by simp) eve; subst ve
                obtain ⟨rfl, rfl⟩ := u64.is_zero _ _ _ _ _ hwe ciz2
                by_cases he0 : en = 0
                · simp [he0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings] at hsel5
                  obtain ⟨rfl, rfl⟩ := hsel5
                  cases hbr5 with
                  | matchValue evs3 hsel6 hbr6 =>
                    obtain ⟨vr2, vy2, _, _, evr2, evy2, cs3⟩ := Gadgets.evalExpr_call2_inv evs3
                    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wr) (by simp) evr2; subst vr2
                    obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := yw) (by simp) evy2; subst vy2
                    obtain ⟨_, _, rfl, rfl⟩ := u64.sub_with_borrow _ _ _ _ _ _ _ hwr hyb cs3
                    by_cases hlt : rn < b
                    · simp [hlt, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                        matchListWith, Aiur.Pattern.bindings] at hsel6
                      obtain ⟨rfl, rfl⟩ := hsel6
                      obtain ⟨vq2, vr3, _, evq2, evr3, rfl⟩ := Gadgets.evalExpr_tuple2_inv hbr6
                      obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wq) (by simp) evq2; subst vq2
                      obtain ⟨hv, rfl⟩ := evalExpr_var_find (v := wr) (by simp) evr3; subst vr3
                      have hprodLt : qn * b < U64.base := by
                        have hdiv := Nat.div_add_mod (qn * b) U64.base
                        rw [hhi0] at hdiv
                        have hm := Nat.mod_lt (qn * b) (by decide : 0 < U64.base)
                        omega
                      have hprodMod : qn * b % U64.base = qn * b := Nat.mod_eq_of_lt hprodLt
                      rw [hprodMod] at hlt1 hdn
                      have hdnEq : dn = a - qn * b := by
                        have hsub : a - qn * b < U64.base := by omega
                        rw [← hdn]
                        have : a + U64.base - qn * b = (a - qn * b) + U64.base := by omega
                        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                      have hdnLt : dn < U64.base := by omega
                      have hdnEqR : dn = rn := by
                        have hmod0 : (dn + U64.base - rn) % U64.base = 0 := by rw [hen, he0]
                        by_cases hle : rn ≤ dn
                        · have : dn + U64.base - rn = (dn - rn) + U64.base := by omega
                          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
                          omega
                        · have hlt' : dn + U64.base - rn < U64.base := by omega
                          rw [Nat.mod_eq_of_lt hlt'] at hmod0
                          omega
                      have haEq : a = rn + b * qn := by
                        have : qn * b = b * qn := Nat.mul_comm _ _
                        omega
                      have hbPos : 0 < b := by omega
                      have hqEq : a / b = qn := by
                        rw [haEq, Nat.add_mul_div_left _ _ hbPos, Nat.div_eq_of_lt hlt, Nat.zero_add]
                      have hrEq : a % b = rn := by
                        rw [haEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
                      exact ⟨hbPos, wq, wr, hqEq ▸ hwq, hrEq ▸ hwr, rfl, rfl⟩
                    · simp [hlt, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                        matchListWith, Aiur.Pattern.bindings] at hsel6
                · simp [he0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings] at hsel5
      · simp [hhi0, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings] at hsel2

def u32ToFieldE' (e : Lower.Expr) : Lower.Expr :=
  callE "UInt32::compact_field" [callE "UInt32::compact" [e]]

private theorem body_u64ShrFn :
    u64ShrFn.body =
      Lower.letE "s" (callE "UInt8::to_field" [.index (vE "b") 0]) (
      .letValue (.tuple [.wildcard, .bind "k"]) (callE "divmod_56" [vE "s", Lower.litE 64]) (
      Lower.matchE (vE "k")
        [(.literal 0, vE "a"),
         (.wildcard,
          Lower.letE "alo" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 0, .index (vE "a") 1, .index (vE "a") 2, .index (vE "a") 3]]) (
          Lower.letE "ahi" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 4, .index (vE "a") 5, .index (vE "a") 6, .index (vE "a") 7]]) (
          Lower.letE "lo" (u32ToFieldE' (vE "alo")) (
          Lower.letE "hi" (u32ToFieldE' (vE "ahi")) (
          .letValue (.tuple [.bind "ksub", .bind "ge32"])
            (callE "sub_borrow_56" [vE "k", Lower.litE 32]) (
          Lower.matchE (vE "ge32")
            [(.literal 1,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "ksub"]) (
              .letValue (.tuple [.bind "q", .wildcard]) (callE "divmod_56" [vE "hi", vE "p"]) (
              Lower.letE "bl" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "q"]]) (
              .letValue (.tuple [.bind "z0", .wildcard])
                (callE "UInt8::from_fields" [Lower.litE 0, Lower.litE 0]) (
              .array [.index (vE "bl") 0, .index (vE "bl") 1, .index (vE "bl") 2, .index (vE "bl") 3,
                      vE "z0", vE "z0", vE "z0", vE "z0"]))))),
             (.wildcard,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "k"]) (
              Lower.letE "pcomp" (callE "pow_56" [Lower.litE 2, Lower.subE (Lower.litE 32) (vE "k")]) (
              .letValue (.tuple [.bind "qlo", .wildcard]) (callE "divmod_56" [vE "lo", vE "p"]) (
              .letValue (.tuple [.bind "qhi", .bind "rhi"]) (callE "divmod_56" [vE "hi", vE "p"]) (
              Lower.letE "reslo" (Lower.addE (vE "qlo") (callE "mul_56" [vE "rhi", vE "pcomp"])) (
              Lower.letE "bl" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "reslo"]]) (
              Lower.letE "bh" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "qhi"]]) (
              .array [.index (vE "bl") 0, .index (vE "bl") 1, .index (vE "bl") 2, .index (vE "bl") 3,
                      .index (vE "bh") 0, .index (vE "bh") 1, .index (vE "bh") 2, .index (vE "bh") 3]))))))))]))))))])) := rfl

private theorem body_u64ShlFn :
    u64ShlFn.body =
      Lower.letE "s" (callE "UInt8::to_field" [.index (vE "b") 0]) (
      .letValue (.tuple [.wildcard, .bind "k"]) (callE "divmod_56" [vE "s", Lower.litE 64]) (
      Lower.matchE (vE "k")
        [(.literal 0, vE "a"),
         (.wildcard,
          Lower.letE "alo" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 0, .index (vE "a") 1, .index (vE "a") 2, .index (vE "a") 3]]) (
          Lower.letE "ahi" (callE "UInt32::from_bytes"
            [.array [.index (vE "a") 4, .index (vE "a") 5, .index (vE "a") 6, .index (vE "a") 7]]) (
          Lower.letE "lo" (u32ToFieldE' (vE "alo")) (
          .letValue (.tuple [.bind "ksub", .bind "ge32"])
            (callE "sub_borrow_56" [vE "k", Lower.litE 32]) (
          Lower.matchE (vE "ge32")
            [(.literal 1,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "ksub"]) (
              Lower.letE "bh" (callE "UInt32::to_bytes"
                [callE "u32_mul" [vE "alo", callE "UInt32::from_field" [vE "p"]]]) (
              .letValue (.tuple [.bind "z0", .wildcard])
                (callE "UInt8::from_fields" [Lower.litE 0, Lower.litE 0]) (
              .array [vE "z0", vE "z0", vE "z0", vE "z0",
                      .index (vE "bh") 0, .index (vE "bh") 1, .index (vE "bh") 2, .index (vE "bh") 3])))),
             (.wildcard,
              Lower.letE "p" (callE "pow_56" [Lower.litE 2, vE "k"]) (
              Lower.letE "pcomp" (callE "pow_56" [Lower.litE 2, Lower.subE (Lower.litE 32) (vE "k")]) (
              .letValue (.tuple [.bind "carry", .wildcard])
                (callE "divmod_56" [vE "lo", vE "pcomp"]) (
              Lower.letE "pu" (callE "UInt32::from_field" [vE "p"]) (
              Lower.letE "reslo" (callE "u32_mul" [vE "alo", vE "pu"]) (
              Lower.letE "reshi" (callE "UInt32::add"
                [callE "u32_mul" [vE "ahi", vE "pu"], callE "UInt32::from_field" [vE "carry"]]) (
              Lower.letE "bl" (callE "UInt32::to_bytes" [vE "reslo"]) (
              Lower.letE "bh" (callE "UInt32::to_bytes" [vE "reshi"]) (
              .array [.index (vE "bl") 0, .index (vE "bl") 1, .index (vE "bl") 2, .index (vE "bl") 3,
                      .index (vE "bh") 0, .index (vE "bh") 1, .index (vE "bh") 2, .index (vE "bh") 3])))))))))])))))])) := rfl

omit [DecidableEq F] in
private theorem isPlain_u64ShrFn : Lower.isPlainExpr u64ShrFn.body = true := by
  rw [body_u64ShrFn]
  simp [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.addE, Lower.subE,
    Lower.litE, vE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

omit [DecidableEq F] in
private theorem isPlain_u64ShlFn : Lower.isPlainExpr u64ShlFn.body = true := by
  rw [body_u64ShlFn]
  simp [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.subE,
    Lower.litE, vE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

private theorem evalExpr_index_var_u64 {world : World F} {locals : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)}
    (hl : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    {i : Nat} {vi : SourceValue F}
    (hget : vs[i]? = some vi)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = vi ∧ h' = h := by
  obtain ⟨vt, evt, hproj⟩ := Gadgets.evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find hl evt
  simp only [Aiur.projectValue, hget, pure, Except.pure, Except.ok.injEq] at hproj
  exact ⟨hproj.symm, rfl⟩

private theorem evalExpr_index_var_u32 {world : World F} {locals : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)}
    (hl : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    {i : Nat} {vi : SourceValue F}
    (hget : vs[i]? = some vi)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = vi ∧ h' = h :=
  evalExpr_index_var_u64 hl hget ev

set_option maxHeartbeats 400000 in
/-- Contract-parameterized soundness of `Prog::u64_shr`: exact 64-bit logical right shift
`a >>> (b % 64)` via 32+32 split. -/
theorem eval_u64_shr_of_contracts {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (lib : U32LibraryContracts world)
    (hfn : WorldHasFn world (Lower.qualified "u64_shr") ["a", "b"] (qualifyExprF F u64ShrFn.body))
    (hdivmod : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "divmod_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ 0 < y ∧ r = .tuple [.field ((x / y : Nat) : F), .field ((x % y : Nat) : F)])
    (hsub : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((x - y : Nat) : F), .field (if y ≤ x then 1 else 0)])
    (hpow : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "pow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ x ^ y < natLimit ∧ r = .field ((x ^ y : Nat) : F))
    (hmul : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "mul_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ x * y < natLimit ∧ r = .field ((x * y : Nat) : F))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shr") [wa, wb] h r h') :
    h' = h ∧ isU64Val (a >>> (b % 64)) r := by
  have u32 := u32Contracts_of_lib lib
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_u64ShrFn) ev
  rw [body_u64ShrFn] at body
  simp only [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.addE, Lower.subE,
    Lower.litE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    List.zip_cons_cons, List.zip_nil_right,
    show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
    show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
    show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
    show qualifyName "sub_borrow_56" = Lower.qualified "sub_borrow_56" from rfl,
    show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
    show qualifyName "mul_56" = Lower.qualified "mul_56" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    Nat.cast_zero, Nat.cast_one] at body
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hwa
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwb
  have hbmod : b0 % 64 = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 64 := by unfold U64.pack; omega
  -- 1. `s = UInt8::to_field b[0]`
  obtain ⟨vs, _, evs, k1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨vi, _, evi, cu8⟩ := Gadgets.evalExpr_call1_inv evs
  obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) evi
  obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8
  -- 2. `(_, k) = divmod_56(s, 64)`
  obtain ⟨_, vk, _, evdm, k2⟩ := TypedGadgets.evalExpr_let_wild_tuple2_inv k1
  obtain ⟨vs', v64, _, _, evs', ev64, cdm⟩ := Gadgets.evalExpr_call2_inv evdm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evs'
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev64
  obtain ⟨rfl, _, hdmEq⟩ := hdivmod b0 64 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cdm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmEq
  obtain ⟨_, rfl⟩ := hdmEq
  set k := b0 % 64
  have hkLt : k < 64 := Nat.mod_lt b0 (by decide)
  -- 3. `match k { 0 => a, _ => ... }`
  obtain ⟨vk', _, evk', hbr0⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk'
  rcases hbr0 with ⟨hk0F, hretA⟩ | ⟨hkNe0F, k3⟩
  · have hk0 : k = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
      (by simpa using Value.field.inj hk0F)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) hretA
    rw [← hbmod, hk0, Nat.shiftRight_zero]
    exact ⟨rfl, a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩
  · have hkPos : 0 < k := by
      by_contra hle; apply hkNe0F
      have : k = 0 := by omega
      simp [this]
    -- `alo = UInt32::from_bytes [a0..a3]`
    obtain ⟨valo, _, evalo, k4⟩ := Gadgets.evalExpr_let_bind_inv k3
    obtain ⟨varr1, _, evarr1, cfb1⟩ := Gadgets.evalExpr_call1_inv evalo
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e3
    have hloW : isU32Word (U32.pack a0 a1 a2 a3)
        (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
      ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cfb1
    -- `ahi = UInt32::from_bytes [a4..a7]`
    obtain ⟨vahi, _, evahi, k5⟩ := Gadgets.evalExpr_let_bind_inv k4
    obtain ⟨varr2, _, evarr2, cfb2⟩ := Gadgets.evalExpr_call1_inv evahi
    obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e4
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e5
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e6
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e7
    have hhiW : isU32Word (U32.pack a4 a5 a6 a7)
        (.tuple [.field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :=
      ⟨a4, a5, a6, a7, ha4, ha5, ha6, ha7, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hhiW cfb2
    -- `lo = u32ToFieldE alo`, `hi = u32ToFieldE ahi`
    obtain ⟨vlo, _, evlo, k6⟩ := Gadgets.evalExpr_let_bind_inv k5
    obtain ⟨rfl, rfl⟩ := evalExpr_u32ToField_var u32 hloW (by simp) evlo
    obtain ⟨vhi, _, evhi, k7⟩ := Gadgets.evalExpr_let_bind_inv k6
    obtain ⟨rfl, rfl⟩ := evalExpr_u32ToField_var u32 hhiW (by simp) evhi
    set lo := U32.pack a0 a1 a2 a3
    set hi := U32.pack a4 a5 a6 a7
    have hloLt : lo < U32.base := U32.pack_lt ha0 ha1 ha2 ha3
    have hhiLt : hi < U32.base := U32.pack_lt ha4 ha5 ha6 ha7
    -- `(ksub, ge32) = sub_borrow_56(k, 32)`
    obtain ⟨vksub, vge32, _, evsb, k8⟩ := Gadgets.evalExpr_let_tuple2_inv k7
    obtain ⟨vk1, v32, _, _, evk1, ev32, csb⟩ := Gadgets.evalExpr_call2_inv evsb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk1
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32
    obtain ⟨rfl, hsbEq⟩ := hsub k 32 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) csb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsbEq
    obtain ⟨rfl, rfl⟩ := hsbEq
    -- `match ge32 { 1 => ..., _ => ... }`
    obtain ⟨vg', _, evg', hbrGe⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k8
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evg'
    by_cases hge32 : 32 ≤ k
    · simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨_, kGe⟩ | ⟨hne1, _⟩
      · -- `k ≥ 32`: `p = pow_56(2, k - 32)`, `(q, _) = divmod_56(hi, p)`
        obtain ⟨vp, _, evp, kg1⟩ := Gadgets.evalExpr_let_bind_inv kGe
        obtain ⟨v2, vks, _, _, ev2, evks, cpow⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evks
        obtain ⟨rfl, hpowLt, rfl⟩ := hpow 2 (k - 32) _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow
        obtain ⟨vq, _, _, evdm2, kg2⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kg1
        obtain ⟨vhi', vp', _, _, evhi', evp', cdm2⟩ := Gadgets.evalExpr_call2_inv evdm2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evhi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp'
        obtain ⟨rfl, _, hdm2Eq⟩ := hdivmod hi (2 ^ (k - 32)) _ _ _ (lt_trans hhiLt (by decide)) hpowLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdm2)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm2Eq
        obtain ⟨rfl, _⟩ := hdm2Eq
        -- `bl = UInt32::to_bytes(UInt32::from_field q)`
        obtain ⟨vbl, _, evbl, kg3⟩ := Gadgets.evalExpr_let_bind_inv kg2
        obtain ⟨vu, _, evu, ctb⟩ := Gadgets.evalExpr_call1_inv evbl
        obtain ⟨vq', _, evq', cff⟩ := Gadgets.evalExpr_call1_inv evu
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evq'
        obtain ⟨qn, hqnLt, hqFeq, hqnW, rfl⟩ := lib.from_field _ _ _ _ cff
        have hqLt : hi / 2 ^ (k - 32) < U32.base := lt_of_le_of_lt (Nat.div_le_self _ _) hhiLt
        have hqEq : hi / 2 ^ (k - 32) = qn :=
          fc.natCast_inj56 (lt_trans hqLt (by decide)) (lt_trans hqnLt (by decide)) (Value.field.inj hqFeq)
        subst hqEq
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hqnW ctb
        obtain ⟨q0, q1, q2, q3, hq0, hq1, hq2, hq3, hqPack, rfl⟩ := hqnW
        -- `(z0, _) = UInt8::from_fields(0, 0)`
        obtain ⟨vz0, _, _, evz0, kg4⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kg3
        obtain ⟨v0a, v0b, _, _, ev0a, ev0b, cz0⟩ := Gadgets.evalExpr_call2_inv evz0
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := lib.u8_from_fields _ _ _ _ _ cz0
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        -- Final 8-byte array `[bl[0..3], z0, z0, z0, z0]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kg4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er7
        refine ⟨rfl, q0, q1, q2, q3, 0, 0, 0, 0, hq0, hq1, hq2, hq3,
          by decide, by decide, by decide, by decide, ?_, by simp⟩
        rw [← hbmod, u64_pack_split32, u64_shr_ge32 hloLt hge32, hqPack]
        unfold U64.pack U32.pack; omega
      · exact False.elim (hne1 rfl)
    · have hlt32 : k < 32 := by omega
      simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨h01, _⟩ | ⟨_, kLt⟩
      · exact False.elim (zero_ne_one (Value.field.inj h01))
      · -- `0 < k < 32`
        obtain ⟨vp, _, evp, kl1⟩ := Gadgets.evalExpr_let_bind_inv kLt
        obtain ⟨v2, vk2, _, _, ev2, evk2, cpow1⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk2
        obtain ⟨rfl, hpLt, rfl⟩ := hpow 2 k _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow1
        obtain ⟨vpc, _, evpc, kl2⟩ := Gadgets.evalExpr_let_bind_inv kl1
        obtain ⟨v2', vsub, _, _, ev2', evsub, cpow2⟩ := Gadgets.evalExpr_call2_inv evpc
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2'
        obtain ⟨v32', vk3, _, ev32', evk3, hsubBin⟩ := Gadgets.evalExpr_binary_inv evsub
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk3
        simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
        have hcastSub : ((32 : Nat) : F) - (k : F) = ((32 - k : Nat) : F) :=
          (Nat.cast_sub (Nat.le_of_lt hlt32)).symm
        obtain ⟨rfl, hpcLt, rfl⟩ := hpow 2 (32 - k) _ _ _ (by unfold natLimit; omega)
          (by unfold natLimit; omega) (by rw [hcastSub] at cpow2; exact cpow2)
        obtain ⟨vqlo, _, _, evdmLo, kl3⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kl2
        obtain ⟨vlo', vp1, _, _, evlo', evp1, cdmLo⟩ := Gadgets.evalExpr_call2_inv evdmLo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evlo'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp1
        obtain ⟨rfl, _, hdmLoEq⟩ := hdivmod lo (2 ^ k) _ _ _ (lt_trans hloLt (by decide)) hpLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmLo)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmLoEq
        obtain ⟨rfl, _⟩ := hdmLoEq
        obtain ⟨vqhi, vrhi, _, evdmHi, kl4⟩ := Gadgets.evalExpr_let_tuple2_inv kl3
        obtain ⟨vhi', vp2, _, _, evhi', evp2, cdmHi⟩ := Gadgets.evalExpr_call2_inv evdmHi
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evhi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp2
        obtain ⟨rfl, _, hdmHiEq⟩ := hdivmod hi (2 ^ k) _ _ _ (lt_trans hhiLt (by decide)) hpLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmHi)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmHiEq
        obtain ⟨rfl, rfl⟩ := hdmHiEq
        -- `reslo = qlo + mul_56(rhi, pcomp)`
        obtain ⟨vreslo, _, evreslo, kl5⟩ := Gadgets.evalExpr_let_bind_inv kl4
        obtain ⟨vqlo', vprod, _, evqlo', evprod, haddBin⟩ := Gadgets.evalExpr_binary_inv evreslo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evqlo'
        obtain ⟨vrhi', vpc', _, _, evrhi', evpc', cmul⟩ := Gadgets.evalExpr_call2_inv evprod
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrhi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpc'
        have hrhiLt : hi % 2 ^ k < natLimit := lt_of_le_of_lt (Nat.mod_le _ _) (lt_trans hhiLt (by decide))
        obtain ⟨rfl, _, rfl⟩ := hmul (hi % 2 ^ k) (2 ^ (32 - k)) _ _ _ hrhiLt hpcLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cmul)
        simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
        obtain ⟨hresLoLt, hshrArith⟩ := u64_shr_lt32 hloLt hkPos hlt32
        -- `bl = UInt32::to_bytes(UInt32::from_field reslo)`
        obtain ⟨vbl, _, evbl, kl6⟩ := Gadgets.evalExpr_let_bind_inv kl5
        obtain ⟨vul, _, evul, ctbL⟩ := Gadgets.evalExpr_call1_inv evbl
        obtain ⟨vrl', _, evrl', cffL⟩ := Gadgets.evalExpr_call1_inv evul
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrl'
        obtain ⟨rln, hrlnLt, hrlFeq, hrlW, rfl⟩ := lib.from_field _ _ _ _ cffL
        have hrlEq : lo / 2 ^ k + hi % 2 ^ k * 2 ^ (32 - k) = rln :=
          fc.natCast_inj56 (lt_trans hresLoLt (by decide)) (lt_trans hrlnLt (by decide))
            (by simpa [Nat.cast_add] using Value.field.inj hrlFeq)
        subst hrlEq
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hrlW ctbL
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcPack, rfl⟩ := hrlW
        -- `bh = UInt32::to_bytes(UInt32::from_field qhi)`
        obtain ⟨vbh, _, evbh, kl7⟩ := Gadgets.evalExpr_let_bind_inv kl6
        obtain ⟨vuh, _, evuh, ctbH⟩ := Gadgets.evalExpr_call1_inv evbh
        obtain ⟨vqh', _, evqh', cffH⟩ := Gadgets.evalExpr_call1_inv evuh
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evqh'
        obtain ⟨rhn, hrhnLt, hrhFeq, hrhW, rfl⟩ := lib.from_field _ _ _ _ cffH
        have hqhLt : hi / 2 ^ k < U32.base := lt_of_le_of_lt (Nat.div_le_self _ _) hhiLt
        have hrhEq : hi / 2 ^ k = rhn :=
          fc.natCast_inj56 (lt_trans hqhLt (by decide)) (lt_trans hrhnLt (by decide)) (Value.field.inj hrhFeq)
        subst hrhEq
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hrhW ctbH
        obtain ⟨c4, c5, c6, c7, hc4, hc5, hc6, hc7, hc4Pack, rfl⟩ := hrhW
        -- Final 8-byte array `[bl[0..3], bh[0..3]]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kl7
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er7
        refine ⟨rfl, c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, rfl⟩
        rw [← hbmod, u64_pack_split32, ← hshrArith, hcPack, hc4Pack, u64_pack_split32]

/-- Operational soundness of `Prog::u64_shr` directly from `WorldHasFn` bindings. -/
theorem eval_u64_shr {world : World F} {usePair : Bool}
    (fc : TypedGadgets.FieldCompatible64 F) (hbc : TypedGadgets.ByteCheckSpec world usePair)
    (lib : U32LibraryContracts world)
    (hsplit : WorldHasFn world (Lower.qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (Lower.qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (Lower.qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hsub : WorldHasFn world (Lower.qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (Lower.qualified "mul_56") ["x", "y"]
      (qualifyExprF F mul56Fn.body))
    (hdivmod : WorldHasFn world (Lower.qualified "divmod_56") ["x", "y"]
      (qualifyExprF F divmod56Fn.body))
    (hloop : WorldHasFn world (Lower.qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (Lower.qualified "pow_56") ["base", "exp"]
      (qualifyExprF F pow56Fn.body))
    (hfn : WorldHasFn world (Lower.qualified "u64_shr") ["a", "b"]
      (qualifyExprF F u64ShrFn.body))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shr") [wa, wb] h r h') :
    h' = h ∧ isU64Val (a >>> (b % 64)) r :=
  eval_u64_shr_of_contracts fc lib hfn
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_divmod_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_sub_borrow_56 fc hbc hsub hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_pow_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hloop hpow hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_mul_56 fc hbc hsplit hu24 hu56 hmul hx hy e)
    hwa hwb ev

set_option maxHeartbeats 400000 in
/-- Contract-parameterized soundness of `Prog::u64_shl`: exact 64-bit left shift
`(a <<< (b % 64)) % 2^64` via 32+32 split. -/
theorem eval_u64_shl_of_contracts {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (lib : U32LibraryContracts world)
    (hfn : WorldHasFn world (Lower.qualified "u64_shl") ["a", "b"] (qualifyExprF F u64ShlFn.body))
    (hdivmod : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "divmod_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ 0 < y ∧ r = .tuple [.field ((x / y : Nat) : F), .field ((x % y : Nat) : F)])
    (hsub : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((x - y : Nat) : F), .field (if y ≤ x then 1 else 0)])
    (hpow : ∀ x y h r h', x < natLimit → y < natLimit →
      EvalFn world (Lower.qualified "pow_56") [.field (x : F), .field (y : F)] h r h' →
      h' = h ∧ x ^ y < natLimit ∧ r = .field ((x ^ y : Nat) : F))
    (hu32Mul : ∀ x y wx wy h r h', isU32Word x wx → isU32Word y wy →
      EvalFn world (Lower.qualified "u32_mul") [wx, wy] h r h' →
      h' = h ∧ isU32Word ((x * y) % U32.base) r)
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shl") [wa, wb] h r h') :
    h' = h ∧ isU64Val ((a <<< (b % 64)) % U64.base) r := by
  have u32 := u32Contracts_of_lib lib
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlain_u64ShlFn) ev
  rw [body_u64ShlFn] at body
  simp only [u32ToFieldE', Lower.letE, Lower.matchE, callE, Lower.subE,
    Lower.litE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    List.zip_cons_cons, List.zip_nil_right,
    show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
    show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
    show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "UInt32::add" = "UInt32::add" from rfl,
    show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
    show qualifyName "sub_borrow_56" = Lower.qualified "sub_borrow_56" from rfl,
    show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
    show qualifyName "u32_mul" = Lower.qualified "u32_mul" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    Nat.cast_zero, Nat.cast_one] at body
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hwa
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwb
  have hbmod : b0 % 64 = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 64 := by unfold U64.pack; omega
  -- 1. `s = UInt8::to_field b[0]`
  obtain ⟨vs, _, evs, k1⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨vi, _, evi, cu8⟩ := Gadgets.evalExpr_call1_inv evs
  obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) evi
  obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8
  -- 2. `(_, k) = divmod_56(s, 64)`
  obtain ⟨_, vk, _, evdm, k2⟩ := TypedGadgets.evalExpr_let_wild_tuple2_inv k1
  obtain ⟨vs', v64, _, _, evs', ev64, cdm⟩ := Gadgets.evalExpr_call2_inv evdm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evs'
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev64
  obtain ⟨rfl, _, hdmEq⟩ := hdivmod b0 64 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cdm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmEq
  obtain ⟨_, rfl⟩ := hdmEq
  set k := b0 % 64
  have hkLt : k < 64 := Nat.mod_lt b0 (by decide)
  -- 3. `match k { 0 => a, _ => ... }`
  obtain ⟨vk', _, evk', hbr0⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk'
  rcases hbr0 with ⟨hk0F, hretA⟩ | ⟨hkNe0F, k3⟩
  · have hk0 : k = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
      (by simpa using Value.field.inj hk0F)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) hretA
    rw [← hbmod, hk0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7)]
    exact ⟨rfl, a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩
  · have hkPos : 0 < k := by
      by_contra hle; apply hkNe0F
      have : k = 0 := by omega
      simp [this]
    -- `alo`, `ahi`, `lo`
    obtain ⟨valo, _, evalo, k4⟩ := Gadgets.evalExpr_let_bind_inv k3
    obtain ⟨varr1, _, evarr1, cfb1⟩ := Gadgets.evalExpr_call1_inv evalo
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e3
    have hloW : isU32Word (U32.pack a0 a1 a2 a3)
        (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
      ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cfb1
    obtain ⟨vahi, _, evahi, k5⟩ := Gadgets.evalExpr_let_bind_inv k4
    obtain ⟨varr2, _, evarr2, cfb2⟩ := Gadgets.evalExpr_call1_inv evahi
    obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e4
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e5
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e6
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e7
    have hhiW : isU32Word (U32.pack a4 a5 a6 a7)
        (.tuple [.field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :=
      ⟨a4, a5, a6, a7, ha4, ha5, ha6, ha7, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hhiW cfb2
    obtain ⟨vlo, _, evlo, k6⟩ := Gadgets.evalExpr_let_bind_inv k5
    obtain ⟨rfl, rfl⟩ := evalExpr_u32ToField_var u32 hloW (by simp) evlo
    set lo := U32.pack a0 a1 a2 a3
    set hi := U32.pack a4 a5 a6 a7
    have hloLt : lo < U32.base := U32.pack_lt ha0 ha1 ha2 ha3
    -- `(ksub, ge32) = sub_borrow_56(k, 32)`
    obtain ⟨vksub, vge32, _, evsb, k7⟩ := Gadgets.evalExpr_let_tuple2_inv k6
    obtain ⟨vk1, v32, _, _, evk1, ev32, csb⟩ := Gadgets.evalExpr_call2_inv evsb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk1
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32
    obtain ⟨rfl, hsbEq⟩ := hsub k 32 _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) csb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsbEq
    obtain ⟨rfl, rfl⟩ := hsbEq
    obtain ⟨vg', _, evg', hbrGe⟩ := TypedGadgets.evalExpr_match_lit_wild_inv k7
    obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evg'
    by_cases hge32 : 32 ≤ k
    · simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨_, kGe⟩ | ⟨hne1, _⟩
      · -- `k ≥ 32`: `p = pow_56(2, k - 32)`, `bh = to_bytes(u32_mul(alo, from_field p))`
        obtain ⟨vp, _, evp, kg1⟩ := Gadgets.evalExpr_let_bind_inv kGe
        obtain ⟨v2, vks, _, _, ev2, evks, cpow⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evks
        obtain ⟨rfl, hpowLt, rfl⟩ := hpow 2 (k - 32) _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow
        obtain ⟨vbh, _, evbh, kg2⟩ := Gadgets.evalExpr_let_bind_inv kg1
        obtain ⟨vmul, _, evmul, ctb⟩ := Gadgets.evalExpr_call1_inv evbh
        obtain ⟨valo', vpf, _, _, evalo', evpf, cmul⟩ := Gadgets.evalExpr_call2_inv evmul
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evalo'
        obtain ⟨vp', _, evp', cff⟩ := Gadgets.evalExpr_call1_inv evpf
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp'
        obtain ⟨pn, hpnLt, hpFeq, hpnW, rfl⟩ := lib.from_field _ _ _ _ cff
        have hpLt32 : 2 ^ (k - 32) < U32.base :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : k - 32 ≤ 31)) (by decide)
        have hpEq : 2 ^ (k - 32) = pn :=
          fc.natCast_inj56 (lt_trans hpLt32 (by decide)) (lt_trans hpnLt (by decide))
            (by simpa [Nat.cast_pow, Nat.cast_ofNat] using Value.field.inj hpFeq)
        subst hpEq
        obtain ⟨rfl, hmulW⟩ := hu32Mul lo (2 ^ (k - 32)) _ _ _ _ _ hloW hpnW cmul
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hmulW ctb
        obtain ⟨c4, c5, c6, c7, hc4, hc5, hc6, hc7, hcPack, rfl⟩ := hmulW
        -- `(z0, _) = UInt8::from_fields(0, 0)`
        obtain ⟨vz0, _, _, evz0, kg3⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kg2
        obtain ⟨v0a, v0b, _, _, ev0a, ev0b, cz0⟩ := Gadgets.evalExpr_call2_inv evz0
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := lib.u8_from_fields _ _ _ _ _ cz0
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        -- Final array `[z0, z0, z0, z0, bh[0..3]]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kg3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er7
        refine ⟨rfl, 0, 0, 0, 0, c4, c5, c6, c7,
          by decide, by decide, by decide, by decide, hc4, hc5, hc6, hc7, ?_, by simp⟩
        rw [← hbmod, u64_pack_split32, ← u64_shl_ge32 hge32, hcPack, u64_pack_split32]
        unfold U32.pack; omega
      · exact False.elim (hne1 rfl)
    · have hlt32 : k < 32 := by omega
      simp only [hge32, ↓reduceIte] at hbrGe
      rcases hbrGe with ⟨h01, _⟩ | ⟨_, kLt⟩
      · exact False.elim (zero_ne_one (Value.field.inj h01))
      · -- `0 < k < 32`
        obtain ⟨vp, _, evp, kl1⟩ := Gadgets.evalExpr_let_bind_inv kLt
        obtain ⟨v2, vk2, _, _, ev2, evk2, cpow1⟩ := Gadgets.evalExpr_call2_inv evp
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk2
        obtain ⟨rfl, hpLt, rfl⟩ := hpow 2 k _ _ _ (by unfold natLimit; omega) (by unfold natLimit; omega) cpow1
        obtain ⟨vpc, _, evpc, kl2⟩ := Gadgets.evalExpr_let_bind_inv kl1
        obtain ⟨v2', vsub, _, _, ev2', evsub, cpow2⟩ := Gadgets.evalExpr_call2_inv evpc
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev2'
        obtain ⟨v32', vk3, _, ev32', evk3, hsubBin⟩ := Gadgets.evalExpr_binary_inv evsub
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev32'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evk3
        simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
        have hcastSub : ((32 : Nat) : F) - (k : F) = ((32 - k : Nat) : F) :=
          (Nat.cast_sub (Nat.le_of_lt hlt32)).symm
        obtain ⟨rfl, hpcLt, rfl⟩ := hpow 2 (32 - k) _ _ _ (by unfold natLimit; omega)
          (by unfold natLimit; omega) (by rw [hcastSub] at cpow2; exact cpow2)
        -- `(carry, _) = divmod_56(lo, pcomp)`
        obtain ⟨vcar, _, _, evdmCar, kl3⟩ := Gadgets.evalExpr_let_tuple2_wild_inv kl2
        obtain ⟨vlo', vpc', _, _, evlo', evpc', cdmCar⟩ := Gadgets.evalExpr_call2_inv evdmCar
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evlo'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpc'
        obtain ⟨rfl, _, hdmCarEq⟩ := hdivmod lo (2 ^ (32 - k)) _ _ _ (lt_trans hloLt (by decide)) hpcLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmCar)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmCarEq
        obtain ⟨rfl, _⟩ := hdmCarEq
        -- `pu = UInt32::from_field p`
        obtain ⟨vpu, _, evpu, kl4⟩ := Gadgets.evalExpr_let_bind_inv kl3
        obtain ⟨vp', _, evp', cffP⟩ := Gadgets.evalExpr_call1_inv evpu
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evp'
        obtain ⟨pn, hpnLt, hpFeq, hpuW, rfl⟩ := lib.from_field _ _ _ _ cffP
        have hpLt32 : 2 ^ k < U32.base :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 31)) (by decide)
        have hpEq : 2 ^ k = pn :=
          fc.natCast_inj56 (lt_trans hpLt32 (by decide)) (lt_trans hpnLt (by decide))
            (by simpa [Nat.cast_pow, Nat.cast_ofNat] using Value.field.inj hpFeq)
        subst hpEq
        -- `reslo = u32_mul(alo, pu)`
        obtain ⟨vreslo, _, evreslo, kl5⟩ := Gadgets.evalExpr_let_bind_inv kl4
        obtain ⟨valo', vpu1, _, _, evalo', evpu1, cmulLo⟩ := Gadgets.evalExpr_call2_inv evreslo
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evalo'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpu1
        obtain ⟨rfl, hresLoW⟩ := hu32Mul lo (2 ^ k) _ _ _ _ _ hloW hpuW cmulLo
        -- `reshi = UInt32::add(u32_mul(ahi, pu), UInt32::from_field carry)`
        obtain ⟨vreshi, _, evreshi, kl6⟩ := Gadgets.evalExpr_let_bind_inv kl5
        obtain ⟨vmhi, vcarw, _, _, evmhi, evcarw, caddHi⟩ := Gadgets.evalExpr_call2_inv evreshi
        obtain ⟨vahi', vpu2, _, _, evahi', evpu2, cmulHi⟩ := Gadgets.evalExpr_call2_inv evmhi
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evahi'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evpu2
        obtain ⟨rfl, hmhiW⟩ := hu32Mul hi (2 ^ k) _ _ _ _ _ hhiW hpuW cmulHi
        obtain ⟨vcar', _, evcar', cffCar⟩ := Gadgets.evalExpr_call1_inv evcarw
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evcar'
        obtain ⟨cn, hcnLt, hcFeq, hcarW, rfl⟩ := lib.from_field _ _ _ _ cffCar
        have hcarLt : lo / 2 ^ (32 - k) < U32.base := lt_of_le_of_lt (Nat.div_le_self _ _) hloLt
        have hcarEq : lo / 2 ^ (32 - k) = cn :=
          fc.natCast_inj56 (lt_trans hcarLt (by decide)) (lt_trans hcnLt (by decide)) (Value.field.inj hcFeq)
        subst hcarEq
        obtain ⟨hresHiW, rfl⟩ := lib.add _ _ _ _ _ _ _ hmhiW hcarW caddHi
        -- `bl = to_bytes reslo`, `bh = to_bytes reshi`
        obtain ⟨vbl, _, evbl, kl7⟩ := Gadgets.evalExpr_let_bind_inv kl6
        obtain ⟨vrl', _, evrl', ctbL⟩ := Gadgets.evalExpr_call1_inv evbl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrl'
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hresLoW ctbL
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcLoPack, rfl⟩ := hresLoW
        obtain ⟨vbh, _, evbh, kl8⟩ := Gadgets.evalExpr_let_bind_inv kl7
        obtain ⟨vrh', _, evrh', ctbH⟩ := Gadgets.evalExpr_call1_inv evbh
        obtain ⟨rfl, rfl⟩ := evalExpr_var_find (by simp; rfl) evrh'
        obtain ⟨rfl, rfl⟩ := lib.to_bytes _ _ _ _ _ hresHiW ctbH
        obtain ⟨c4, c5, c6, c7, hc4, hc5, hc6, hc7, hcHiPack, rfl⟩ := hresHiW
        -- Final array `[bl[0..3], bh[0..3]]`
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := Gadgets.evalExpr_array8_inv kl8
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er0
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er1
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er2
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er3
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er4
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er5
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er6
        obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u32 (by simp; rfl) (by simp; rfl) er7
        refine ⟨rfl, c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, rfl⟩
        rw [← hbmod, u64_pack_split32, ← u64_shl_lt32 hkPos hlt32, hcLoPack, hcHiPack, u64_pack_split32]

/-- Operational soundness of `Prog::u64_shl` directly from `WorldHasFn` bindings. -/
theorem eval_u64_shl {world : World F} {usePair : Bool}
    (fc : TypedGadgets.FieldCompatible64 F) (hbc : TypedGadgets.ByteCheckSpec world usePair)
    (lib : U32LibraryContracts world)
    (hsplit : WorldHasFn world (Lower.qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (Lower.qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (Lower.qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hsub : WorldHasFn world (Lower.qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (Lower.qualified "mul_56") ["x", "y"]
      (qualifyExprF F mul56Fn.body))
    (hdivmod : WorldHasFn world (Lower.qualified "divmod_56") ["x", "y"]
      (qualifyExprF F divmod56Fn.body))
    (hloop : WorldHasFn world (Lower.qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (Lower.qualified "pow_56") ["base", "exp"]
      (qualifyExprF F pow56Fn.body))
    (hu32Mul : WorldHasFn world (Lower.qualified "u32_mul") ["a", "b"]
      (qualifyExprF F u32MulFn.body))
    (hfn : WorldHasFn world (Lower.qualified "u64_shl") ["a", "b"]
      (qualifyExprF F u64ShlFn.body))
    {a b : Nat} {wa wb r : SourceValue F} {h h' : Heap F}
    (hwa : isU64Val a wa) (hwb : isU64Val b wb)
    (ev : EvalFn world (Lower.qualified "u64_shl") [wa, wb] h r h') :
    h' = h ∧ isU64Val ((a <<< (b % 64)) % U64.base) r :=
  eval_u64_shl_of_contracts fc lib hfn
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_divmod_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_sub_borrow_56 fc hbc hsub hx hy e)
    (fun _ _ _ _ _ hx hy e => TypedGadgets.eval_pow_56 fc hbc hsplit hu24 hu56 hsub hmul hdivmod hloop hpow hx hy e)
    (fun _ _ _ _ _ _ _ hx hy e => TypedBackward.eval_u32_mul fc (u32Contracts_of_lib lib) hu32Mul hx hy e)
    hwa hwb ev

/-- Soundness of `u32LitExpr n`: produces the `UInt32::U32` word for `n % 2^32`. -/
theorem eval_u32LitExpr {world : World F} (fc : TypedGadgets.FieldCompatible64 F)
    (lib : U32LibraryContracts world) {d : Nat} {locals : Environment F Nat}
    {n : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (u32LitExpr n)) h r h') :
    isU32Word (n % U32.base) r ∧ h' = h := by
  have evE := ev.toEvalExpr
  simp only [u32LitExpr, callE, Lower.litE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt32::from_fields" = "UInt32::from_fields" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at evE
  obtain ⟨varr, _, evarr, cff⟩ := Gadgets.evalExpr_call1_inv evE
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e3
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, eq0, eq1, eq2, eq3, hres, rfl⟩ :=
    lib.from_fields _ _ _ _ _ _ _ cff
  have mLt : ∀ x, x < 256 → x < natLimit := fun x hx => by unfold natLimit; omega
  have h0 : (n % 2 ^ 32) % 256 = b0 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb0) (Value.field.inj eq0)
  have h1 : ((n % 2 ^ 32) / 256) % 256 = b1 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb1) (Value.field.inj eq1)
  have h2 : ((n % 2 ^ 32) / 65536) % 256 = b2 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb2) (Value.field.inj eq2)
  have h3 : ((n % 2 ^ 32) / 16777216) % 256 = b3 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb3) (Value.field.inj eq3)
  subst h0 h1 h2 h3
  have hpack : U32.pack ((n % 2 ^ 32) % 256) (((n % 2 ^ 32) / 256) % 256)
      (((n % 2 ^ 32) / 65536) % 256) (((n % 2 ^ 32) / 16777216) % 256) = n % U32.base := by
    have hlt := Nat.mod_lt n (by decide : 0 < 2 ^ 32)
    unfold U32.pack U32.base; omega
  rw [hpack] at hres
  exact ⟨hres, rfl⟩

/-- Soundness of `u64LitExpr n`: produces the `UInt64::U64` word for `n % 2^64`. -/
theorem eval_u64LitExpr {world : World F} (fc : TypedGadgets.FieldCompatible64 F)
    (u64Extra : Gadgets.U64ExtraContracts world) {d : Nat} {locals : Environment F Nat}
    {n : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (u64LitExpr n)) h r h') :
    isU64Val (n % U64.base) r ∧ h' = h := by
  have evE := ev.toEvalExpr
  simp only [u64LitExpr, callE, Lower.litE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt64::from_fields" = "UInt64::from_fields" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at evE
  obtain ⟨varr, _, evarr, cff⟩ := Gadgets.evalExpr_call1_inv evE
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := Gadgets.evalExpr_array8_inv evarr
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e3
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e4
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e5
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e6
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, _, hres, rfl⟩ :=
    u64Extra.from_fields _ _ _ _ _ _ _ _ _ _ _ cff
  have mLt : ∀ x, x < 256 → x < natLimit := fun x hx => by unfold natLimit; omega
  have h0 : (n % 2 ^ 64) % 256 = b0 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb0) (Value.field.inj eq0)
  have h1 : ((n % 2 ^ 64) / 256) % 256 = b1 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb1) (Value.field.inj eq1)
  have h2 : ((n % 2 ^ 64) / 65536) % 256 = b2 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb2) (Value.field.inj eq2)
  have h3 : ((n % 2 ^ 64) / 16777216) % 256 = b3 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb3) (Value.field.inj eq3)
  have h4 : ((n % 2 ^ 64) / 4294967296) % 256 = b4 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb4) (Value.field.inj eq4)
  have h5 : ((n % 2 ^ 64) / 1099511627776) % 256 = b5 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb5) (Value.field.inj eq5)
  have h6 : ((n % 2 ^ 64) / 281474976710656) % 256 = b6 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb6) (Value.field.inj eq6)
  have h7 : ((n % 2 ^ 64) / 72057594037927936) % 256 = b7 :=
    fc.natCast_inj56 (mLt _ (Nat.mod_lt _ (by decide))) (mLt _ hb7) (Value.field.inj eq7)
  subst h0 h1 h2 h3 h4 h5 h6 h7
  have hpack : U64.pack ((n % 2 ^ 64) % 256) (((n % 2 ^ 64) / 256) % 256)
      (((n % 2 ^ 64) / 65536) % 256) (((n % 2 ^ 64) / 16777216) % 256)
      (((n % 2 ^ 64) / 4294967296) % 256) (((n % 2 ^ 64) / 1099511627776) % 256)
      (((n % 2 ^ 64) / 281474976710656) % 256) (((n % 2 ^ 64) / 72057594037927936) % 256) =
      n % U64.base := by
    have hlt := Nat.mod_lt n (by decide : 0 < 2 ^ 64)
    unfold U64.pack U64.base; omega
  rw [hpack] at hres
  exact ⟨hres, rfl⟩

end WordGadgets

/-! ## Word-Capable Coercions & Operand Lowering (`coerceE`, `tArgE`) -/

section WordCoerceAndArgs

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tLift (throw msg)`: impossible to succeed. -/
theorem tLift_throw_false {α : Type} {fL : Except String α → TLowerM α}
    {msg : String} {st st' : TState} {a : α}
    (h : fL (throw msg) st = .ok (a, st'))
    (hf : ∀ r s, fL r s = match r with | .ok x => .ok (x, s) | .error e => .error e := by intros; rfl) : False := by
  rw [hf] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tMark u`: records the demand update and keeps `nextLocal`. -/
theorem tMark_ok_inv {fM : (Demand → Demand) → TLowerM Unit}
    {u : Demand → Demand} {st st' : TState} {x : Unit}
    (h : fM u st = .ok (x, st'))
    (hf : ∀ g s, fM g s = .ok ((), { s with demand := g s.demand }) := by intros; rfl) :
    st' = { st with demand := u st.demand } := by
  rw [hf] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tMark u` bundled with `DemandLe`. -/
theorem tMark_demandLe {fM : (Demand → Demand) → TLowerM Unit}
    {u : Demand → Demand} {st st' : TState} {x : Unit}
    (h : fM u st = .ok (x, st'))
    (hf : ∀ g s, fM g s = .ok ((), { s with demand := g s.demand }) := by intros; rfl)
    (hu : TypedBackward.DemandLe st.demand (u st.demand) := by
      constructor <;> intro hd <;> first | exact hd | rfl) :
    st' = { st with demand := u st.demand } ∧ TypedBackward.DemandLe st.demand st'.demand := by
  have hs := tMark_ok_inv h hf
  exact ⟨hs, hs ▸ hu⟩

omit [Field F] [DecidableEq F] in
/-- Monadic step inversion for `tFreshLocal`. -/
theorem tFreshLocal_ok_inv {fF : TLowerM String} {st st' : TState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hf : ∀ s, fF s = .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 }) := by intros; rfl) :
    nm = Lower.localName st.nextLocal ∧ st' = { st with nextLocal := st.nextLocal + 1 } := by
  rw [hf] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `ValOk` bound for any shape mapped to `.w32` by `repOf`. -/
private theorem valOk_w32_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : IxCC.Shape.Shape} {v : IxCC.Fir.Val}
    (hrep : repOf P cert feat s = .w32)
    (hv : IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc s v) :
    ∃ n, n < U32.base ∧ v = .lit (.nat n) := by
  cases s with
  | word w =>
    cases w <;> simp [repOf] at hrep
    cases hv with
    | word hlt => exact ⟨_, by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using hlt, rfl⟩
  | natLt b =>
    simp only [repOf] at hrep
    by_cases h1 : feat.usesW32 = true ∧ b = 2 ^ 32
    · obtain ⟨_, hb⟩ := h1; subst hb
      cases hv with
      | natLt hlt => exact ⟨_, hlt, rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, h1, ↓reduceIte] at hrep
      by_cases h2 : feat.usesW64 = true ∧ b = 2 ^ 64
      · simp [h2] at hrep
      · simp only [h2, ↓reduceIte] at hrep
        by_cases h3 : b ≤ natLimit <;> simp [h3] at hrep
  | «enum» _ | data _ =>
    simp only [repOf] at hrep; split at hrep <;> cases hrep
  | _ => simp [repOf] at hrep

/-- `ValOk` bound for any shape mapped to `.w64` by `repOf`. -/
private theorem valOk_w64_bound {P : Program} {cert : ShapeCert} {feat : Features}
    {s : IxCC.Shape.Shape} {v : IxCC.Fir.Val}
    (hrep : repOf P cert feat s = .w64)
    (hv : IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc s v) :
    ∃ n, n < U64.base ∧ v = .lit (.nat n) := by
  cases s with
  | word w =>
    cases w <;> simp [repOf] at hrep
    cases hv with
    | word hlt => exact ⟨_, by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using hlt, rfl⟩
  | natLt b =>
    simp only [repOf] at hrep
    by_cases h1 : feat.usesW32 = true ∧ b = 2 ^ 32
    · simp [h1] at hrep
    · simp only [Bool.and_eq_true, beq_iff_eq, h1, ↓reduceIte] at hrep
      by_cases h2 : feat.usesW64 = true ∧ b = 2 ^ 64
      · obtain ⟨_, hb⟩ := h2; subst hb
        cases hv with
        | natLt hlt => exact ⟨_, hlt, rfl⟩
      · simp only [h2, ↓reduceIte] at hrep
        by_cases h3 : b ≤ natLimit <;> simp [h3] at hrep
  | «enum» _ | data _ =>
    simp only [repOf] at hrep; split at hrep <;> cases hrep
  | _ => simp [repOf] at hrep

/-- Lightweight target-range condition for numeric/word/obj coercions (does NOT require a
`Shape` witness for word targets, and is unconditionally `True` on `.nat natLimit`!). -/
def CoerceTargetOkWord (toR : Rep) (v : IxCC.Fir.Val) : Prop :=
  match toR, v with
  | .nat b, .lit (.nat n) => n < natLimit → b < natLimit → n < b
  | .w8, .lit (.nat n) => n < 256
  | .w16, .lit (.nat n) => n < 65536
  | .w32, .lit (.nat n) => n < U32.base
  | _, _ => True

/-- Every `TypedBackward.CoerceTargetOk` implies `CoerceTargetOkWord` unconditionally! -/
theorem coerceTargetOk_toWord {P : Program} {cert : ShapeCert} {feat : Features}
    {toR : Rep} {v : IxCC.Fir.Val}
    (h : TypedBackward.CoerceTargetOk P cert feat toR v) :
    CoerceTargetOkWord toR v := by
  cases toR with
  | nat b =>
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        intro hnLim _
        exact lt_of_lt_of_le (h.nat_bound hnLim) (Nat.min_le_left _ _)
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w8 =>
    cases v with
    | lit l =>
      cases l with
      | nat n => exact h.w8_bound
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w16 =>
    cases v with
    | lit l =>
      cases l with
      | nat n => exact h.w16_bound
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w32 =>
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        rcases h with h1 | h2 | ⟨s, hrep, hv⟩
        · cases h1
        · cases h2
        · obtain ⟨m, hm, heq⟩ := valOk_w32_bound hrep hv
          cases heq; exact hm
      | str _ => trivial
    | erased | ctor _ _ => trivial
  | w64 => trivial
  | irr | «enum» _ | data _ | obj => trivial

/-- Truncating coercion `coerceE cx .w64 .w32 e`: extracts the low 4 bytes, producing
`isU32Word (n % U32.base) r` for ANY 64-bit input `n < 2^64` (used by `.w32 .ofNat` and
`.w64 (.convert .w32)` as well as general `.w64 → .w32` coercion). -/
theorem eval_coerceE_w64_to_w32_mod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (ww : WordWorld P cert sched lp world)
    {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Nat → Prop}
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } .w64 .w32 e st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ n, Q n ∧ isU64Val n w0 ∧ Heap.Extends h hm) :
    ∃ n, Q n ∧ isU32Word (n % U32.base) r ∧ Heap.Extends h h' := by
  unfold coerceE at hco
  simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
  obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
  have hs1 := tMark_ok_inv hm1; subst hs1
  obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
  obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  have hu64Tier : lp.tier = .u64 :=
    TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
  have lib := ww.u32Lib (Or.inr hu64Tier)
  simp only [Lower.letE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evE0 hmp evB0 =>
    simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp
    obtain ⟨rfl⟩ := hmp
    obtain ⟨n, hQn, hw0, ext1⟩ := he _ _ evE0
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hw0
    have evBE := evB0.toEvalExpr
    obtain ⟨varr, _, evarr, cfb⟩ := Gadgets.evalExpr_call1_inv evBE
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evarr
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_index_var_u64 (by simp; rfl) (by simp; rfl) e3
    have hloW : isU32Word (U32.pack b0 b1 b2 b3)
        (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
      ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cfb
    have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % U32.base = U32.pack b0 b1 b2 b3 := by
      rw [u64_pack_split32, Nat.mul_comm U32.base, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (U32.pack_lt hb0 hb1 hb2 hb3)]
    exact ⟨_, hQn, hmod ▸ hloW, ext1⟩

/-- Helper: `isNumericRep r` holds for `.nat _`, `.w8`, `.w16`, `.w32`, `.w64`. -/
def isNumericRep : Rep → Bool
  | .nat _ | .w8 | .w16 | .w32 | .w64 => true
  | _ => false

/-- Word-capable backward soundness of `TypedLower.coerceE` whenever either `fromR` or `toR` is
numeric (`.nat _`, `.w8`, `.w16`, `.w32`, `.w64`) — covers ALL word/nat/obj coercions including
`.w32` and `.w64` with ZERO `isNatCoreRep`/`datasNatCoreReps` restriction! -/
theorem eval_coerceE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (ww : WordWorld P cert sched lp world)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : IxCC.Fir.Val → Prop}
    (hnum : isNumericRep fromR = true ∨ isNumericRep toR = true)
    (hu32Tier : (fromR = .w32 ∨ toR = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ TVR P cert (scanFeatures P) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → CoerceTargetOkWord toR v) :
    ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' toR v r ∧ Heap.Extends h h' := by
  by_cases hEq : (fromR == toR) = true
  · have hEq' : fromR = toR := beq_iff_eq.mp hEq
    subst hEq'
    rw [coerceE_same hco] at ev
    exact he r h' ev
  · unfold coerceE at hco
    simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco
    -- Helper to discharge `u32ToFieldE e` -> `.field (n : F)` with `n < U32.base`
    have u32ToField_step : ∀ {r0 h0'},
        EvalExprN world dDepth [] locals (qualifyExprF F (u32ToFieldE' e)) h r0 h0' →
        fromR = .w32 →
        ∃ n, Q (.lit (.nat n)) ∧ n < U32.base ∧ r0 = .field (n : F) ∧ Heap.Extends h h0' := by
      intro r0 h0' evU hf
      subst hf
      have lib := ww.u32Lib (hu32Tier (Or.inl rfl))
      simp only [u32ToFieldE', callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, vc, h1, _, evC, calCf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨_, vw, h0, _, evW, calC⟩ := TypedBackward.evalExprN_call1_inv evC
      obtain ⟨v, hvQ, htvr, ext⟩ := he vw h0 evW
      obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
      obtain ⟨rfl, rfl⟩ := lib.compact n vw h0 vc h1 hnw calC.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.compact_field _ h1 r0 h0' calCf.toEvalFn
      exact ⟨n, hvQ, isU32Word_lt hnw, rfl, ext⟩
    -- Helper to discharge `u32_of_field e` when `fromR` is a field-nat rep
    have u32OfField_step : ∀ (evU : EvalExprN world dDepth [] locals (qualifyExprF F (callE "u32_of_field" [e])) h r h'),
        (∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
          ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ w0 = .field (n : F) ∧ Heap.Extends h hm) →
        toR = .w32 →
        lp.demand.needU32OfField = true →
        ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' .w32 v r ∧ Heap.Extends h h' := by
      intro evU hfield ht hneed
      subst ht
      have lib := ww.u32Lib (hu32Tier (Or.inr rfl))
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, w0, hm, _, ev0, calOf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨n, hQn, hnLt, rfl, ext⟩ := hfield w0 hm ev0
      obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc (u32Contracts_of_lib lib)
        (hasU32OfField ww.lw hneed) hnLt calOf.toEvalFn
      have hn32 : n < U32.base := hTarget _ hQn
      rw [Nat.mod_eq_of_lt hn32] at hres
      exact ⟨.lit (.nat n), hQn, .w32 hres, ext⟩
    -- Helper to discharge `UInt64::from_field e'`
    have u64FromField_step : ∀ {e' : Lower.Expr},
        EvalExprN world dDepth [] locals (qualifyExprF F (callE "UInt64::from_field" [e'])) h r h' →
        (∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e') h w0 hm →
          ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ w0 = .field (n : F) ∧ Heap.Extends h hm) →
        lp.demand.needU64Bitwise = true →
        ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' .w64 v r ∧ Heap.Extends h h' := by
      intro e' evU hfield hneed
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered hneed
      have u64 := ww.lw.u64 hu64
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, w0, hm, _, ev0, calFf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨n, hQn, hnLt, rfl, ext⟩ := hfield w0 hm ev0
      obtain ⟨m, hmLt, hfeq, hu, rfl⟩ := u64.from_field _ _ _ _ calFf.toEvalFn
      have hnm : n = m := fc.natCast_inj56 hnLt hmLt (Value.field.inj hfeq)
      subst hnm
      exact ⟨.lit (.nat n), hQn, .w64 hu, ext⟩
    -- Helper to discharge `UInt64::to_field e`
    have u64ToField_step : ∀ (evU : EvalExprN world dDepth [] locals (qualifyExprF F (callE "UInt64::to_field" [e])) h r h'),
        fromR = .w64 → lp.demand.needU64Bitwise = true →
        ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ r = .field (n : F) ∧ Heap.Extends h h' := by
      intro evU hf hneed
      subst hf
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered hneed
      have u64 := ww.lw.u64 hu64
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evU
      obtain ⟨_, w0, hm, _, ev0, calTf⟩ := TypedBackward.evalExprN_call1_inv evU
      obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
      obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
      obtain ⟨hnLt, rfl, rfl⟩ := u64.to_field n w0 hm r h' hnw calTf.toEvalFn
      exact ⟨n, hvQ, hnLt, rfl, ext⟩
    -- Helper to extract field-nat from `.nat a`, `.w8`, `.w16`
    have fieldNat_of_he : ∀ (hr : fromR.isFieldNat = true) w0 hm,
        EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
        ∃ n, Q (.lit (.nat n)) ∧ n < natLimit ∧ w0 = .field (n : F) ∧ Heap.Extends h hm := by
      intro hr w0 hm ev0
      obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
      cases htvr with
      | nat hlt => exact ⟨_, hvQ, lt_of_lt_of_le hlt (Nat.min_le_right _ _), rfl, ext⟩
      | w8 hlt => exact ⟨_, hvQ, by unfold natLimit; omega, rfl, ext⟩
      | w16 hlt => exact ⟨_, hvQ, by unfold natLimit; omega, rfl, ext⟩
      | _ => cases hr
    have mkNatTarget : ∀ {b n : Nat}, toR = .nat b → Q (.lit (.nat n)) →
        n < natLimit → n < min b natLimit := by
      intro b n ht hQn hnLim
      subst ht
      by_cases hlt : b < natLimit
      · exact lt_min (hTarget _ hQn hnLim hlt) hnLim
      · rw [Nat.min_eq_right (Nat.le_of_not_lt hlt)]; exact hnLim
    -- Case split on `(fromR, toR)`
    cases fromR <;> cases toR <;> try (simp at hEq) <;> dsimp only at hco
    · -- irr, nat
      exact False.elim (tLift_throw_false hco)
    · -- irr, w8
      exact False.elim (tLift_throw_false hco)
    · -- irr, w16
      exact False.elim (tLift_throw_false hco)
    · -- irr, w32
      exact False.elim (tLift_throw_false hco)
    · -- irr, w64
      exact False.elim (tLift_throw_false hco)
    · -- irr, enum
      simp [isNumericRep] at hnum
    · -- irr, data
      simp [isNumericRep] at hnum
    · -- irr, obj
      simp [isNumericRep] at hnum
    · -- nat a, irr
      exact False.elim (tLift_throw_false hco)
    · -- nat a, nat b
      split at hco <;>
        (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
         obtain ⟨rfl, rfl⟩ := hco
         obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
         cases htvr with | nat hlt =>
           exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ (lt_of_lt_of_le hlt (Nat.min_le_right _ _))), ext⟩)
    · -- nat a, w8
      rename_i a
      split at hco
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
        cases htvr with | nat hlt => exact ⟨_, hvQ, .w8 (by omega), ext⟩
      · obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
        have hs1 := tMark_ok_inv hm1; subst hs1
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hneed56 := hdem.needCheckU56 rfl
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered (by simp [hneed56])
        simp only [Lower.letE, Lower.seqE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "check_u8" = Lower.qualified "check_u8" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        cases ev with
        | letValue evE0 hmp evB0 =>
          simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp; subst hmp
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ _ evE0
          cases htvr with
          | nat hlt =>
            cases evB0 with
            | letValue evChk hmpW evRet =>
              obtain ⟨_, vx, hm2, _, evX, calChk⟩ := TypedBackward.evalExprN_call1_inv evChk
              obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
              simp at hlx; subst hlx
              obtain ⟨_, rfl, m, hm256, hfeq⟩ := TypedGadgets.eval_check_u8 (ww.lw.byteCheck hneNone)
                (ww.lw.hasCheckU8 (Or.inl hneed56)) calChk.toEvalFn
              have hnEq : _ = m := fc.natCast_inj56 (lt_of_lt_of_le hlt (Nat.min_le_right _ _))
                (by unfold natLimit; omega) (Value.field.inj hfeq)
              subst hnEq
              simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmpW; subst hmpW
              obtain ⟨hlr, rfl⟩ := evalExprN_var_inv evRet
              simp at hlr; subst hlr
              exact ⟨_, hvQ, .w8 hm256, ext1⟩
    · -- nat a, w16
      rename_i a
      split at hco
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
        cases htvr with | nat hlt => exact ⟨_, hvQ, .w16 (by omega), ext⟩
      · obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
        have hs1 := tMark_ok_inv hm1; subst hs1
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hneed16 := hdem.needCheckU16 rfl
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered (by simp [hneed16])
        simp only [Lower.letE, Lower.seqE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "check_u16" = Lower.qualified "check_u16" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        cases ev with
        | letValue evE0 hmp evB0 =>
          simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp; subst hmp
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ _ evE0
          cases htvr with
          | nat hlt =>
            cases evB0 with
            | letValue evChk hmpW evRet =>
              obtain ⟨_, vx, hm2, _, evX, calChk⟩ := TypedBackward.evalExprN_call1_inv evChk
              obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
              simp at hlx; subst hlx
              obtain ⟨_, rfl, m, hm65, hfeq⟩ := TypedGadgets.eval_check_u16 (ww.lw.byteCheck hneNone)
                (ww.lw.hasCheckU16 hneed16) calChk.toEvalFn
              have hnEq : _ = m := fc.natCast_inj56 (lt_of_lt_of_le hlt (Nat.min_le_right _ _))
                (by unfold natLimit; omega) (Value.field.inj hfeq)
              subst hnEq
              simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmpW; subst hmpW
              obtain ⟨hlr, rfl⟩ := evalExprN_var_inv evRet
              simp at hlr; subst hlr
              exact ⟨_, hvQ, .w16 hm65, ext1⟩
    · -- nat a, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u32OfField_step ev (fieldNat_of_he rfl) rfl (hdem.needU32OfField rfl)
    · -- nat a, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step ev (fieldNat_of_he rfl) (hdem.needU64Bitwise rfl)
    · -- nat a, enum
      exact False.elim (tLift_throw_false hco)
    · -- nat a, data
      exact False.elim (tLift_throw_false hco)
    · -- nat a, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons ev0 htl =>
        cases htl
        obtain ⟨n, hQn, hnLt, rfl, ext⟩ := fieldNat_of_he rfl _ _ ev0
        exact ⟨.lit (.nat n), hQn, .obj (.nat hnLt), ext⟩
    · -- w8, irr
      exact False.elim (tLift_throw_false hco)
    · -- w8, nat b
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
      cases htvr with | w8 hlt =>
        exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ (by unfold natLimit; omega)), ext⟩
    · -- w8, w16
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
      cases htvr with | w8 hlt => exact ⟨_, hvQ, .w16 (by omega), ext⟩
    · -- w8, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u32OfField_step ev (fieldNat_of_he rfl) rfl (hdem.needU32OfField rfl)
    · -- w8, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step ev (fieldNat_of_he rfl) (hdem.needU64Bitwise rfl)
    · -- w8, enum
      exact False.elim (tLift_throw_false hco)
    · -- w8, data
      exact False.elim (tLift_throw_false hco)
    · -- w8, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons ev0 htl =>
        cases htl
        obtain ⟨n, hQn, hnLt, rfl, ext⟩ := fieldNat_of_he rfl _ _ ev0
        exact ⟨.lit (.nat n), hQn, .obj (.nat hnLt), ext⟩
    · -- w16, irr
      exact False.elim (tLift_throw_false hco)
    · -- w16, nat b
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev
      cases htvr with | w16 hlt =>
        exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ (by unfold natLimit; omega)), ext⟩
    · -- w16, w8
      exact False.elim (tLift_throw_false hco)
    · -- w16, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u32OfField_step ev (fieldNat_of_he rfl) rfl (hdem.needU32OfField rfl)
    · -- w16, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step ev (fieldNat_of_he rfl) (hdem.needU64Bitwise rfl)
    · -- w16, enum
      exact False.elim (tLift_throw_false hco)
    · -- w16, data
      exact False.elim (tLift_throw_false hco)
    · -- w16, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons ev0 htl =>
        cases htl
        obtain ⟨n, hQn, hnLt, rfl, ext⟩ := fieldNat_of_he rfl _ _ ev0
        exact ⟨.lit (.nat n), hQn, .obj (.nat hnLt), ext⟩
    · -- w32, irr
      exact False.elim (tLift_throw_false hco)
    · -- w32, nat b
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, hlt, rfl, ext⟩ := u32ToField_step ev rfl
      exact ⟨.lit (.nat n), hQn, .nat (mkNatTarget rfl hQn (lt_trans hlt (by decide))), ext⟩
    · -- w32, w8
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u32ToField_step ev rfl
      exact ⟨.lit (.nat n), hQn, .w8 (hTarget _ hQn), ext⟩
    · -- w32, w16
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u32ToField_step ev rfl
      exact ⟨.lit (.nat n), hQn, .w16 (hTarget _ hQn), ext⟩
    · -- w32, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact u64FromField_step (e' := u32ToFieldE' e) ev
        (fun w0 hm ev0 => by
          obtain ⟨n, hQn, hlt, rfl, ext⟩ := u32ToField_step ev0 rfl
          exact ⟨n, hQn, lt_trans hlt (by decide), rfl, ext⟩)
        (hdem.needU64Bitwise rfl)
    · -- w32, enum
      exact False.elim (tLift_throw_false hco)
    · -- w32, data
      exact False.elim (tLift_throw_false hco)
    · -- w32, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.natE, Lower.mk, qualifyExprF, qualifyExpr,
        Lower.qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons evF htl =>
        cases htl
        obtain ⟨n, hQn, hlt, rfl, ext⟩ := u32ToField_step evF rfl
        exact ⟨.lit (.nat n), hQn, .obj (.nat (lt_trans hlt (by decide))), ext⟩
    · -- w64, irr
      exact False.elim (tLift_throw_false hco)
    · -- w64, nat b
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, hnLt, rfl, ext⟩ := u64ToField_step ev rfl (hdem.needU64Bitwise rfl)
      exact ⟨.lit (.nat n), hQn, .nat (mkNatTarget rfl hQn hnLt), ext⟩
    · -- w64, w8
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u64ToField_step ev rfl (hdem.needU64Bitwise rfl)
      exact ⟨.lit (.nat n), hQn, .w8 (hTarget _ hQn), ext⟩
    · -- w64, w16
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      obtain ⟨n, hQn, _, rfl, ext⟩ := u64ToField_step ev rfl (hdem.needU64Bitwise rfl)
      exact ⟨.lit (.nat n), hQn, .w16 (hTarget _ hQn), ext⟩
    · -- w64, w32
      have hco' : coerceE { P, cert, feat := scanFeatures P, sched } .w64 .w32 e st = .ok (res, st') := by
        unfold coerceE
        simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact hco
      obtain ⟨n, hQn, hres, ext⟩ := eval_coerceE_w64_to_w32_mod ww hco' hdem ev
        (Q := fun n => Q (.lit (.nat n)))
        (fun w0 hm ev0 => by
          obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
          obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
          exact ⟨n, hvQ, hnw, ext⟩)
      have hn32 : n < U32.base := hTarget _ hQn
      rw [Nat.mod_eq_of_lt hn32] at hres
      exact ⟨.lit (.nat n), hQn, .w32 hres, ext⟩
    · -- w64, enum
      exact False.elim (tLift_throw_false hco)
    · -- w64, data
      exact False.elim (tLift_throw_false hco)
    · -- w64, obj
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
      have u64 := ww.lw.u64 hu64
      simp only [Lower.natE, Lower.mk, callE, qualifyExprF, qualifyExpr, Lower.qualifyName_obj,
        show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      cases ev with
      | construct hargs =>
        cases hargs with | cons evF htl =>
        cases htl
        obtain ⟨_, w0, hm, _, ev0, calTf⟩ := TypedBackward.evalExprN_call1_inv evF
        obtain ⟨v, hvQ, htvr, ext⟩ := he w0 hm ev0
        obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
        obtain ⟨hnLt, rfl, rfl⟩ := u64.to_field n w0 hm _ h' hnw calTf.toEvalFn
        exact ⟨.lit (.nat n), hvQ, .obj (.nat hnLt), ext⟩
    · -- enum, nat/w8/w16/w32/w64
      exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · -- data, irr/nat/w8/w16/w32/w64/enum/obj
      exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · exact False.elim (tLift_throw_false hco)
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum
    · -- obj, irr
      simp [isNumericRep] at hnum
    · -- obj, nat b
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.matchE, Lower.pN, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp at hl; subst hl
          exact ⟨_, hvQ, .nat (mkNatTarget rfl hvQ hnLt), ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w8
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.matchE, Lower.pN, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp at hl; subst hl
          exact ⟨_, hvQ, .w8 (hTarget _ hvQ), ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w16
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      simp only [Lower.matchE, Lower.pN, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp at hl; subst hl
          exact ⟨_, hvQ, .w16 (hTarget _ hvQ), ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w32
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hneed := hdem.needU32OfField rfl
      have lib := ww.u32Lib (hu32Tier (Or.inr rfl))
      simp only [Lower.matchE, Lower.pN, callE, vE, qualifyExprF, qualifyExpr,
        Lower.qualifyPat,
        show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, vx, hm2, _, evX, calOf⟩ := TypedBackward.evalExprN_call1_inv evB
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evX
          simp at hl; subst hl
          obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc (u32Contracts_of_lib lib)
            (hasU32OfField ww.lw hneed) hnLt calOf.toEvalFn
          have hn32 : _ < U32.base := hTarget _ hvQ
          rw [Nat.mod_eq_of_lt hn32] at hres
          exact ⟨_, hvQ, .w32 hres, ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · -- obj, w64
      obtain ⟨_, s1, hm1, hco⟩ := bind_ok_inv hco
      have hs1 := tMark_ok_inv hm1; subst hs1
      obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
      have u64 := ww.lw.u64 hu64
      simp only [Lower.matchE, Lower.pN, callE, vE, qualifyExprF, qualifyExpr,
        Lower.qualifyPat,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨v0, hm, bs, body, ev0, hsel, evB⟩ := TypedBackward.evalExprN_match_inv ev
      obtain ⟨v, hvQ, htvr, ext⟩ := he v0 hm ev0
      have hcn : SourceSemantics.constructorName [] (Lower.qualifyTy Lower.objTy) = Lower.objQName := by
        simp [SourceSemantics.constructorName, Lower.qualifyTy, Lower.objTy, Lower.objQName,
          Lower.qualifyName_obj, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]
      cases htvr with
      | obj hvr =>
        cases hvr with
        | nat hnLt =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, matchListWith, hcn] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, vx, hm2, _, evX, calFf⟩ := TypedBackward.evalExprN_call1_inv evB
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evX
          simp at hl; subst hl
          obtain ⟨m, hmLt, hfeq, hu, rfl⟩ := u64.from_field _ _ _ _ calFf.toEvalFn
          have hnm : _ = m := fc.natCast_inj56 hnLt hmLt (Value.field.inj hfeq)
          subst hnm
          exact ⟨_, hvQ, .w64 hu, ext⟩
        | ctor _ _ _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
            Lower.ctorNameOf_ne_N] at hsel
        | _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
    · simp [isNumericRep] at hnum
    · simp [isNumericRep] at hnum

/-- Word-capable backward soundness of `TypedLower.tArgE` for ANY numeric target rep
(`.nat _`, `.w8`, `.w16`, `.w32`, `.w64`), including `.lit (.nat n)` to `.w64` via `u64LitExpr`! -/
theorem eval_tArgE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnum : isNumericRep target = true)
    (hu32Tier : (target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a target st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → CoerceTargetOkWord target v) :
    ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' target v w ∧ Heap.Extends h h' := by
  have hFallback :
      (tArgRaw { P, cert, feat := scanFeatures P, sched } vm a >>=
        fun (ea, ra) => coerceE { P, cert, feat := scanFeatures P, sched } ra target ea) st =
        .ok (e, st') →
      ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' target v w ∧ Heap.Extends h h' := by
    intro hf
    obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bind_ok_inv hf
    have hraW32 : ra = .w32 → ∃ p ∈ vm, p.2.2 = .w32 := by
      intro hra
      cases a with
      | var x =>
        unfold tArgRaw at hraw
        cases hl : vm.lookup x with
        | none => simp only [hl] at hraw; exact False.elim (tLift_throw_false hraw)
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
          subst hra
          have hmem : ∀ (l : TVarMap), l.lookup x = some (nx, .w32) → (x, (nx, .w32)) ∈ l := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons p tl ih =>
              rcases p with ⟨k, v⟩
              simp only [List.lookup]
              split
              · next heq =>
                intro h
                simp only [Option.some.injEq] at h
                have hk : x = k := beq_iff_eq.mp heq
                subst hk h
                exact List.mem_cons_self ..
              · intro h
                exact List.mem_cons_of_mem _ (ih h)
          exact ⟨(x, (nx, .w32)), hmem vm hl, rfl⟩
      | lit l =>
        cases l with
        | nat n =>
          unfold tArgRaw at hraw
          by_cases hlt : n < natLimit
          · simp only [hlt, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hraw
            obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
          · simp only [hlt, ↓reduceIte] at hraw
            exact False.elim (tLift_throw_false hraw)
        | str s =>
          unfold tArgRaw at hraw
          obtain ⟨_, s0, hm0, hraw⟩ := bind_ok_inv hraw
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
      | erased =>
        unfold tArgRaw at hraw
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
    exact eval_coerceE_word fc ww (Or.inr hnum)
      (fun h32 => hu32Tier (h32.elim (fun hr => Or.inr (hraW32 hr)) Or.inl))
      hco hdem ev (fun w0 hm ev0 => TypedBackward.eval_tArgRaw hraw henv ev0) hTarget
  unfold tArgE at ha
  cases a with
  | var _ | erased => exact hFallback ha
  | lit l =>
    cases l with
    | str _ => exact hFallback ha
    | nat n =>
      cases target with
      | w64 =>
        dsimp only at ha
        split at ha
        · next hn64 =>
          obtain ⟨_, s1, hm1, ha⟩ := bind_ok_inv ha
          have hs1 := tMark_ok_inv hm1; subst hs1
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem.needU64Bitwise rfl)
          obtain ⟨hres, rfl⟩ := eval_u64LitExpr fc (ww.u64Extra hu64) ev
          rw [Nat.mod_eq_of_lt (show n < U64.base from hn64)] at hres
          exact ⟨.lit (.nat n), rfl, .w64 hres, Heap.Extends.refl _⟩
        · exact False.elim (tLift_throw_false ha)
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        exact hFallback ha

end WordCoerceAndArgs

end WordSupport

end IxCC.AiurBackend.TypedBackward

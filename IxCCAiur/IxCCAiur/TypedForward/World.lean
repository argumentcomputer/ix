import IxCCAiur.TypedBackwardCore
import IxCCAiur.U32WorldSpecConstructive
import IxCCAiur.Hints

/-! # Constructive Whole-Program Forward Simulation (`IxCC.Fir → Formal Aiur`, `IxCCAiur.TypedForward`)

Proves constructive, zero-vacuity forward simulation from `IxCC.Fir.evalCall` / `IxCC.Fir.run`
to `Aiur.Generic.SourceSemantics.{EvalExpr, EvalFn}` (and depth-bounded `EvalFnN`) for programs
lowered by `IxCC.AiurBackend.TypedLower.lowerProgram`:

1. **Section 1 — Typed Forward World & Constructive Gadget Builders (`ZERO vacuity`)**:
   * `WorldProvidesFnWellFormed`: exact typed constructive counterpart of `WorldHasFn`, matching
     `Aiur.Generic.SourceFunction.prepare` (`Aiur/Generic/Runtime.lean:94-98`) verbatim on both
     enum-free and enum/data/obj-typed parameters (`TVR.type_eq`, `TVR.wellFormed`).
   * Constructive `EvalFnN` builders over `Generic.Source.world` for `U8Byte::check`,
     `UInt8::{range_pair, from_fields, to_field, raw_xor, raw_and, raw_or, and, or, xor}`,
     `UInt64::{to_field, from_field, and, or, xor}`, `UInt32` library ops, and ALL 56-bit
     arithmetic gadgets (`check_u8`, `check_u16`, `check_u24`, `check_u56`,
     `sub_borrow_{56,u8,u16,u32}`, `split_32_24`, `mul_56`, `divmod_{56,u8,256_56,small_56}`,
     `pow_56_loop`, `pow_56`, `gcd_56`, `shl_56`, `shr_56`), uniformly for both `usePair = false`
     (`TableTier.byte256`) and `usePair = true` (`TableTier.u32` / `TableTier.u64`).
   * `TypedForwardWorld` & `typedForwardWorld_of_check`: discharged directly from computable
     checks on any real `Aiur.Generic.Source F`.

2. **Section 2 — Host Hint Completeness (`ValidHostHints` / `DeterministicHintComplete`)**:
   * Connects `Aiur.Generic.SourceSemantics.EvalExpr.hint` and `Aiur.Generic.Source.checkedHints`
     to `IxCC.AiurBackend.Hints.dispatcher` on `bytes_le`, `u32.bytes`, `ixcc.divmod`, and
     `ixcc.divmod64`, proving constructive witness existence (`bytes_le_hint_exists`,
     `u32_bytes_hint_exists`, `divmod_hint_exists`, `divmod64_hint_exists`) and unconditional
     completeness over `Aiur.Library.U32.Goldilocks.F`.

3. **Section 3 — Whole-Program Forward Simulation (`eval_tCodeE_complete` / `typed_forward_sound`)**:
   * Forward Peephole simulation (`evalExprN_to_rewriteExpr_clean`) for `Peephole.rewriteExpr`.
   * Recursive data coercion forward simulation (`eval_dataToObj_fwd`, `eval_objToData_fwd`)
     and complete `coerceE` forward simulation (`eval_coerceE_complete`).
   * Mutual induction on Fir clock `k` and code size yielding `eval_tArgE_complete`,
     `eval_tRhsE_complete`, `eval_tCodeE_complete`, `typed_forward_sound_N`,
     `typed_forward_sound`, `typed_entry_forward_sound`, and the static overflow-free
     corollary `typed_forward_sound_of_dom` over `TypedForwardDom`.

4. **Section 4 — Compile-Time Goldilocks Non-Vacuity Witness & Axiom Fences**:
   * Instantiates `TypedForwardWorld` and `typed_entry_forward_sound` on a real concrete
     lowered `Fir.Program` (`f(x) = x + 1`, `x = 41 ↦ 42`) and `Generic.Source Goldilocks.F`.
   * Pins `#guard_msgs in #print axioms` strictly to `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedForward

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
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN EvalCapArgs)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.InlineFuseProof
  (isEnumFreeCoreTy isEnumFreeCoreTyList isEnumFreeCoreTyList_iff wellFormed_of_enumFreeCoreTy
   WorldProvidesFnTyped worldProvidesFnTyped_of_findFunction)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (u32CoreTy checkFnTyped worldProvidesFnTyped_of_checkFnTyped
   source_typed_array4 source_typed_array8 source_typed_tuple2
   prepare_u8_range_pair_source evalFnN_u8_range_pair_source
   prepare_u8_raw_xor_source evalFnN_u8_raw_xor_source)

/-! ## Section 1: Typed Forward World & Constructive Gadget Builders -/

section TypedPrepareAndEnums

variable {F : Type} [Field F] [DecidableEq F]

/-- Exact typed constructive counterpart of `WorldHasFn`, matching
`Aiur.Generic.SourceFunction.prepare` (`Aiur/Generic/Runtime.lean:94-98`) verbatim
for arbitrary (including enum/data/obj) parameter types: `world` prepares non-generic
function `nm` on any argument list whose core types match `params.map Prod.snd` and
whose values are `Generic.wellFormed enums`. -/
def WorldProvidesFnWellFormed (enums : String → Option Aiur.EnumDecl)
    (world : World F) (nm : String)
    (params : List (String × Aiur.Ty)) (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args : List (SourceValue F),
    args.map Value.type = params.map Prod.snd →
    (args.map (Generic.wellFormed enums)).all id = true →
    world.prepare nm args = .ok ([], (params.map Prod.fst).zip args, body)

omit [Field F] [DecidableEq F] in
theorem WorldProvidesFnTyped.toWellFormed {enums : String → Option Aiur.EnumDecl}
    {world : World F} {nm : String} {params : List (String × Aiur.Ty)}
    {body : Aiur.Generic.Expr F}
    (h : WorldProvidesFnTyped world nm params body) :
    WorldProvidesFnWellFormed enums world nm params body :=
  fun args hty _ => h args hty

omit [Field F] [DecidableEq F] in
theorem WorldProvidesFnWellFormed.toTyped {enums : String → Option Aiur.EnumDecl}
    {world : World F} {nm : String} {params : List (String × Aiur.Ty)}
    {body : Aiur.Generic.Expr F}
    (hef : params.all (fun p => isEnumFreeCoreTy p.2) = true)
    (h : WorldProvidesFnWellFormed enums world nm params body) :
    WorldProvidesFnTyped world nm params body := by
  intro args hty
  apply h args hty
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  have hat : a.type ∈ args.map Value.type := List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [hty, List.mem_map] at hat
  obtain ⟨p, hp, hpeq⟩ := hat
  exact wellFormed_of_enumFreeCoreTy enums a (by rw [← hpeq]; exact List.all_eq_true.mp hef p hp)

omit [Field F] in
/-- Any non-generic function passing `checkFnTyped` on a real `Generic.Source F`
satisfies `WorldProvidesFnWellFormed s.program.enum? s.world`, with ZERO enum-free
restriction! -/
theorem worldProvidesFnWellFormed_of_checkFnTyped {s : Generic.Source F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (h : checkFnTyped s nm params body = true) :
    WorldProvidesFnWellFormed s.program.enum? s.world nm params body := by
  unfold checkFnTyped at h
  cases hf : s.program.findFunction? nm with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨htp, hparams⟩, hbody⟩ := h
    intro args hty hwf
    have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
      unfold Instance.ofSymbol
      cases hl : nm.toList with
      | nil => rfl
      | cons c cs =>
        rw [hl] at hnoDollar
        have hc : c ≠ '$' := by simpa using hnoDollar
        simp [hc]
    have hparams' : f.params.map (fun p => (p.1, p.2.toCore)) = params := by
      simpa using hparams
    have hsf : s.program.sourceFunction? nm =
        some { types := [], params := params, body := body } := by
      unfold Program.sourceFunction?
      rw [hsym]
      simp [Except.toOption, hf, arguments, htp, pure, Except.pure, bind, Except.bind,
        hparams', hbody]
    have hty' : params.map Prod.snd = args.map Value.type := hty.symm
    simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare, hty', hwf,
      and_self, ↓reduceIte]

/-- Core Aiur type of `UInt64::U64 = [Field; 8]`. -/
def u64CoreTy : Aiur.Ty := .tuple (List.replicate 8 .field)

/-- Core Aiur type corresponding to a lowered `TypedRep.Rep` after module qualification
and type-alias expansion (`UInt8::U8 = Field`, `UInt32::U32 = [Field; 4]`,
`UInt64::U64 = [Field; 8]`). -/
def repCoreTy (P : Program) (cert : ShapeCert) (feat : Features) : Rep → Aiur.Ty
  | .irr => .tuple []
  | .nat _ | .w8 | .w16 => .field
  | .w32 => u32CoreTy
  | .w64 => u64CoreTy
  | .enum ind => .enum (enumQName ind)
  | .data d =>
    if dataIsPtr P cert feat d then .ptr (.enum (dataQName d))
    else .enum (dataQName d)
  | .obj => .enum objQName

/-- Core Aiur type corresponding to a lowered `Lower.Ty` (expanding the three library
word aliases `UInt8::U8`, `UInt32::U32`, `UInt64::U64` and qualifying `Prog::` names). -/
def tyToCore : Lower.Ty → Aiur.Ty
  | .field => .field
  | .tuple ts => .tuple (ts.map tyToCore)
  | .array t n => .tuple (List.replicate n (tyToCore t))
  | .ptr t => .ptr (tyToCore t)
  | .param nm => .enum ("$param:" ++ nm)
  | .named nm args =>
    if nm == "UInt8::U8" && args.isEmpty then .field
    else if nm == "UInt32::U32" && args.isEmpty then u32CoreTy
    else if nm == "UInt64::U64" && args.isEmpty then u64CoreTy
    else .enum (Instance.symbol ⟨qualifyName nm, args.map qualifyTy⟩)
termination_by t => sizeOf t

private theorem tyToCore_enumName (ind : IxCC.Src.CId) :
    tyToCore (.named (enumName ind) []) = .enum (enumQName ind) := by
  have h1 : enumName ind ≠ "UInt8::U8" := by
    intro h; have := congrArg (fun s => s.toList.head?) h
    simp [enumName] at this
  have h2 : enumName ind ≠ "UInt32::U32" := by
    intro h; have := congrArg (fun s => s.toList.head?) h
    simp [enumName] at this
  have h3 : enumName ind ≠ "UInt64::U64" := by
    intro h; have := congrArg (fun s => s.toList.head?) h
    simp [enumName] at this
  have hq : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
  simp [tyToCore, h1, h2, h3, hq, Instance.symbol]

private theorem tyToCore_dataName (d : Nat) :
    tyToCore (.named (dataName d) []) = .enum (dataQName d) := by
  have h1 : dataName d ≠ "UInt8::U8" := by
    intro h; have := congrArg (fun s => s.toList.head?) h
    simp [dataName] at this
  have h2 : dataName d ≠ "UInt32::U32" := by
    intro h; have := congrArg (fun s => s.toList.head?) h
    simp [dataName] at this
  have h3 : dataName d ≠ "UInt64::U64" := by
    intro h; have := congrArg (fun s => s.toList.head?) h
    simp [dataName] at this
  have hq : qualifyName (dataName d) = dataQName d := qualifyName_dataName d
  simp [tyToCore, h1, h2, h3, hq, Instance.symbol]

theorem tyToCore_aiurTyOf (P : Program) (cert : ShapeCert) (feat : Features) (r : Rep) :
    tyToCore (r.aiurTyOf P cert feat) = repCoreTy P cert feat r := by
  cases r with
  | irr => simp [Rep.aiurTyOf, Rep.aiurTy, tyToCore, repCoreTy]
  | nat _ | w8 | w16 => simp [Rep.aiurTyOf, Rep.aiurTy, tyToCore, repCoreTy]
  | w32 => simp [Rep.aiurTyOf, Rep.aiurTy, u32Ty, tyToCore, repCoreTy]
  | w64 => simp [Rep.aiurTyOf, Rep.aiurTy, u64Ty, tyToCore, repCoreTy]
  | «enum» ind =>
    simpa [Rep.aiurTyOf, Rep.aiurTy, repCoreTy] using tyToCore_enumName ind
  | data d =>
    simp only [Rep.aiurTyOf, repCoreTy]
    split
    · simp only [tyToCore, tyToCore_dataName]
    · exact tyToCore_dataName d
  | obj =>
    simp [Rep.aiurTyOf, Rep.aiurTy, objTy, objName, tyToCore, repCoreTy,
      objQName, qualifyName, qualified, moduleName, Instance.symbol, Lower.hasDoubleColon]

omit [DecidableEq F] in
theorem TVR_type_eq {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {r : Rep} {v : Fir.Val} {w : SourceValue F}
    (hr : TVR P cert feat h r v w) :
    w.type = repCoreTy P cert feat r := by
  cases hr with
  | irr => simp [Value.type, repCoreTy]
  | nat _ => simp [Value.type, repCoreTy]
  | w8 _ => simp [Value.type, repCoreTy]
  | w16 _ => simp [Value.type, repCoreTy]
  | w32 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Value.type, repCoreTy, u32CoreTy]
  | w64 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Value.type, repCoreTy, u64CoreTy]
  | enumVal _ _ _ _ _ => simp [Value.type, repCoreTy]
  | dataVal hnp _ _ _ _ _ _ _ => simp [Value.type, repCoreTy, hnp]
  | dataPtrVal hp _ _ _ _ _ _ _ _ => simp [Value.type, repCoreTy, hp]
  | obj hvr =>
    cases hvr <;> simp [Value.type, repCoreTy]

omit [DecidableEq F] in
theorem TVRDataFields_types_eq {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {owner : Nat} :
    ∀ {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRDataFields P cert feat h owner fl vs ws →
      ws.map Value.type = fl.map (fun sh =>
        let fr := repOf P cert feat sh
        if dataFieldNeedsPtr P cert feat owner fr then .ptr (repCoreTy P cert feat fr)
        else repCoreTy P cert feat fr)
  | _, _, _, .nil => rfl
  | _, _, _, .consInline hnp hd tl => by
    simp only [List.map_cons, hnp, Bool.false_eq_true, ↓reduceIte,
      TVR_type_eq hd, TVRDataFields_types_eq tl]
  | _, _, _, .consPtr hp _ hd tl => by
    simp only [List.map_cons, Value.type, hp, ↓reduceIte,
      TVR_type_eq hd, TVRDataFields_types_eq tl]

omit [DecidableEq F] in
theorem TVRs_types_eq {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F} :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRs P cert feat h rs vs ws →
      ws.map Value.type = rs.map (repCoreTy P cert feat)
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by
    simp only [List.map_cons, TVR_type_eq hd, TVRs_types_eq tl]

omit [DecidableEq F] in
theorem BytesRep_type_eq {be : String} {h : Heap F} {bs : List UInt8} {w : SourceValue F}
    (hb : BytesRep be h bs w) : w.type = .enum be := by
  cases hb <;> simp [Value.type]

omit [DecidableEq F] in
theorem VRs_types_eq {P : Program} {e be : String} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      VRs P e be h vs ps →
      ps.map Value.type = List.replicate vs.length (.ptr (.enum e))
  | _, _, .nil => rfl
  | _, _, .cons _ _ tl => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, Value.type, VRs_types_eq tl]

/-- Semantic enum-table correspondence for `Generic.wellFormed`: every enum declaration
emitted by `TypedLower.lowerProgram` is present in `enums` with the exact constructor
field core types matched by `TVR`, `TVRDataFields`, `BytesRep`, and `VR`. -/
structure EnumsMatchLowered (P : Program) (cert : ShapeCert) (feat : Features)
    (d : Demand) (enums : String → Option Aiur.EnumDecl) : Prop where
  enumOk : ∀ (ind : IxCC.Src.CId) (ks : List CtorKey) (k : CtorKey) (idx : Nat) (entry : Lam.CtorInfo),
    cert.enum? ind = some ks → k ∈ ks → P.ctors[idx]? = some entry →
    entry.key = k → entry.arity = 0 →
    ∃ decl ctor, enums (enumQName ind) = some decl ∧
      decl.constructors.find? (·.name == ctorNameOf idx k) = some ctor ∧
      ctor.fields = []
  dataOk : ∀ (did : Nat) (D : DataDecl CtorKey) (k : CtorKey) (fl : List Shape)
      (idx : Nat) (entry : Lam.CtorInfo),
    cert.data? did = some D → (k, fl) ∈ D.ctors → P.ctors[idx]? = some entry →
    entry.key = k → fl.length = entry.arity →
    ∃ decl ctor, enums (dataQName did) = some decl ∧
      decl.constructors.find? (·.name == ctorNameOf idx k) = some ctor ∧
      ctor.fields = fl.map (fun sh =>
        let fr := repOf P cert feat sh
        if dataFieldNeedsPtr P cert feat did fr then .ptr (repCoreTy P cert feat fr)
        else repCoreTy P cert feat fr)
  bytesOk : d.needBytes = true ∨ d.needObj = true →
    ∃ decl ctorNil ctorCons, enums bytesQName = some decl ∧
      decl.constructors.find? (·.name == "Nil") = some ctorNil ∧ ctorNil.fields = [] ∧
      decl.constructors.find? (·.name == "Cons") = some ctorCons ∧
      ctorCons.fields = [.field, .ptr (.enum bytesQName)]
  objOk : d.needObj = true →
    ∃ decl ctorN ctorE ctorS, enums objQName = some decl ∧
      decl.constructors.find? (·.name == "N") = some ctorN ∧ ctorN.fields = [.field] ∧
      decl.constructors.find? (·.name == "E") = some ctorE ∧ ctorE.fields = [] ∧
      decl.constructors.find? (·.name == "S") = some ctorS ∧ ctorS.fields = [.enum bytesQName] ∧
      ∀ (idx : Nat) (entry : Lam.CtorInfo), P.ctors[idx]? = some entry →
        ∃ ctorC, decl.constructors.find? (·.name == ctorNameOf idx entry.key) = some ctorC ∧
          ctorC.fields = List.replicate entry.arity (.ptr (.enum objQName))

omit [DecidableEq F] in
theorem BytesRep.wellFormed {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Demand} {enums : String → Option Aiur.EnumDecl}
    (he : EnumsMatchLowered P cert feat d enums) (hb : d.needBytes = true ∨ d.needObj = true)
    {h : Heap F} :
    ∀ {bs : List UInt8} {w : SourceValue F},
      BytesRep bytesQName h bs w → Generic.wellFormed enums w = true
  | _, _, .nil => by
    obtain ⟨decl, cNil, _, hdecl, hNil, hNilF, _, _⟩ := he.bytesOk hb
    simp [Generic.wellFormed, hdecl, hNil, hNilF]
  | _, _, .cons _ _ => by
    obtain ⟨decl, _, cCons, hdecl, _, _, hCons, hConsF⟩ := he.bytesOk hb
    simp [Generic.wellFormed, hdecl, hCons, hConsF, Value.type]

omit [DecidableEq F] in
private theorem VRs_wellFormed_ptrs {P : Program} {e be : String}
    {enums : String → Option Aiur.EnumDecl} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      VRs P e be h vs ps → ∀ p ∈ ps, Generic.wellFormed enums p = true
  | _, _, .nil, _, hp => by cases hp
  | _, _, .cons _ _ tl, p, hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · simp [Generic.wellFormed]
    · exact VRs_wellFormed_ptrs tl p htl

omit [DecidableEq F] in
theorem VR.wellFormed {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Demand} {enums : String → Option Aiur.EnumDecl}
    (he : EnumsMatchLowered P cert feat d enums) (hobj : d.needObj = true)
    {h : Heap F} :
    ∀ {v : Fir.Val} {w : SourceValue F},
      VR P objQName bytesQName h v w → Generic.wellFormed enums w = true
  | _, _, .nat _ => by
    obtain ⟨decl, cN, _, _, hdecl, hN, hNF, _⟩ := he.objOk hobj
    simp [Generic.wellFormed, hdecl, hN, hNF, Value.type]
  | _, _, .erased => by
    obtain ⟨decl, _, cE, _, hdecl, _, _, hE, hEF, _⟩ := he.objOk hobj
    simp [Generic.wellFormed, hdecl, hE, hEF]
  | _, _, .str hbytes => by
    obtain ⟨decl, _, _, cS, hdecl, _, _, _, _, hS, hSF, _⟩ := he.objOk hobj
    have hbt := BytesRep_type_eq hbytes
    have hbwf := BytesRep.wellFormed he (Or.inr hobj) hbytes
    simp [Generic.wellFormed, hdecl, hS, hSF, hbt, hbwf]
  | _, _, .ctor (ps := ps) atIdx keyEq arityEq fields => by
    obtain ⟨decl, _, _, _, hdecl, _, _, _, _, _, _, hctors⟩ := he.objOk hobj
    obtain ⟨cC, hC, hCF⟩ := hctors _ _ atIdx
    rw [keyEq] at hC
    have hts := VRs_types_eq fields
    rw [arityEq] at hts
    have hwfPs := VRs_wellFormed_ptrs (enums := enums) fields
    simp only [Generic.wellFormed, hdecl, bind, Option.bind, hC, hCF, hts, decide_true,
      Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact hwfPs p hp

/-- Whether a `Rep` does not use `.obj` unless `d.needObj = true` (holds automatically for
every lowered function/join-point parameter and every `validData` field). -/
def RepDemandOk (P : Program) (cert : ShapeCert) (feat : Features) (d : Demand) : Rep → Prop
  | .obj => d.needObj = true
  | .data _ =>
    ∀ did D, cert.data? did = some D → ∀ c fl, (c, fl) ∈ D.ctors →
      ∀ sh ∈ fl, repOf P cert feat sh = .obj → d.needObj = true
  | _ => True

end TypedPrepareAndEnums

section TVRWellFormed

variable {F : Type} [Field F]

mutual

theorem TVR_wellFormed {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Demand} {enums : String → Option Aiur.EnumDecl}
    (he : EnumsMatchLowered P cert feat d enums)
    (hdataObj : ∀ did D, validData P cert did = true → cert.data? did = some D → ∀ c fl, (c, fl) ∈ D.ctors →
      ∀ sh ∈ fl, repOf P cert feat sh = .obj → d.needObj = true)
    {h : Heap F} :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      (r = .obj → d.needObj = true) →
      (∀ did, r = .data did → validData P cert did = true) →
      TVR P cert feat h r v w → Generic.wellFormed enums w = true
  | _, _, _, _, _, .irr => by simp [Generic.wellFormed]
  | _, _, _, _, _, .nat _ => by simp [Generic.wellFormed]
  | _, _, _, _, _, .w8 _ => by simp [Generic.wellFormed]
  | _, _, _, _, _, .w16 _ => by simp [Generic.wellFormed]
  | _, _, _, _, _, .w32 hw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Generic.wellFormed]
  | _, _, _, _, _, .w64 hw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Generic.wellFormed]
  | _, _, _, _, _, .enumVal henum hmem atIdx keyEq harity => by
    obtain ⟨decl, ctor, hdecl, hctor, hfields⟩ :=
      he.enumOk _ _ _ _ _ henum hmem atIdx keyEq harity
    simp [Generic.wellFormed, hdecl, hctor, hfields]
  | _, _, _, _, hrData, .dataVal _ hdata hctor atIdx keyEq _ flLen fields => by
    obtain ⟨decl, ctor, hdecl, hctorF, hfields⟩ :=
      he.dataOk _ _ _ _ _ _ hdata hctor atIdx keyEq flLen
    have hts := TVRDataFields_types_eq fields
    have hv := hrData _ rfl
    have hwfFs := TVRDataFields_wellFormed he hdataObj
      (fun sh hsh => hdataObj _ _ hv hdata _ _ hctor sh hsh) fields
    simp only [Generic.wellFormed, hdecl, bind, Option.bind, hctorF, hfields, hts, decide_true,
      Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hwfFs x hx
  | _, _, _, _, _, .dataPtrVal _ _ _ _ _ _ _ _ _ => by simp [Generic.wellFormed]
  | _, _, _, hobj, _, .obj hvr => VR.wellFormed he (hobj rfl) hvr

theorem TVRDataFields_wellFormed {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Demand} {enums : String → Option Aiur.EnumDecl}
    (he : EnumsMatchLowered P cert feat d enums)
    (hdataObj : ∀ did D, validData P cert did = true → cert.data? did = some D → ∀ c fl, (c, fl) ∈ D.ctors →
      ∀ sh ∈ fl, repOf P cert feat sh = .obj → d.needObj = true)
    {h : Heap F} {owner : Nat} :
    ∀ {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ sh ∈ fl, repOf P cert feat sh = .obj → d.needObj = true) →
      TVRDataFields P cert feat h owner fl vs ws →
      ∀ w ∈ ws, Generic.wellFormed enums w = true
  | _, _, _, _, .nil, _, hm => by cases hm
  | _, _, _, hall, .consInline _ hd tl, w, hm => by
    have hval : ∀ {s : Shape} {did : Nat}, repOf P cert feat s = .data did → validData P cert did = true := by
      intro s did hrep
      cases s with
      | data d' =>
        simp only [repOf] at hrep
        by_cases hv : validData P cert d' = true
        · simp only [hv, ↓reduceIte, Rep.data.injEq] at hrep; exact hrep ▸ hv
        · simp [hv] at hrep
      | natLt _ => simp only [repOf] at hrep; split at hrep <;> first | cases hrep | (split at hrep <;> first | cases hrep | (split at hrep <;> cases hrep))
      | «enum» _ => simp only [repOf] at hrep; split at hrep <;> cases hrep
      | word ww => cases ww <;> simp [repOf] at hrep
      | _ => simp [repOf] at hrep
    rcases List.mem_cons.mp hm with rfl | htl
    · exact TVR_wellFormed he hdataObj (hall _ List.mem_cons_self) (fun _ hrep => hval hrep) hd
    · exact TVRDataFields_wellFormed he hdataObj
        (fun sh hsh => hall sh (List.mem_cons_of_mem _ hsh)) tl w htl
  | _, _, _, hall, .consPtr _ _ _ tl, w, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · simp [Generic.wellFormed]
    · exact TVRDataFields_wellFormed he hdataObj
        (fun sh hsh => hall sh (List.mem_cons_of_mem _ hsh)) tl w htl

end

theorem TVRs_wellFormed {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Demand} {enums : String → Option Aiur.EnumDecl}
    (he : EnumsMatchLowered P cert feat d enums)
    (hdataObj : ∀ did D, validData P cert did = true → cert.data? did = some D → ∀ c fl, (c, fl) ∈ D.ctors →
      ∀ sh ∈ fl, repOf P cert feat sh = .obj → d.needObj = true)
    {h : Heap F} :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, r = .obj → d.needObj = true) →
      (∀ r ∈ rs, ∀ did, r = .data did → validData P cert did = true) →
      TVRs P cert feat h rs vs ws →
      (ws.map (Generic.wellFormed enums)).all id = true
  | _, _, _, _, _, .nil => rfl
  | _, _, _, hall, hval, .cons hd tl => by
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true]
    exact ⟨TVR_wellFormed he hdataObj (hall _ List.mem_cons_self) (hval _ List.mem_cons_self) hd,
           TVRs_wellFormed he hdataObj
             (fun r hr => hall r (List.mem_cons_of_mem _ hr))
             (fun r hr => hval r (List.mem_cons_of_mem _ hr)) tl⟩

end TVRWellFormed

section TypedPrepareAndEnums2

variable {F : Type} [Field F] [DecidableEq F]

/-- Computable checker verifying that `s.program.enum?` matches all enum declarations
demanded by `(P, cert, lp)`. -/
def checkTypedEnums (s : Generic.Source F) (P : Program) (cert : ShapeCert)
    (lp : LoweredProgram) : Bool :=
  let feat := scanFeatures P
  let enumsOk := cert.enums.all fun (ind, ks) =>
    if cert.enum? ind == some ks then
      ks.all fun k =>
        match Lower.ctorEntry? P k with
        | some (idx, entry) =>
          if entry.arity == 0 then
            match s.program.enum? (enumQName ind) with
            | some decl =>
              match decl.constructors.find? (·.name == ctorNameOf idx k) with
              | some ctor => decide (ctor.fields = [])
              | none => false
            | none => false
          else true
        | none => true
    else true
  let datasOk := cert.datas.zipIdx.all fun (D, did) =>
    D.ctors.all fun (k, fl) =>
      match Lower.ctorEntry? P k with
      | some (idx, entry) =>
        if fl.length == entry.arity then
          match s.program.enum? (dataQName did) with
          | some decl =>
            match decl.constructors.find? (·.name == ctorNameOf idx k) with
            | some ctor =>
              decide (ctor.fields = fl.map (fun sh =>
                let fr := repOf P cert feat sh
                if dataFieldNeedsPtr P cert feat did fr then .ptr (repCoreTy P cert feat fr)
                else repCoreTy P cert feat fr))
            | none => false
          | none => false
        else true
      | none => true
  let bytesOk :=
    if lp.demand.needBytes || lp.demand.needObj then
      match s.program.enum? bytesQName with
      | some decl =>
        (match decl.constructors.find? (·.name == "Nil") with
         | some c => decide (c.fields = []) | none => false) &&
        (match decl.constructors.find? (·.name == "Cons") with
         | some c => decide (c.fields = [.field, .ptr (.enum bytesQName)]) | none => false)
      | none => false
    else true
  let objOk :=
    if lp.demand.needObj then
      match s.program.enum? objQName with
      | some decl =>
        (match decl.constructors.find? (·.name == "N") with
         | some c => decide (c.fields = [.field]) | none => false) &&
        (match decl.constructors.find? (·.name == "E") with
         | some c => decide (c.fields = []) | none => false) &&
        (match decl.constructors.find? (·.name == "S") with
         | some c => decide (c.fields = [.enum bytesQName]) | none => false) &&
        P.ctors.zipIdx.all fun (entry, idx) =>
          match decl.constructors.find? (·.name == ctorNameOf idx entry.key) with
          | some c => decide (c.fields = List.replicate entry.arity (.ptr (.enum objQName)))
          | none => false
      | none => false
    else true
  enumsOk && datasOk && bytesOk && objOk

omit [Field F] in
theorem enumsMatchLowered_of_check {s : Generic.Source F} {P : Program} {cert : ShapeCert}
    {lp : LoweredProgram} (hkeys : (P.ctors.map (·.key)).Nodup)
    (h : checkTypedEnums s P cert lp = true) :
    EnumsMatchLowered P cert (scanFeatures P) lp.demand s.program.enum? := by
  unfold checkTypedEnums at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, hd⟩, hb⟩, ho⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ind ks k idx entry henum hmem atIdx keyEq harity
    have hfind : cert.enums.find? (·.1 == ind) = some (ind, ks) := by
      unfold ShapeCert.enum? at henum
      cases hf : cert.enums.find? (·.1 == ind) with
      | none => simp [hf] at henum
      | some p =>
        rw [hf] at henum
        simp only [Option.map_some, Option.some.injEq] at henum
        have h1 : p.1 = ind := by simpa using List.find?_some hf
        cases p; simp_all
    have hpMem : (ind, ks) ∈ cert.enums := List.mem_of_find?_eq_some hfind
    have h1 := List.all_eq_true.mp he (ind, ks) hpMem
    simp only [henum, beq_self_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 k hmem
    have hce : Lower.ctorEntry? P k = some (idx, entry) := by
      rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
    simp only [hce, harity, beq_self_eq_true, ↓reduceIte] at h2
    cases hde : s.program.enum? (enumQName ind) with
    | none => simp [hde] at h2
    | some decl =>
      simp only [hde] at h2
      cases hcf : decl.constructors.find? (·.name == ctorNameOf idx k) with
      | none => simp [hcf] at h2
      | some ctor =>
        simp only [hcf, decide_eq_true_eq] at h2
        exact ⟨decl, ctor, rfl, hcf, h2⟩
  · intro did D k fl idx entry hdata hctor atIdx keyEq flLen
    have hmemZip : (D, did) ∈ cert.datas.zipIdx := by
      have hget : cert.datas.zipIdx[did]? = some (D, did) := by
        rw [List.getElem?_zipIdx]
        change (cert.data? did).map (fun x => (x, 0 + did)) = some (D, did)
        rw [hdata]; simp
      exact List.mem_of_getElem? hget
    have h1 := List.all_eq_true.mp hd (D, did) hmemZip
    have h2 := List.all_eq_true.mp h1 (k, fl) hctor
    have hce : Lower.ctorEntry? P k = some (idx, entry) := by
      rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
    simp only [hce, flLen, beq_self_eq_true, ↓reduceIte] at h2
    cases hde : s.program.enum? (dataQName did) with
    | none => simp [hde] at h2
    | some decl =>
      simp only [hde] at h2
      cases hcf : decl.constructors.find? (·.name == ctorNameOf idx k) with
      | none => simp [hcf] at h2
      | some ctor =>
        simp only [hcf, decide_eq_true_eq] at h2
        exact ⟨decl, ctor, rfl, hcf, h2⟩
  · intro hbo
    have hbo' : (lp.demand.needBytes || lp.demand.needObj) = true := by
      rcases hbo with h1 | h1 <;> simp [h1]
    simp only [hbo', ↓reduceIte] at hb
    cases hde : s.program.enum? bytesQName with
    | none => simp [hde] at hb
    | some decl =>
      simp only [hde, Bool.and_eq_true] at hb
      obtain ⟨hNil, hCons⟩ := hb
      cases hc1 : decl.constructors.find? (·.name == "Nil") with
      | none => simp [hc1] at hNil
      | some c1 =>
        cases hc2 : decl.constructors.find? (·.name == "Cons") with
        | none => simp [hc2] at hCons
        | some c2 =>
          simp only [hc1, decide_eq_true_eq] at hNil
          simp only [hc2, decide_eq_true_eq] at hCons
          exact ⟨decl, c1, c2, rfl, hc1, hNil, hc2, hCons⟩
  · intro hobj
    simp only [hobj, ↓reduceIte] at ho
    cases hde : s.program.enum? objQName with
    | none => simp [hde] at ho
    | some decl =>
      simp only [hde, Bool.and_eq_true] at ho
      obtain ⟨⟨⟨hN, hE⟩, hS⟩, hCs⟩ := ho
      cases hcN : decl.constructors.find? (·.name == "N") with
      | none => simp [hcN] at hN
      | some cN =>
        cases hcE : decl.constructors.find? (·.name == "E") with
        | none => simp [hcE] at hE
        | some cE =>
          cases hcS : decl.constructors.find? (·.name == "S") with
          | none => simp [hcS] at hS
          | some cS =>
            simp only [hcN, decide_eq_true_eq] at hN
            simp only [hcE, decide_eq_true_eq] at hE
            simp only [hcS, decide_eq_true_eq] at hS
            refine ⟨decl, cN, cE, cS, rfl, hcN, hN, hcE, hE, hcS, hS, ?_⟩
            intro idx entry atIdx
            have hmemZip : (entry, idx) ∈ P.ctors.zipIdx := by
              have hget : P.ctors.zipIdx[idx]? = some (entry, idx) := by
                rw [List.getElem?_zipIdx, atIdx]; simp
              exact List.mem_of_getElem? hget
            have hci := List.all_eq_true.mp hCs (entry, idx) hmemZip
            cases hcC : decl.constructors.find? (·.name == ctorNameOf idx entry.key) with
            | none => simp [hcC] at hci
            | some cC =>
              simp only [hcC, decide_eq_true_eq] at hci
              exact ⟨cC, rfl, hci⟩

/-! ### Hint Typing & Constructive Static Map Builders -/

/-- Minimal hint typing contract satisfied unconditionally by every `Generic.Source F`:
the four hint return types used across `TypedLower` and `U32`/`U64` libraries (`[Field; 4]`,
`[Field; 8]`, `(Field, Field)`, `(Field, Field, Field, Field)`). -/
structure HintTypesOk (world : World F) : Prop where
  typed_arr4 : ∀ b0 b1 b2 b3 : F,
    world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3]) = true
  typed_arr8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : F,
    world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]) = true
  typed_tup2 : ∀ a b : F,
    world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore
      (.tuple [.field a, .field b]) = true
  typed_tup4 : ∀ a b c d : F,
    world.typed ((Aiur.Generic.Ty.tuple [.field, .field, .field, .field]).subst []).toCore
      (.tuple [.field a, .field b, .field c, .field d]) = true

omit [Field F] in
theorem source_typed_tuple4 (s : Generic.Source F) (a b c d : F) :
    s.world.typed ((Aiur.Generic.Ty.tuple [.field, .field, .field, .field]).subst []).toCore
      (.tuple [.field a, .field b, .field c, .field d]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

omit [Field F] in
theorem hintTypesOk_of_source (s : Generic.Source F) : HintTypesOk s.world where
  typed_arr4 := source_typed_array4 s
  typed_arr8 := source_typed_array8 s
  typed_tup2 := source_typed_tuple2 s
  typed_tup4 := source_typed_tuple4 s

private theorem mem_zip_map_iff_fwd {α β γ : Type*} {xs : List α} {f : α → β} {g : α → γ}
    {p : β × γ} : p ∈ (xs.map f).zip (xs.map g) ↔ ∃ x ∈ xs, f x = p.1 ∧ g x = p.2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, h1, h2⟩)
      · exact ⟨a, Or.inl rfl, rfl, rfl⟩
      · exact ⟨x, Or.inr hx, h1, h2⟩
    · rintro ⟨x, rfl | hx, h1, h2⟩
      · left; cases p; simp_all
      · exact Or.inr ⟨x, hx, h1, h2⟩

/-- Forward `prepare` for slim 256-row `U8Byte::check(b)` (`b < 256`) directly from
`TypedWorld.checkU8ByteTable s = true` and `s.tablesChecked`. -/
theorem prepare_u8Byte_check_source {s : Generic.Source F}
    (h : checkU8ByteTable s = true) {b : Nat} (hb : b < 256) :
    s.world.prepare "U8Byte::check" [.field (b : F)] = .ok ([], [], .tuple []) := by
  simp only [checkU8ByteTable, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hNoFn, hMap, hIn, hOut⟩ := h
  have hNoFn' := checkNoFunction_sound hNoFn
  obtain ⟨m, hm, hmIn, hmOut⟩ := checkMap_sound hMap
  obtain ⟨tIn, htIn, htInRows⟩ := checkTable_sound hIn
  obtain ⟨tOut, htOut, htOutRows⟩ := checkTable_sound hOut
  have hmemMap : m ∈ s.tables.maps := List.mem_of_find?_eq_some hm
  have hnameMap : m.name = "U8Byte::check" := by simpa using List.find?_some hm
  let entry : MapEntry F := ⟨[.field (b : F)], .tuple []⟩
  have hrow : entry ∈ s.tables.mapEntries m := by
    rw [Aiur.mapEntry_mem_iff]
    simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows]
    exact mem_zip_map_iff_fwd.mpr ⟨b, List.mem_range.mpr hb, rfl, rfl⟩
  have hlook := Aiur.lookupMap_of_entry (A := Nat) s.tablesChecked hmemMap hrow
  rw [hnameMap] at hlook
  have hlook' : lookupMap s.tables "U8Byte::check"
      ([.field (b : F)] : List (SourceValue F)) = .ok (.tuple []) := by
    simpa [entry, Constant.toValue, Value.mapAddress] using hlook
  simp [Generic.Source.world, sourceWorld, hNoFn', hlook', Generic.constantExpr,
    bind, Except.bind, pure, Except.pure]

/-- Forward depth-0 `EvalFnN` derivation of `U8Byte::check(b)` for `b < 256`. -/
theorem evalFnN_u8Byte_check_source {s : Generic.Source F}
    (h : checkU8ByteTable s = true) {b : Nat} (hb : b < 256) (heap : Heap F) :
    EvalFnN s.world 0 "U8Byte::check" [.field (b : F)] heap (.tuple []) heap :=
  .intro (prepare_u8Byte_check_source h hb) (.tuple .nil)

/-- Unified constructive byte-check forward hypothesis matching `TypedLower`'s `usePair : Bool`:
* `false` (`TableTier.byte256`): depth-0 `U8Byte::check(b)` for `b < 256`;
* `true` (`TableTier.u32` / `TableTier.u64`): depth-1 `UInt8::from_fields(a, b)` for `a, b < 256`. -/
def ByteCheckFwd (world : World F) : Bool → Prop
  | false => ∀ b : Nat, b < 256 → ∀ h : Heap F,
      EvalFnN world 0 "U8Byte::check" [.field (b : F)] h (.tuple []) h
  | true => ∀ a b : Nat, a < 256 → b < 256 → ∀ h : Heap F,
      EvalFnN world 1 "UInt8::from_fields" [.field (a : F), .field (b : F)] h
        (.tuple [.field (a : F), .field (b : F)]) h

theorem byteCheckFwd_false_of_check {s : Generic.Source F}
    (h : checkU8ByteTable s = true) : ByteCheckFwd s.world false :=
  fun _ hb heap => evalFnN_u8Byte_check_source h hb heap

theorem byteCheckFwd_true_of_provides {world : World F}
    (hrp : ∀ a b : Nat, a < 256 → b < 256 → ∀ h : Heap F,
      EvalFnN world 0 "UInt8::range_pair" [.field (a : F), .field (b : F)] h (.tuple []) h)
    (hff : WorldProvidesFnTyped world "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr) :
    ByteCheckFwd world true := by
  intro a b ha hb h
  refine .intro (hff _ (by simp [Value.type])) ?_
  unfold u8FromFieldsExpr
  refine .letValue (bindings := [])
    (.call (d' := 0) (by omega) (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil))
      (by simpa [instanceName, Instance.symbol] using hrp a b ha hb h))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

theorem byteCheckFwd_true_of_check {s : Generic.Source F}
    (ht : checkTables s = true)
    (hf : checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr = true) :
    ByteCheckFwd s.world true :=
  byteCheckFwd_true_of_provides
    (fun _ _ ha hb h => evalFnN_u8_range_pair_source (u8TablesMatch_of_check ht) ha hb h)
    (worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) hf)

end TypedPrepareAndEnums2

/-! ### Constructive Straight-Line `EvalExprN` Builders & Core 56-Bit Gadget Proofs -/

section GadgetBuilders

variable {F : Type} [Field F] [DecidableEq F]

/-- Little-endian byte `i` of natural number `k`. -/
def byteAt (k i : Nat) : Nat := (k / 256 ^ i) % 256

theorem byteAt_lt (k i : Nat) : byteAt k i < 256 :=
  Nat.mod_lt _ (by omega)

theorem byteAt_eq_zero {k i : Nat} (h : k < 256 ^ i) : byteAt k i = 0 := by
  unfold byteAt; rw [Nat.div_eq_of_lt h]

private def bytes8Env (F : Type) [NatCast F] (k : Nat) : Environment F Nat :=
  [("b0", .field (byteAt k 0 : F)), ("b1", .field (byteAt k 1 : F)),
   ("b2", .field (byteAt k 2 : F)), ("b3", .field (byteAt k 3 : F)),
   ("b4", .field (byteAt k 4 : F)), ("b5", .field (byteAt k 5 : F)),
   ("b6", .field (byteAt k 6 : F)), ("b7", .field (byteAt k 7 : F))]

private def bytes8Const (F : Type) [NatCast F] (k : Nat) : Constant F :=
  .tuple [.field (byteAt k 0 : F), .field (byteAt k 1 : F),
          .field (byteAt k 2 : F), .field (byteAt k 3 : F),
          .field (byteAt k 4 : F), .field (byteAt k 5 : F),
          .field (byteAt k 6 : F), .field (byteAt k 7 : F)]

private def bytes4Const (F : Type) [NatCast F] (k : Nat) : Constant F :=
  .tuple [.field (byteAt k 0 : F), .field (byteAt k 1 : F),
          .field (byteAt k 2 : F), .field (byteAt k 3 : F)]

/-- Canonical 8-byte checked `UInt64` value for `n < 2^64`. -/
def u64WordOfNat (F : Type) [NatCast F] (n : Nat) : SourceValue F :=
  .tuple [.field (byteAt n 0 : F), .field (byteAt n 1 : F),
          .field (byteAt n 2 : F), .field (byteAt n 3 : F),
          .field (byteAt n 4 : F), .field (byteAt n 5 : F),
          .field (byteAt n 6 : F), .field (byteAt n 7 : F)]

omit [DecidableEq F] in
theorem isU64Val_u64WordOfNat {n : Nat} (hn : n < U64.base) :
    isU64Val n (u64WordOfNat F n) := by
  refine ⟨byteAt n 0, byteAt n 1, byteAt n 2, byteAt n 3,
    byteAt n 4, byteAt n 5, byteAt n 6, byteAt n 7,
    byteAt_lt n 0, byteAt_lt n 1, byteAt_lt n 2, byteAt_lt n 3,
    byteAt_lt n 4, byteAt_lt n 5, byteAt_lt n 6, byteAt_lt n 7, ?_, rfl⟩
  unfold byteAt U64.pack U64.base at *; omega

theorem mkF_add {world : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {a b : F} {h hm h' : Heap F}
    (h1 : EvalExprN world d [] loc e1 h (.field a) hm)
    (h2 : EvalExprN world d [] loc e2 hm (.field b) h') :
    EvalExprN world d [] loc (.binary .add e1 e2) h (.field (a + b)) h' :=
  .binary h1 h2 (by simp [evalBinOp])

theorem mkF_sub {world : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {a b : F} {h hm h' : Heap F}
    (h1 : EvalExprN world d [] loc e1 h (.field a) hm)
    (h2 : EvalExprN world d [] loc e2 hm (.field b) h') :
    EvalExprN world d [] loc (.binary .sub e1 e2) h (.field (a - b)) h' :=
  .binary h1 h2 (by simp [evalBinOp])

theorem mkF_mul {world : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {a b : F} {h hm h' : Heap F}
    (h1 : EvalExprN world d [] loc e1 h (.field a) hm)
    (h2 : EvalExprN world d [] loc e2 hm (.field b) h') :
    EvalExprN world d [] loc (.binary .mul e1 e2) h (.field (a * b)) h' :=
  .binary h1 h2 (by simp [evalBinOp])

private theorem mkF_div {world : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {a b : F} {h : Heap F} (hb : b ≠ 0)
    (h1 : EvalExprN world d [] loc e1 h (.field a) h)
    (h2 : EvalExprN world d [] loc e2 h (.field b) h) :
    EvalExprN world d [] loc (.binary .div e1 e2) h (.field (a / b)) h :=
  .binary h1 h2 (by simp [evalBinOp, hb])

theorem mkF_let_bind {world : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {e b : Aiur.Generic.Expr F} {v r : SourceValue F} {h hm h' : Heap F}
    (hv : EvalExprN world d [] loc e h v hm)
    (hb : EvalExprN world d [] ((nm, v) :: loc) b hm r h') :
    EvalExprN world d [] loc (.letValue (.bind nm) e b) h r h' :=
  .letValue (bindings := [(nm, v)]) hv (by simp [World.matchPattern, matchPatternWith]) hb

theorem mkF_let_wild {world : World F} {d : Nat} {loc : Environment F Nat}
    {e b : Aiur.Generic.Expr F} {v r : SourceValue F} {h hm h' : Heap F}
    (hv : EvalExprN world d [] loc e h v hm)
    (hb : EvalExprN world d [] loc b hm r h') :
    EvalExprN world d [] loc (.letValue .wildcard e b) h r h' :=
  .letValue (bindings := []) hv (by simp [World.matchPattern, matchPatternWith]) hb

omit [Field F] in
private theorem matchPat_tuple2 {world : World F} {h : Heap F}
    (x y : String) (vx vy : SourceValue F) :
    world.matchPattern [] h (.tuple [.bind x, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(x, vx), (y, vy)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append]

omit [Field F] in
private theorem matchPat_tuple2_wild1 {world : World F} {h : Heap F}
    (y : String) (vx vy : SourceValue F) :
    world.matchPattern [] h (.tuple [.wildcard, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(y, vy)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.nil_append, List.append_nil]

omit [Field F] in
private theorem matchPat_array4 {world : World F} {h : Heap F}
    (n0 n1 n2 n3 : String) (v0 v1 v2 v3 : SourceValue F) :
    world.matchPattern [] h (.array [.bind n0, .bind n1, .bind n2, .bind n3])
      (.tuple [v0, v1, v2, v3]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append])

omit [Field F] in
private theorem matchPat_array4_wild3 {world : World F} {h : Heap F}
    (n0 n1 n2 : String) (v0 v1 v2 v3 : SourceValue F) :
    world.matchPattern [] h (.array [.bind n0, .bind n1, .bind n2, .wildcard])
      (.tuple [v0, v1, v2, v3]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append, List.append_nil])

omit [Field F] in
private theorem matchPat_array8 {world : World F} {h : Heap F}
    (n0 n1 n2 n3 n4 n5 n6 n7 : String) (v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F) :
    world.matchPattern [] h
      (.array [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4, .bind n5, .bind n6, .bind n7])
      (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4), (n5, v5), (n6, v6), (n7, v7)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append])

private theorem mkF_let_tuple2 {world : World F} {d : Nat} {loc : Environment F Nat}
    {x y : String} {e b : Aiur.Generic.Expr F} {vx vy r : SourceValue F} {h hm h' : Heap F}
    (hv : EvalExprN world d [] loc e h (.tuple [vx, vy]) hm)
    (hb : EvalExprN world d [] ([(x, vx), (y, vy)] ++ loc) b hm r h') :
    EvalExprN world d [] loc (.letValue (.tuple [.bind x, .bind y]) e b) h r h' :=
  .letValue hv (matchPat_tuple2 x y vx vy) hb

private theorem mkF_let_tuple2_wild1 {world : World F} {d : Nat} {loc : Environment F Nat}
    {y : String} {e b : Aiur.Generic.Expr F} {vx vy r : SourceValue F} {h hm h' : Heap F}
    (hv : EvalExprN world d [] loc e h (.tuple [vx, vy]) hm)
    (hb : EvalExprN world d [] ((y, vy) :: loc) b hm r h') :
    EvalExprN world d [] loc (.letValue (.tuple [.wildcard, .bind y]) e b) h r h' :=
  .letValue (bindings := [(y, vy)]) hv (matchPat_tuple2_wild1 y vx vy) hb

private theorem mkF_let_bytes8 {world : World F} {d n : Nat} {loc : Environment F Nat}
    {keyExpr body : Aiur.Generic.Expr F} {kv r : SourceValue F} {h h' : Heap F}
    (htyped : world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore (bytes8Const F n) = true)
    (evKey : EvalExprN world d [] loc keyExpr h kv h)
    (evBody : EvalExprN world d [] (bytes8Env F n ++ loc) body h r h') :
    EvalExprN world d [] loc
      (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) keyExpr "bytes_le") body) h r h' := by
  have hvalEq : ((bytes8Const F n).toValue : SourceValue F) =
      .tuple [.field (byteAt n 0 : F), .field (byteAt n 1 : F),
              .field (byteAt n 2 : F), .field (byteAt n 3 : F),
              .field (byteAt n 4 : F), .field (byteAt n 5 : F),
              .field (byteAt n 6 : F), .field (byteAt n 7 : F)] := by
    simp [bytes8Const, Constant.toValue, Value.mapAddress]
  exact .letValue (hvalEq ▸ EvalExprN.hint evKey htyped)
    (matchPat_array8 "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7" _ _ _ _ _ _ _ _) evBody

private theorem mkF_assertEq_field {world : World F} {d : Nat} {loc : Environment F Nat}
    {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F} {x y : F} {h : Heap F}
    (h1 : EvalExprN world d [] loc e1 h (.field x) h)
    (h2 : EvalExprN world d [] loc e2 h (.field y) h) (heq : x = y) :
    EvalExprN world d [] loc (.builtin (.assertEq a) [e1, e2]) h (.tuple []) h :=
  .builtin (.cons h1 (.cons h2 .nil))
    (by subst heq; simp [Builtin.apply, evalAssertEq, Value.pointerFree])

theorem mkF_match_lit_hit {world : World F} {d : Nat} {loc : Environment F Nat}
    {scrut e0 e1 : Aiur.Generic.Expr F} {c : F} {r : SourceValue F} {h hm h' : Heap F}
    (evs : EvalExprN world d [] loc scrut h (.field c) hm)
    (ev0 : EvalExprN world d [] loc e0 hm r h') :
    EvalExprN world d [] loc (.matchValue scrut [(.literal c, e0), (.wildcard, e1)]) h r h' :=
  .matchValue (bindings := []) evs
    (by simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings])
    ev0

theorem mkF_match_lit_miss {world : World F} {d : Nat} {loc : Environment F Nat}
    {scrut e0 e1 : Aiur.Generic.Expr F} {x c : F} {r : SourceValue F} {h hm h' : Heap F}
    (hne : x ≠ c)
    (evs : EvalExprN world d [] loc scrut h (.field x) hm)
    (ev1 : EvalExprN world d [] loc e1 hm r h') :
    EvalExprN world d [] loc (.matchValue scrut [(.literal c, e0), (.wildcard, e1)]) h r h' :=
  .matchValue (bindings := []) evs
    (by
      have hne' : c ≠ x := Ne.symm hne
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne'])
    ev1

theorem mkF_call {world : World F} {d d' : Nat} {loc : Environment F Nat}
    {nm : String} {args : List (Aiur.Generic.Expr F)} {ws : List (SourceValue F)}
    {r : SourceValue F} {h hm h' : Heap F}
    (hfn : EvalFnN world d' nm ws hm r h')
    (hargs : EvalArgsN world d [] loc args h ws hm)
    (hlt : d' < d := by omega) :
    EvalExprN world d [] loc (.call nm (some []) args) h r h' :=
  .call hlt hargs (by simpa [instanceName, Instance.symbol] using hfn)

/-! #### Unified Byte-Check Sequence Builders (Both `usePair = false` and `usePair = true`) -/

private theorem mkF_check1 {world : World F} {usePair : Bool} {k i0 : Nat}
    {loc : Environment F Nat} {h : Heap F} {v : SourceValue F} {n0 : String}
    (hbc : ByteCheckFwd world usePair)
    (hl0 : loc.find? (·.1 == n0) = some (n0, .field (byteAt k i0 : F)))
    {tail : Aiur.Generic.Expr F} (evTail : EvalExprN world 2 [] loc tail h v h) :
    EvalExprN world 2 [] loc
      (if usePair then
        .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var n0, .literal (0 : F)]) tail
       else
        .letValue .wildcard (.call "U8Byte::check" (some []) [.var n0]) tail) h v h := by
  cases usePair
  · exact mkF_let_wild (mkF_call (hbc (byteAt k i0) (byteAt_lt k i0) h) (.cons (.var hl0) .nil)) evTail
  · exact mkF_let_wild
      (mkF_call (by simpa using hbc (byteAt k i0) 0 (byteAt_lt k i0) (by omega) h)
        (.cons (.var hl0) (.cons .literal .nil))) evTail

private theorem mkF_check2 {world : World F} {usePair : Bool} {k i0 i1 : Nat}
    {loc : Environment F Nat} {h : Heap F} {v : SourceValue F} {n0 n1 : String}
    (hbc : ByteCheckFwd world usePair)
    (hl0 : loc.find? (·.1 == n0) = some (n0, .field (byteAt k i0 : F)))
    (hl1 : loc.find? (·.1 == n1) = some (n1, .field (byteAt k i1 : F)))
    {tail : Aiur.Generic.Expr F} (evTail : EvalExprN world 2 [] loc tail h v h) :
    EvalExprN world 2 [] loc
      (if usePair then
        .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var n0, .var n1]) tail
       else
        .letValue .wildcard (.call "U8Byte::check" (some []) [.var n0])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var n1]) tail)) h v h := by
  cases usePair
  · refine mkF_let_wild (mkF_call (hbc (byteAt k i0) (byteAt_lt k i0) h) (.cons (.var hl0) .nil)) ?_
    exact mkF_let_wild (mkF_call (hbc (byteAt k i1) (byteAt_lt k i1) h) (.cons (.var hl1) .nil)) evTail
  · exact mkF_let_wild
      (mkF_call (hbc (byteAt k i0) (byteAt k i1) (byteAt_lt k i0) (byteAt_lt k i1) h)
        (.cons (.var hl0) (.cons (.var hl1) .nil))) evTail

private theorem mkF_check7_false {world : World F} {k : Nat}
    {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    (hbc : ByteCheckFwd world false)
    {tail : Aiur.Generic.Expr F}
    (evTail : EvalExprN world 2 [] (bytes8Env F k ++ loc) tail h v h) :
    EvalExprN world 2 [] (bytes8Env F k ++ loc)
      (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                  (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                    tail))))))) h v h := by
  refine mkF_let_wild (mkF_call (hbc (byteAt k 0) (byteAt_lt k 0) h) (.cons (.var (by simp [bytes8Env])) .nil)) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 1) (byteAt_lt k 1) h) (.cons (.var (by simp [bytes8Env])) .nil)) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 2) (byteAt_lt k 2) h) (.cons (.var (by simp [bytes8Env])) .nil)) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 3) (byteAt_lt k 3) h) (.cons (.var (by simp [bytes8Env])) .nil)) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 4) (byteAt_lt k 4) h) (.cons (.var (by simp [bytes8Env])) .nil)) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 5) (byteAt_lt k 5) h) (.cons (.var (by simp [bytes8Env])) .nil)) ?_
  exact mkF_let_wild (mkF_call (hbc (byteAt k 6) (byteAt_lt k 6) h) (.cons (.var (by simp [bytes8Env])) .nil)) evTail

private theorem mkF_check7_true {world : World F} {k : Nat}
    {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    (hbc : ByteCheckFwd world true)
    {tail : Aiur.Generic.Expr F}
    (evTail : EvalExprN world 2 [] (bytes8Env F k ++ loc) tail h v h) :
    EvalExprN world 2 [] (bytes8Env F k ++ loc)
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal (0 : F)])
              tail)))) h v h := by
  refine mkF_let_wild (mkF_call (hbc (byteAt k 0) (byteAt k 1) (byteAt_lt k 0) (byteAt_lt k 1) h)
    (.cons (.var (by simp [bytes8Env])) (.cons (.var (by simp [bytes8Env])) .nil))) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 2) (byteAt k 3) (byteAt_lt k 2) (byteAt_lt k 3) h)
    (.cons (.var (by simp [bytes8Env])) (.cons (.var (by simp [bytes8Env])) .nil))) ?_
  refine mkF_let_wild (mkF_call (hbc (byteAt k 4) (byteAt k 5) (byteAt_lt k 4) (byteAt_lt k 5) h)
    (.cons (.var (by simp [bytes8Env])) (.cons (.var (by simp [bytes8Env])) .nil))) ?_
  exact mkF_let_wild (mkF_call (by simpa using hbc (byteAt k 6) 0 (byteAt_lt k 6) (by omega) h)
    (.cons (.var (by simp [bytes8Env])) (.cons .literal .nil))) evTail

private def recompose7ExprF (F : Type) [NatCast F] : Aiur.Generic.Expr F :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
      (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
        (.binary .add (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3"))
          (.binary .add (.binary .mul (.literal ((4294967296 : Nat) : F)) (.var "b4"))
            (.binary .add (.binary .mul (.literal ((1099511627776 : Nat) : F)) (.var "b5"))
              (.binary .mul (.literal ((281474976710656 : Nat) : F)) (.var "b6")))))))

private def recompose7ExprNat : Lower.Expr :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal 256) (.var "b1"))
      (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
        (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
          (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
            (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
              (.binary .mul (.literal 281474976710656) (.var "b6")))))))

private theorem evalF_recompose7 {world : World F} {d k : Nat} {loc : Environment F Nat} {h : Heap F} :
    EvalExprN world d [] (bytes8Env F k ++ loc) (recompose7ExprF F) h
      (.field ((k % natLimit : Nat) : F)) h := by
  have hnat :
      byteAt k 0 + (256 * byteAt k 1 + (65536 * byteAt k 2 + (16777216 * byteAt k 3 +
        (4294967296 * byteAt k 4 + (1099511627776 * byteAt k 5 + 281474976710656 * byteAt k 6))))) =
      k % natLimit := by unfold byteAt natLimit; omega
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
  rw [← hF]; unfold recompose7ExprF
  exact mkF_add (.var (by simp [bytes8Env]))
    (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
      (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
        (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
          (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
            (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
              (mkF_mul .literal (.var (by simp [bytes8Env]))))))))

/-! #### All Core 56-Bit Gadget Forward Builders (`check_u{8,16,24,56}`, `sub_borrow_*`,
`split_32_24`, `mul_56`, `divmod_*`, `pow_56`, `gcd_56`, `shl_56`, `shr_56`) -/

/-- Constructive forward builder for `Prog::check_u8` (`x < 256`, both `usePair` tiers). -/
theorem evalFnN_check_u8_mk {world : World F} {usePair : Bool}
    (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "check_u8") [("x", .field)]
      (qualifyExprF F (checkU8Fn usePair).body))
    {k : Nat} (hk : k < 256) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u8") [.field (k : F)] h (.tuple []) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  cases usePair
  · rw [show (checkU8Fn false).body = .call "U8Byte::check" (some []) [.var "x"] from rfl]
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    exact mkF_call (hbc k hk h) (.cons (.var (by simp)) .nil)
  · rw [show (checkU8Fn true).body =
      .letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "x", .literal 0]) (.tuple []) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      Option.map_some, List.map, Nat.cast_zero, qualifyName_u8_from_fields, List.zip, List.zipWith]
    exact mkF_let_wild
      (mkF_call (by simpa using hbc k 0 hk (by omega) h) (.cons (.var (by simp)) (.cons .literal .nil)))
      (.tuple .nil)

/-- Constructive forward builder for `Prog::check_u16` (`x < 65536`, both `usePair` tiers). -/
theorem evalFnN_check_u16_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "check_u16") [("x", .field)]
      (qualifyExprF F (checkU16Fn usePair).body))
    {k : Nat} (hk : k < 65536) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u16") [.field (k : F)] h (.tuple []) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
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
  have hTail : EvalExprN world 2 [] (bytes8Env F k ++ [("x", .field (k : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b2", .literal (0 : F)])
        (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b3", .literal (0 : F)])
          (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b4", .literal (0 : F)])
            (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b5", .literal (0 : F)])
              (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b6", .literal (0 : F)])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b7", .literal (0 : F)])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "u16: bytes do not recompose"))
                    [.binary .add (.var "b0") (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")), .var "x"])
                    (.tuple [])))))))) h (.tuple []) h := by
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb2])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb3])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb4])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb5])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb6])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb7])) ?_
    exact mkF_let_wild (mkF_assertEq_field
      (mkF_add (.var (by simp [bytes8Env])) (mkF_mul .literal (.var (by simp [bytes8Env]))))
      (.var (by simp [bytes8Env])) hrec) (.tuple .nil)
  cases usePair
  · rw [show (checkU16Fn false).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
            (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b2", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b3", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b4", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b5", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b6", .literal 0])
                      (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b7", .literal 0])
                        (.letValue .wildcard (.builtin (.assertEq (assertion "u16: bytes do not recompose"))
                          [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")), .var "x"])
                          (.tuple [])))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check2 (usePair := false) (k := k) (i0 := 0) (i1 := 1) hbc
      (by simp [bytes8Env]) (by simp [bytes8Env]) hTail
  · rw [show (checkU16Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b2", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b3", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b4", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b5", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b6", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (assertion "u16: high bytes must be zero")) [.var "b7", .literal 0])
                      (.letValue .wildcard (.builtin (.assertEq (assertion "u16: bytes do not recompose"))
                        [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")), .var "x"])
                        (.tuple []))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check2 (usePair := true) (k := k) (i0 := 0) (i1 := 1) hbc
      (by simp [bytes8Env]) (by simp [bytes8Env]) hTail

/-- Constructive forward builder for `Prog::check_u24` (`x < 2^24`, both `usePair` tiers). -/
theorem evalFnN_check_u24_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    {k : Nat} (hk : k < 16777216) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u24") [.field (k : F)] h (.tuple []) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  have hb3 : byteAt k 3 = 0 := byteAt_eq_zero (by omega)
  have hb4 : byteAt k 4 = 0 := byteAt_eq_zero (by omega)
  have hb5 : byteAt k 5 = 0 := byteAt_eq_zero (by omega)
  have hb6 : byteAt k 6 = 0 := byteAt_eq_zero (by omega)
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by omega)
  have hrec : (byteAt k 0 : F) + (((256 : Nat) : F) * (byteAt k 1 : F) +
      ((65536 : Nat) : F) * (byteAt k 2 : F)) = (k : F) := by
    have hnat : byteAt k 0 + (256 * byteAt k 1 + 65536 * byteAt k 2) = k := by unfold byteAt; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hTail : EvalExprN world 2 [] (bytes8Env F k ++ [("x", .field (k : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b3", .literal (0 : F)])
        (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b4", .literal (0 : F)])
          (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b5", .literal (0 : F)])
            (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b6", .literal (0 : F)])
              (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b7", .literal (0 : F)])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u24: bytes do not recompose"))
                  [.binary .add (.var "b0")
                    (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
                      (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))), .var "x"])
                  (.tuple []))))))) h (.tuple []) h := by
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb3])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb4])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb5])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb6])) ?_
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb7])) ?_
    exact mkF_let_wild (mkF_assertEq_field
      (mkF_add (.var (by simp [bytes8Env]))
        (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
          (mkF_mul .literal (.var (by simp [bytes8Env])))))
      (.var (by simp [bytes8Env])) hrec) (.tuple .nil)
  cases usePair
  · rw [show (checkU24Fn false).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
              (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b3", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b4", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b5", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b6", .literal 0])
                      (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b7", .literal 0])
                        (.letValue .wildcard (.builtin (.assertEq (assertion "u24: bytes do not recompose"))
                          [.binary .add (.var "b0")
                            (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                              (.binary .mul (.literal 65536) (.var "b2"))), .var "x"])
                          (.tuple [])))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    refine mkF_check2 (usePair := false) (k := k) (i0 := 0) (i1 := 1) hbc
      (by simp [bytes8Env]) (by simp [bytes8Env]) ?_
    exact mkF_check1 (usePair := false) (k := k) (i0 := 2) hbc (by simp [bytes8Env]) hTail
  · rw [show (checkU24Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b3", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b4", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b5", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b6", .literal 0])
                    (.letValue .wildcard (.builtin (.assertEq (assertion "u24: high bytes must be zero")) [.var "b7", .literal 0])
                      (.letValue .wildcard (.builtin (.assertEq (assertion "u24: bytes do not recompose"))
                        [.binary .add (.var "b0")
                          (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                            (.binary .mul (.literal 65536) (.var "b2"))), .var "x"])
                        (.tuple []))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    refine mkF_check2 (usePair := true) (k := k) (i0 := 0) (i1 := 1) hbc
      (by simp [bytes8Env]) (by simp [bytes8Env]) ?_
    exact mkF_check1 (usePair := true) (k := k) (i0 := 2) hbc (by simp [bytes8Env]) hTail

/-- Constructive forward builder for `Prog::check_u56` (`x < 2^56`, both `usePair` tiers). -/
theorem evalFnN_check_u56_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    {k : Nat} (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u56") [.field (k : F)] h (.tuple []) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by unfold natLimit at hk; omega)
  have hmod : k % natLimit = k := Nat.mod_eq_of_lt hk
  have hTail : EvalExprN world 2 [] (bytes8Env F k ++ [("x", .field (k : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "u56: top byte must be zero")) [.var "b7", .literal (0 : F)])
        (.letValue .wildcard (.builtin (.assertEq (assertion "u56: bytes do not recompose"))
          [recompose7ExprF F, .var "x"]) (.tuple []))) h (.tuple []) h := by
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb7])) ?_
    exact mkF_let_wild (mkF_assertEq_field (evalF_recompose7 (world := world) (d := 2))
      (.var (by simp [bytes8Env]; rfl)) (by simp [hmod])) (.tuple .nil)
  cases usePair
  · rw [show (checkU56Fn false).body =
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
                      (.letValue .wildcard (.builtin (.assertEq (assertion "u56: top byte must be zero")) [.var "b7", .literal 0])
                        (.letValue .wildcard (.builtin (.assertEq (assertion "u56: bytes do not recompose"))
                          [recompose7ExprNat, .var "x"]) (.tuple [])))))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_false hbc hTail
  · rw [show (checkU56Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "u56: top byte must be zero")) [.var "b7", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "u56: bytes do not recompose"))
                    [recompose7ExprNat, .var "x"]) (.tuple []))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_true hbc hTail

/-- Constructive forward builder for `Prog::sub_borrow_56` (`a, b < 2^56`, both `usePair` tiers). -/
theorem evalFnN_sub_borrow_56_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "sub_borrow_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  let zNat : Nat := a + natLimit - b
  have hzF : (a : F) - (b : F) + (natLimit : F) = (zNat : F) := by
    have hadd : zNat + b = a + natLimit := Nat.sub_add_cancel (by omega)
    have hcast : (zNat : F) + (b : F) = (a : F) + (natLimit : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hb7_eq : byteAt zNat 7 = if b ≤ a then 1 else 0 := by
    dsimp only [zNat, byteAt]; unfold natLimit at *; split <;> omega
  have hb7_bool : (byteAt zNat 7 : F) * ((byteAt zNat 7 : F) - (1 : F)) = (0 : F) := by
    rw [hb7_eq]; split <;> simp
  have hrecomp :
      ((zNat % natLimit : Nat) : F) + (natLimit : F) * (byteAt zNat 7 : F) = (zNat : F) := by
    have hnat : zNat % natLimit + natLimit * byteAt zNat 7 = zNat := by
      dsimp only [zNat, byteAt]; unfold natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (byteAt zNat 7 : F) * ((zNat % natLimit : Nat) : F) = ((a - b : Nat) : F) := by
    rw [hb7_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have hmod : zNat % natLimit = a - b := by dsimp only [zNat]; unfold natLimit at *; omega
      rw [hmod]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  have hTail : EvalExprN world 2 []
      (bytes8Env F zNat ++ [("z", .field (zNat : F)), ("x", .field (a : F)), ("y", .field (b : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_56: b7 not boolean"))
        [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal (1 : F))), .literal (0 : F)])
        (.letValue (.bind "lo") (recompose7ExprF F)
          (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_56: recomposition failed"))
            [.binary .add (.var "lo") (.binary .mul (.literal (natLimit : F)) (.var "b7")), .var "z"])
            (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"]))))
      h (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_mul (.var (by simp [bytes8Env])) (mkF_sub (.var (by simp [bytes8Env])) .literal))
        .literal hb7_bool) ?_
    refine mkF_let_bind (evalF_recompose7 (world := world) (d := 2)) ?_
    refine mkF_let_wild
      (mkF_assertEq_field
        (mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp [bytes8Env]))))
        (.var (by simp [bytes8Env])) hrecomp) ?_
    refine .tuple (.cons (middle := h) ?_ (.cons ?_ .nil))
    · rw [← hres0]; exact mkF_mul (.var (by simp [bytes8Env])) (.var (by simp))
    · rw [← hb7_eq]; exact .var (by simp [bytes8Env])
  cases usePair
  · rw [show (subBorrow56Fn false).body =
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
                        (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_56: b7 not boolean"))
                          [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal 1)), .literal 0])
                          (.letValue (.bind "lo") recompose7ExprNat
                            (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_56: recomposition failed"))
                              [.binary .add (.var "lo") (.binary .mul (.literal natLimit) (.var "b7")), .var "z"])
                              (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"])))))))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      Nat.cast_one, qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine mkF_let_bytes8 (n := zNat) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_false hbc hTail
  · rw [show (subBorrow56Fn true).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal natLimit))
        (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                            .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
          (.hint (.array .field 8) (.var "z") "bytes_le")
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
                (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_56: b7 not boolean"))
                    [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal 1)), .literal 0])
                    (.letValue (.bind "lo") recompose7ExprNat
                      (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_56: recomposition failed"))
                        [.binary .add (.var "lo") (.binary .mul (.literal natLimit) (.var "b7")), .var "z"])
                        (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"]))))))))) from rfl]
    simp only [recompose7ExprNat, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      Nat.cast_one, qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine mkF_let_bytes8 (n := zNat) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_true hbc hTail

/-- Constructive forward builder for `Prog::sub_borrow_u8` (`a, b < 256`, both `usePair` tiers). -/
theorem evalFnN_sub_borrow_u8_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "sub_borrow_u8") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrowU8Fn usePair).body))
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 2 (qualified "sub_borrow_u8") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  let zNat : Nat := a + 256 - b
  have hzF : (a : F) - (b : F) + ((256 : Nat) : F) = (zNat : F) := by
    have hadd : zNat + b = a + 256 := Nat.sub_add_cancel (by omega)
    have hcast : (zNat : F) + (b : F) = (a : F) + ((256 : Nat) : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hb1_eq : byteAt zNat 1 = if b ≤ a then 1 else 0 := by
    dsimp only [zNat, byteAt]; split <;> omega
  have hb1_bool : (byteAt zNat 1 : F) * ((byteAt zNat 1 : F) - (1 : F)) = (0 : F) := by
    rw [hb1_eq]; split <;> simp
  have hrecomp : (byteAt zNat 0 : F) + ((256 : Nat) : F) * (byteAt zNat 1 : F) = (zNat : F) := by
    have hnat : byteAt zNat 0 + 256 * byteAt zNat 1 = zNat := by dsimp only [zNat, byteAt]; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (byteAt zNat 1 : F) * (byteAt zNat 0 : F) = ((a - b : Nat) : F) := by
    rw [hb1_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have h0 : byteAt zNat 0 = a - b := by dsimp only [zNat, byteAt]; omega
      rw [h0]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  let wit : Constant F := .tuple [.field (byteAt zNat 1 : F), .field (byteAt zNat 0 : F)]
  have hvalEq : (wit.toValue : SourceValue F) = .tuple [.field (byteAt zNat 1 : F), .field (byteAt zNat 0 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  have hTail : EvalExprN world 2 []
      ([("b1", .field (byteAt zNat 1 : F)), ("b0", .field (byteAt zNat 0 : F))] ++
        [("z", .field (zNat : F)), ("x", .field (a : F)), ("y", .field (b : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u8: b1 not boolean"))
        [.binary .mul (.var "b1") (.binary .sub (.var "b1") (.literal (1 : F))), .literal (0 : F)])
        (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u8: recomposition failed"))
          [.binary .add (.var "b0") (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")), .var "z"])
          (.tuple [.binary .mul (.var "b1") (.var "b0"), .var "b1"])))
      h (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_mul (.var (by simp)) (mkF_sub (.var (by simp)) .literal)) .literal hb1_bool) ?_
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp))))
        (.var (by simp)) hrecomp) ?_
    refine .tuple (.cons (middle := h) ?_ (.cons ?_ .nil))
    · rw [← hres0]; exact mkF_mul (.var (by simp)) (.var (by simp))
    · rw [← hb1_eq]; exact .var (by simp)
  cases usePair
  · rw [show (subBorrowU8Fn false).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal 256))
        (.letValue (.tuple [.bind "b1", .bind "b0"])
          (.hint (.tuple [.field, .field]) (.tuple [.var "z", .literal 256]) "ixcc.divmod")
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
            (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u8: b1 not boolean"))
              [.binary .mul (.var "b1") (.binary .sub (.var "b1") (.literal 1)), .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u8: recomposition failed"))
                [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")), .var "z"])
                (.tuple [.binary .mul (.var "b1") (.var "b0"), .var "b1"]))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine mkF_let_tuple2
      (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons .literal .nil)))
        (hh.typed_tup2 _ _)) ?_
    exact mkF_check1 (usePair := false) (k := zNat) (i0 := 0) hbc (by simp) hTail
  · rw [show (subBorrowU8Fn true).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal 256))
        (.letValue (.tuple [.bind "b1", .bind "b0"])
          (.hint (.tuple [.field, .field]) (.tuple [.var "z", .literal 256]) "ixcc.divmod")
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u8: b1 not boolean"))
              [.binary .mul (.var "b1") (.binary .sub (.var "b1") (.literal 1)), .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u8: recomposition failed"))
                [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")), .var "z"])
                (.tuple [.binary .mul (.var "b1") (.var "b0"), .var "b1"]))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine mkF_let_tuple2
      (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons .literal .nil)))
        (hh.typed_tup2 _ _)) ?_
    exact mkF_check1 (usePair := true) (k := zNat) (i0 := 0) hbc (by simp) hTail

/-- Constructive forward builder for `Prog::sub_borrow_u16` (`a, b < 65536`, both `usePair` tiers). -/
theorem evalFnN_sub_borrow_u16_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "sub_borrow_u16") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrowU16Fn usePair).body))
    {a b : Nat} (ha : a < 65536) (hb : b < 65536) (h : Heap F) :
    EvalFnN world 2 (qualified "sub_borrow_u16") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  let zNat : Nat := a + 65536 - b
  have hzF : (a : F) - (b : F) + ((65536 : Nat) : F) = (zNat : F) := by
    have hadd : zNat + b = a + 65536 := Nat.sub_add_cancel (by omega)
    have hcast : (zNat : F) + (b : F) = (a : F) + ((65536 : Nat) : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hb2_eq : byteAt zNat 2 = if b ≤ a then 1 else 0 := by
    dsimp only [zNat, byteAt]; split <;> omega
  have hb2_bool : (byteAt zNat 2 : F) * ((byteAt zNat 2 : F) - (1 : F)) = (0 : F) := by
    rw [hb2_eq]; split <;> simp
  have hloF : (byteAt zNat 0 : F) + ((256 : Nat) : F) * (byteAt zNat 1 : F) = ((zNat % 65536 : Nat) : F) := by
    have hnat : byteAt zNat 0 + 256 * byteAt zNat 1 = zNat % 65536 := by dsimp only [byteAt]; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp : ((zNat % 65536 : Nat) : F) + ((65536 : Nat) : F) * (byteAt zNat 2 : F) = (zNat : F) := by
    have hnat : zNat % 65536 + 65536 * byteAt zNat 2 = zNat := by dsimp only [zNat, byteAt]; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (byteAt zNat 2 : F) * ((zNat % 65536 : Nat) : F) = ((a - b : Nat) : F) := by
    rw [hb2_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have h0 : zNat % 65536 = a - b := by dsimp only [zNat]; omega
      rw [h0]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  have hvalEq : ((bytes4Const F zNat).toValue : SourceValue F) =
      .tuple [.field (byteAt zNat 0 : F), .field (byteAt zNat 1 : F),
              .field (byteAt zNat 2 : F), .field (byteAt zNat 3 : F)] := by
    simp [bytes4Const, Constant.toValue, Value.mapAddress]
  have hTail : EvalExprN world 2 []
      ([("b0", .field (byteAt zNat 0 : F)), ("b1", .field (byteAt zNat 1 : F)),
        ("b2", .field (byteAt zNat 2 : F))] ++
        [("z", .field (zNat : F)), ("x", .field (a : F)), ("y", .field (b : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u16: b2 not boolean"))
        [.binary .mul (.var "b2") (.binary .sub (.var "b2") (.literal (1 : F))), .literal (0 : F)])
        (.letValue (.bind "lo") (.binary .add (.var "b0") (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")))
          (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u16: recomposition failed"))
            [.binary .add (.var "lo") (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2")), .var "z"])
            (.tuple [.binary .mul (.var "b2") (.var "lo"), .var "b2"]))))
      h (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_mul (.var (by simp)) (mkF_sub (.var (by simp)) .literal)) .literal hb2_bool) ?_
    refine mkF_let_bind (v := .field ((zNat % 65536 : Nat) : F))
      (by rw [← hloF]; exact mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp)))) ?_
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp))))
        (.var (by simp)) hrecomp) ?_
    refine .tuple (.cons (middle := h) ?_ (.cons ?_ .nil))
    · rw [← hres0]; exact mkF_mul (.var (by simp)) (.var (by simp))
    · rw [← hb2_eq]; exact .var (by simp)
  cases usePair
  · rw [show (subBorrowU16Fn false).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal 65536))
        (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .wildcard])
          (.hint (.array .field 4) (.var "z") "u32.bytes")
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
              (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u16: b2 not boolean"))
                [.binary .mul (.var "b2") (.binary .sub (.var "b2") (.literal 1)), .literal 0])
                (.letValue (.bind "lo") (.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")))
                  (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u16: recomposition failed"))
                    [.binary .add (.var "lo") (.binary .mul (.literal 65536) (.var "b2")), .var "z"])
                    (.tuple [.binary .mul (.var "b2") (.var "lo"), .var "b2"]))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine .letValue (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (hh.typed_arr4 _ _ _ _))
      (matchPat_array4_wild3 "b0" "b1" "b2" _ _ _ _) ?_
    exact mkF_check2 (usePair := false) (k := zNat) (i0 := 0) (i1 := 1) hbc (by simp) (by simp) hTail
  · rw [show (subBorrowU16Fn true).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal 65536))
        (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .wildcard])
          (.hint (.array .field 4) (.var "z") "u32.bytes")
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
            (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u16: b2 not boolean"))
              [.binary .mul (.var "b2") (.binary .sub (.var "b2") (.literal 1)), .literal 0])
              (.letValue (.bind "lo") (.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "b1")))
                (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u16: recomposition failed"))
                  [.binary .add (.var "lo") (.binary .mul (.literal 65536) (.var "b2")), .var "z"])
                  (.tuple [.binary .mul (.var "b2") (.var "lo"), .var "b2"])))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine .letValue (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (hh.typed_arr4 _ _ _ _))
      (matchPat_array4_wild3 "b0" "b1" "b2" _ _ _ _) ?_
    exact mkF_check2 (usePair := true) (k := zNat) (i0 := 0) (i1 := 1) hbc (by simp) (by simp) hTail

/-- Constructive forward builder for `Prog::sub_borrow_u32` (`a, b < 2^32`, both `usePair` tiers). -/
theorem evalFnN_sub_borrow_u32_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "sub_borrow_u32") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrowU32Fn usePair).body))
    {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (h : Heap F) :
    EvalFnN world 2 (qualified "sub_borrow_u32") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  let zNat : Nat := a + 4294967296 - b
  let loNat : Nat := zNat % 4294967296
  let b4Nat : Nat := zNat / 4294967296
  have hzF : (a : F) - (b : F) + ((4294967296 : Nat) : F) = (zNat : F) := by
    have hadd : zNat + b = a + 4294967296 := Nat.sub_add_cancel (by omega)
    have hcast : (zNat : F) + (b : F) = (a : F) + ((4294967296 : Nat) : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hb4_eq : b4Nat = if b ≤ a then 1 else 0 := by
    dsimp only [b4Nat, zNat]; split <;> omega
  have hb4_bool : (b4Nat : F) * ((b4Nat : F) - (1 : F)) = (0 : F) := by
    rw [hb4_eq]; split <;> simp
  have hloF :
      (byteAt loNat 0 : F) + (((256 : Nat) : F) * (byteAt loNat 1 : F) +
        (((65536 : Nat) : F) * (byteAt loNat 2 : F) + ((16777216 : Nat) : F) * (byteAt loNat 3 : F))) =
      (loNat : F) := by
    have hnat : byteAt loNat 0 + (256 * byteAt loNat 1 + (65536 * byteAt loNat 2 + 16777216 * byteAt loNat 3)) = loNat := by
      dsimp only [loNat, byteAt]; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp : (loNat : F) + ((4294967296 : Nat) : F) * (b4Nat : F) = (zNat : F) := by
    have hnat : loNat + 4294967296 * b4Nat = zNat := by dsimp only [loNat, b4Nat]; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (b4Nat : F) * (loNat : F) = ((a - b : Nat) : F) := by
    rw [hb4_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have h0 : loNat = a - b := by dsimp only [loNat, zNat]; omega
      rw [h0]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  let witDiv : Constant F := .tuple [.field (b4Nat : F), .field (loNat : F)]
  have hvalDiv : (witDiv.toValue : SourceValue F) = .tuple [.field (b4Nat : F), .field (loNat : F)] := by
    simp [witDiv, Constant.toValue, Value.mapAddress]
  have hvalB4 : ((bytes4Const F loNat).toValue : SourceValue F) =
      .tuple [.field (byteAt loNat 0 : F), .field (byteAt loNat 1 : F),
              .field (byteAt loNat 2 : F), .field (byteAt loNat 3 : F)] := by
    simp [bytes4Const, Constant.toValue, Value.mapAddress]
  have hTail : EvalExprN world 2 []
      ([("b0", .field (byteAt loNat 0 : F)), ("b1", .field (byteAt loNat 1 : F)),
        ("b2", .field (byteAt loNat 2 : F)), ("b3", .field (byteAt loNat 3 : F))] ++
       ([("b4", .field (b4Nat : F)), ("loH", .field (loNat : F))] ++
        [("z", .field (zNat : F)), ("x", .field (a : F)), ("y", .field (b : F))]))
      (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u32: b4 not boolean"))
        [.binary .mul (.var "b4") (.binary .sub (.var "b4") (.literal (1 : F))), .literal (0 : F)])
        (.letValue (.bind "lo")
          (.binary .add (.var "b0")
            (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
              (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
                (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3")))))
          (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u32: recomposition failed"))
            [.binary .add (.var "lo") (.binary .mul (.literal ((4294967296 : Nat) : F)) (.var "b4")), .var "z"])
            (.tuple [.binary .mul (.var "b4") (.var "lo"), .var "b4"]))))
      h (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_mul (.var (by simp)) (mkF_sub (.var (by simp)) .literal)) .literal hb4_bool) ?_
    refine mkF_let_bind (v := .field (loNat : F))
      (by
        rw [← hloF]
        exact mkF_add (.var (by simp))
          (mkF_add (mkF_mul .literal (.var (by simp)))
            (mkF_add (mkF_mul .literal (.var (by simp))) (mkF_mul .literal (.var (by simp)))))) ?_
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp))))
        (.var (by simp)) hrecomp) ?_
    refine .tuple (.cons (middle := h) ?_ (.cons ?_ .nil))
    · rw [← hres0]; exact mkF_mul (.var (by simp)) (.var (by simp))
    · rw [← hb4_eq]; exact .var (by simp)
  cases usePair
  · rw [show (subBorrowU32Fn false).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal 4294967296))
        (.letValue (.tuple [.bind "b4", .bind "loH"])
          (.hint (.tuple [.field, .field]) (.tuple [.var "z", .literal 4294967296]) "ixcc.divmod")
          (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
            (.hint (.array .field 4) (.var "loH") "u32.bytes")
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
                  (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
                    (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u32: b4 not boolean"))
                      [.binary .mul (.var "b4") (.binary .sub (.var "b4") (.literal 1)), .literal 0])
                      (.letValue (.bind "lo")
                        (.binary .add (.var "b0")
                          (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                            (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                              (.binary .mul (.literal 16777216) (.var "b3")))))
                        (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u32: recomposition failed"))
                          [.binary .add (.var "lo") (.binary .mul (.literal 4294967296) (.var "b4")), .var "z"])
                          (.tuple [.binary .mul (.var "b4") (.var "lo"), .var "b4"])))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine mkF_let_tuple2
      (hvalDiv ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons .literal .nil)))
        (hh.typed_tup2 _ _)) ?_
    refine .letValue (hvalB4 ▸ EvalExprN.hint (.var (by simp; rfl)) (hh.typed_arr4 _ _ _ _))
      (matchPat_array4 "b0" "b1" "b2" "b3" _ _ _ _) ?_
    refine mkF_check2 (usePair := false) (k := loNat) (i0 := 0) (i1 := 1) hbc (by simp) (by simp) ?_
    exact mkF_check2 (usePair := false) (k := loNat) (i0 := 2) (i1 := 3) hbc (by simp) (by simp) hTail
  · rw [show (subBorrowU32Fn true).body =
      .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal 4294967296))
        (.letValue (.tuple [.bind "b4", .bind "loH"])
          (.hint (.tuple [.field, .field]) (.tuple [.var "z", .literal 4294967296]) "ixcc.divmod")
          (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
            (.hint (.array .field 4) (.var "loH") "u32.bytes")
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
                (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u32: b4 not boolean"))
                  [.binary .mul (.var "b4") (.binary .sub (.var "b4") (.literal 1)), .literal 0])
                  (.letValue (.bind "lo")
                    (.binary .add (.var "b0")
                      (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                        (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                          (.binary .mul (.literal 16777216) (.var "b3")))))
                    (.letValue .wildcard (.builtin (.assertEq (assertion "sub_borrow_u32: recomposition failed"))
                      [.binary .add (.var "lo") (.binary .mul (.literal 4294967296) (.var "b4")), .var "z"])
                      (.tuple [.binary .mul (.var "b4") (.var "lo"), .var "b4"])))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bind (v := .field (zNat : F))
      (by rw [← hzF]; exact mkF_add (mkF_sub (.var (by simp)) (.var (by simp))) .literal) ?_
    refine mkF_let_tuple2
      (hvalDiv ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons .literal .nil)))
        (hh.typed_tup2 _ _)) ?_
    refine .letValue (hvalB4 ▸ EvalExprN.hint (.var (by simp; rfl)) (hh.typed_arr4 _ _ _ _))
      (matchPat_array4 "b0" "b1" "b2" "b3" _ _ _ _) ?_
    refine mkF_check2 (usePair := true) (k := loNat) (i0 := 0) (i1 := 1) hbc (by simp) (by simp) ?_
    exact mkF_check2 (usePair := true) (k := loNat) (i0 := 2) (i1 := 3) hbc (by simp) (by simp) hTail

/-- Constructive forward builder for `Prog::split_32_24` (`k < 2^56`, both `usePair` tiers). -/
theorem evalFnN_split_32_24_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hprov : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    {k : Nat} (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "split_32_24") [.field (k : F)] h
      (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h := by
  refine .intro (hprov _ (by simp [Value.type])) ?_
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by unfold natLimit at hk; omega)
  have hloF :
      (byteAt k 0 : F) + (((256 : Nat) : F) * (byteAt k 1 : F) +
        (((65536 : Nat) : F) * (byteAt k 2 : F) + ((16777216 : Nat) : F) * (byteAt k 3 : F))) =
      ((k % 4294967296 : Nat) : F) := by
    have hnat : byteAt k 0 + (256 * byteAt k 1 + (65536 * byteAt k 2 + 16777216 * byteAt k 3)) =
        k % 4294967296 := by unfold byteAt; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hhiF :
      (byteAt k 4 : F) + (((256 : Nat) : F) * (byteAt k 5 : F) + ((65536 : Nat) : F) * (byteAt k 6 : F)) =
      ((k / 4294967296 : Nat) : F) := by
    have hnat : byteAt k 4 + (256 * byteAt k 5 + 65536 * byteAt k 6) = k / 4294967296 := by
      unfold byteAt natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp :
      ((k % 4294967296 : Nat) : F) + ((2 ^ 32 : Nat) : F) * ((k / 4294967296 : Nat) : F) = (k : F) := by
    have hnat : k % 4294967296 + 2 ^ 32 * (k / 4294967296) = k := by omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hTail : EvalExprN world 2 [] (bytes8Env F k ++ [("x", .field (k : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "split_32_24: top byte must be zero")) [.var "b7", .literal (0 : F)])
        (.letValue (.bind "lo")
          (.binary .add (.var "b0")
            (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
              (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
                (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3")))))
          (.letValue (.bind "hi")
            (.binary .add (.var "b4")
              (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b5"))
                (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b6"))))
            (.letValue .wildcard (.builtin (.assertEq (assertion "split_32_24: recomposition failed"))
              [.binary .add (.var "lo") (.binary .mul (.literal ((2 ^ 32 : Nat) : F)) (.var "hi")), .var "x"])
              (.tuple [.var "lo", .var "hi"])))))
      h (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h := by
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb7])) ?_
    refine mkF_let_bind (hm := h) (v := .field ((k % 4294967296 : Nat) : F)) ?_ ?_
    · rw [← hloF]
      exact mkF_add (.var (by simp [bytes8Env]))
        (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
          (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
            (mkF_mul .literal (.var (by simp [bytes8Env])))))
    · refine mkF_let_bind (hm := h) (v := .field ((k / 4294967296 : Nat) : F)) ?_ ?_
      · rw [← hhiF]
        exact mkF_add (.var (by simp [bytes8Env]))
          (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
            (mkF_mul .literal (.var (by simp [bytes8Env]))))
      · refine mkF_let_wild (mkF_assertEq_field
          (mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp))))
          (.var (by simp [bytes8Env])) hrecomp) ?_
        exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
  cases usePair
  · rw [show (split32_24Fn false).body =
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
                      (.letValue .wildcard (.builtin (.assertEq (assertion "split_32_24: top byte must be zero")) [.var "b7", .literal 0])
                        (.letValue (.bind "lo")
                          (.binary .add (.var "b0")
                            (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                              (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                                (.binary .mul (.literal 16777216) (.var "b3")))))
                          (.letValue (.bind "hi")
                            (.binary .add (.var "b4")
                              (.binary .add (.binary .mul (.literal 256) (.var "b5"))
                                (.binary .mul (.literal 65536) (.var "b6"))))
                            (.letValue .wildcard (.builtin (.assertEq (assertion "split_32_24: recomposition failed"))
                              [.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "hi")), .var "x"])
                              (.tuple [.var "lo", .var "hi"])))))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_false hbc hTail
  · rw [show (split32_24Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "split_32_24: top byte must be zero")) [.var "b7", .literal 0])
                  (.letValue (.bind "lo")
                    (.binary .add (.var "b0")
                      (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                        (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                          (.binary .mul (.literal 16777216) (.var "b3")))))
                    (.letValue (.bind "hi")
                      (.binary .add (.var "b4")
                        (.binary .add (.binary .mul (.literal 256) (.var "b5"))
                          (.binary .mul (.literal 65536) (.var "b6"))))
                      (.letValue .wildcard (.builtin (.assertEq (assertion "split_32_24: recomposition failed"))
                        [.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "hi")), .var "x"])
                        (.tuple [.var "lo", .var "hi"]))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_true hbc hTail

/-- Constructive forward builder for `Prog::mul_56` (`a, b < 2^56`, `a * b < 2^56`). -/
theorem evalFnN_mul_56_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (hab : a * b < natLimit) (h : Heap F) :
    EvalFnN world 3 (qualified "mul_56") [.field (a : F), .field (b : F)] h
      (.field ((a * b : Nat) : F)) h := by
  refine .intro (hpMul _ (by simp [Value.type])) ?_
  rw [show mul56Fn.body =
    .letValue (.tuple [.bind "xlo", .bind "xhi"]) (.call "split_32_24" (some []) [.var "x"])
      (.letValue (.tuple [.bind "ylo", .bind "yhi"]) (.call "split_32_24" (some []) [.var "y"])
        (.letValue .wildcard (.builtin (.assertEq (assertion "mul_56: high product overflow"))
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
    Option.map_some, List.map, Nat.cast_zero, qualifyName_split_32_24, qualifyName_check_u24,
    qualifyName_check_u56, List.zip, List.zipWith]
  let alo : Nat := a % 4294967296
  let ahi : Nat := a / 4294967296
  let blo : Nat := b % 4294967296
  let bhi : Nat := b / 4294967296
  have ha_eq : a = alo + 4294967296 * ahi := by dsimp only [alo, ahi]; omega
  have hb_eq : b = blo + 4294967296 * bhi := by dsimp only [blo, bhi]; omega
  have hprod_eq : a * b = alo * blo + 4294967296 * (alo * bhi + ahi * blo) +
      4294967296 * 4294967296 * (ahi * bhi) := by rw [ha_eq, hb_eq]; ring
  have hhi0 : ahi * bhi = 0 := by
    by_contra hne
    have hge1 : 1 ≤ ahi * bhi := Nat.pos_of_ne_zero hne
    have hbig : 4294967296 * 4294967296 ≤ a * b := by
      have h1 := Nat.mul_le_mul_left (4294967296 * 4294967296) hge1
      omega
    unfold natLimit at hab; omega
  let mid : Nat := alo * bhi + ahi * blo
  let lo : Nat := alo * blo
  have hprod_ab : lo + 4294967296 * mid = a * b := by
    dsimp only [lo, mid]; rw [hprod_eq, hhi0]; ring
  have hmid_lt : mid < 16777216 := by unfold natLimit at hab; omega
  have hlo_lt : lo < natLimit := by omega
  have hhi0F : (ahi : F) * (bhi : F) = (0 : F) := by
    have := congrArg (Nat.cast : Nat → F) hhi0; simpa [Nat.cast_mul] using this
  have hmidF : (alo : F) * (bhi : F) + (ahi : F) * (blo : F) = (mid : F) := by
    simp [mid, Nat.cast_add, Nat.cast_mul]
  have hloF : (alo : F) * (blo : F) = (lo : F) := by simp [lo, Nat.cast_mul]
  have hprodF : (lo : F) + ((2 ^ 32 : Nat) : F) * (mid : F) = ((a * b : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hprod_ab; simpa [Nat.cast_add, Nat.cast_mul] using this
  refine mkF_let_tuple2
    (mkF_call (evalFnN_split_32_24_mk hh hbc hpSplit ha h) (.cons (.var (by simp)) .nil)) ?_
  refine mkF_let_tuple2
    (mkF_call (evalFnN_split_32_24_mk hh hbc hpSplit hb h) (.cons (.var (by simp)) .nil)) ?_
  refine mkF_let_wild
    (mkF_assertEq_field (mkF_mul (.var (by simp [ahi])) (.var (by simp [bhi]))) .literal hhi0F) ?_
  refine mkF_let_bind (hm := h) (v := .field (mid : F)) ?_ ?_
  · rw [← hmidF]
    exact mkF_add (mkF_mul (.var (by simp [alo])) (.var (by simp [bhi])))
      (mkF_mul (.var (by simp [ahi])) (.var (by simp [blo])))
  refine mkF_let_wild
    (mkF_call (evalFnN_check_u24_mk hh hbc hpU24 hmid_lt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkF_let_bind (v := .field (lo : F))
    (by rw [← hloF]; exact mkF_mul (.var (by simp [alo])) (.var (by simp [blo]))) ?_
  refine mkF_let_wild
    (mkF_call (evalFnN_check_u56_mk hh hbc hpU56 hlo_lt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkF_let_bind (v := .field ((a * b : Nat) : F))
    (by rw [← hprodF]; exact mkF_add (.var (by simp)) (mkF_mul .literal (.var (by simp)))) ?_
  refine mkF_let_wild
    (mkF_call (evalFnN_check_u56_mk hh hbc hpU56 hab h) (.cons (.var (by simp)) .nil)) ?_
  exact .var (by simp)

/-- Constructive forward builder for `Prog::divmod_56` (`a, b < 2^56`, `0 < b`). -/
theorem evalFnN_divmod_56_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpSub : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body))
    {a b : Nat} (ha : a < natLimit) (hbPos : 0 < b) (hb : b < natLimit) (h : Heap F) :
    EvalFnN world 4 (qualified "divmod_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h := by
  refine .intro (hpDiv _ (by simp [Value.type])) ?_
  rw [show divmod56Fn.body =
    .letValue (.tuple [.bind "q", .bind "r"])
      (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
      (.letValue (.bind "p") (.call "mul_56" (some []) [.var "q", .var "y"])
        (.letValue .wildcard (.call "check_u56" (some []) [.var "r"])
          (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_56: q*y + r = x"))
            [.binary .add (.var "p") (.var "r"), .var "x"])
            (.letValue (.tuple [.wildcard, .bind "ge"]) (.call "sub_borrow_56" (some []) [.var "r", .var "y"])
              (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_56: r < y")) [.var "ge", .literal 0])
                (.tuple [.var "q", .var "r"])))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    qualifyName_mul_56, qualifyName_check_u56, qualifyName_sub_borrow_56, List.zip, List.zipWith]
  let q : Nat := a / b
  let r : Nat := a % b
  have hqLt : q < natLimit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < natLimit := Nat.lt_trans hrLtB hb
  have hdiv : q * b + r = a := by dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hqbLt : q * b < natLimit := by omega
  have hdivF : ((q * b : Nat) : F) + (r : F) = (a : F) := by
    have := congrArg (Nat.cast : Nat → F) hdiv; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hsubR : EvalFnN world 2 (qualified "sub_borrow_56") [.field (r : F), .field (b : F)] h
      (.tuple [.field ((r - b : Nat) : F), .field (0 : F)]) h := by
    have hnot : ¬ (b ≤ r) := by omega
    simpa [hnot] using evalFnN_sub_borrow_56_mk hh hbc hpSub hrLt hb h
  let wit : Constant F := .tuple [.field (q : F), .field (r : F)]
  have hvalEq : (wit.toValue : SourceValue F) = .tuple [.field (q : F), .field (r : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkF_let_tuple2
    (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
      (hh.typed_tup2 _ _)) ?_
  refine mkF_let_bind
    (mkF_call (evalFnN_mul_56_mk hh hbc hpSplit hpU24 hpU56 hpMul hqLt hb hqbLt h)
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  refine mkF_let_wild
    (mkF_call (evalFnN_check_u56_mk hh hbc hpU56 hrLt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkF_let_wild (mkF_assertEq_field (mkF_add (.var (by simp)) (.var (by simp))) (.var (by simp)) hdivF) ?_
  refine mkF_let_tuple2_wild1
    (mkF_call hsubR (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  refine mkF_let_wild (mkF_assertEq_field (.var (by simp)) .literal rfl) ?_
  exact .tuple (.cons (.var (by simp [q])) (.cons (.var (by simp [r])) .nil))

/-- Constructive forward builder for `Prog::divmod_u8` (`a < 256 * b`, `1 ≤ b ≤ 256`). -/
theorem evalFnN_divmod_u8_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_u8") [("x", .field), ("y", .field)]
      (qualifyExprF F (divmodU8Fn usePair).body))
    {a b : Nat} (ha : a < 256 * b) (hbPos : 0 < b) (hbLe : b ≤ 256) (h : Heap F) :
    EvalFnN world 2 (qualified "divmod_u8") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h := by
  refine .intro (hpDiv _ (by simp [Value.type])) ?_
  let q : Nat := a / b
  let r : Nat := a % b
  have hqLt : q < 256 := Nat.div_lt_of_lt_mul (by omega)
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < 256 := by omega
  let dNat : Nat := r + 256 - b
  have hdLt : dNat < 256 := by dsimp only [dNat]; omega
  have hdF : (r : F) + ((256 : Nat) : F) - (b : F) = (dNat : F) := by
    have hadd : dNat + b = r + 256 := Nat.sub_add_cancel (by omega)
    have hcast : (dNat : F) + (b : F) = (r : F) + ((256 : Nat) : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hdiv : q * b + r = a := by dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hdivF : (q : F) * (b : F) + (r : F) = (a : F) := by
    have := congrArg (Nat.cast : Nat → F) hdiv; simpa [Nat.cast_add, Nat.cast_mul] using this
  let wit : Constant F := .tuple [.field (q : F), .field (r : F)]
  have hvalEq : (wit.toValue : SourceValue F) = .tuple [.field (q : F), .field (r : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  have hTail : EvalExprN world 2 []
      ([("d", .field (dNat : F))] ++ [("q", .field (q : F)), ("r", .field (r : F))] ++
        [("x", .field (a : F)), ("y", .field (b : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_u8: q*y + r = x"))
        [.binary .add (.binary .mul (.var "q") (.var "y")) (.var "r"), .var "x"])
        (.tuple [.var "q", .var "r"])) h
      (.tuple [.field (q : F), .field (r : F)]) h := by
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_add (mkF_mul (.var (by simp)) (.var (by simp))) (.var (by simp)))
        (.var (by simp)) hdivF) ?_
    exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
  cases usePair
  · rw [show (divmodU8Fn false).body =
      .letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
        (.letValue (.bind "d") (.binary .sub (.binary .add (.var "r") (.literal 256)) (.var "y"))
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "q"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "r"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "d"])
                (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_u8: q*y + r = x"))
                  [.binary .add (.binary .mul (.var "q") (.var "y")) (.var "r"), .var "x"])
                  (.tuple [.var "q", .var "r"])))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, qualifyName_u8Byte_check,
      List.zip, List.zipWith]
    refine mkF_let_tuple2
      (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
        (hh.typed_tup2 _ _)) ?_
    refine mkF_let_bind (v := .field (dNat : F))
      (by rw [← hdF]; exact mkF_sub (mkF_add (.var (by simp)) .literal) (.var (by simp))) ?_
    refine mkF_let_wild (mkF_call (hbc q hqLt h) (.cons (.var (by simp)) .nil)) ?_
    refine mkF_let_wild (mkF_call (hbc r hrLt h) (.cons (.var (by simp)) .nil)) ?_
    refine mkF_let_wild (mkF_call (hbc dNat hdLt h) (.cons (.var (by simp)) .nil)) ?_
    simpa using hTail
  · rw [show (divmodU8Fn true).body =
      .letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
        (.letValue (.bind "d") (.binary .sub (.binary .add (.var "r") (.literal 256)) (.var "y"))
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "q", .var "r"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "d", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_u8: q*y + r = x"))
                [.binary .add (.binary .mul (.var "q") (.var "y")) (.var "r"), .var "x"])
                (.tuple [.var "q", .var "r"]))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, qualifyName_u8_from_fields,
      List.zip, List.zipWith]
    refine mkF_let_tuple2
      (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
        (hh.typed_tup2 _ _)) ?_
    refine mkF_let_bind (v := .field (dNat : F))
      (by rw [← hdF]; exact mkF_sub (mkF_add (.var (by simp)) .literal) (.var (by simp))) ?_
    refine mkF_let_wild (mkF_call (hbc q r hqLt hrLt h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    refine mkF_let_wild (mkF_call (by simpa using hbc dNat 0 hdLt (by omega) h)
      (.cons (.var (by simp)) (.cons .literal .nil))) ?_
    simpa using hTail

/-- Constructive forward builder for `Prog::divmod_256_56` (`a < 2^56`, both `usePair` tiers). -/
theorem evalFnN_divmod_256_56_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_256_56") [("x", .field)]
      (qualifyExprF F (divmod256_56Fn usePair).body))
    {k : Nat} (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "divmod_256_56") [.field (k : F)] h
      (.tuple [.field ((k / 256 : Nat) : F), .field ((k % 256 : Nat) : F)]) h := by
  refine .intro (hpDiv _ (by simp [Value.type])) ?_
  have hb7 : byteAt k 7 = 0 := byteAt_eq_zero (by unfold natLimit at hk; omega)
  have hqF :
      (byteAt k 1 : F) + (((256 : Nat) : F) * (byteAt k 2 : F) +
        (((65536 : Nat) : F) * (byteAt k 3 : F) +
          (((16777216 : Nat) : F) * (byteAt k 4 : F) +
            (((4294967296 : Nat) : F) * (byteAt k 5 : F) +
              ((1099511627776 : Nat) : F) * (byteAt k 6 : F))))) =
      ((k / 256 : Nat) : F) := by
    have hnat : byteAt k 1 + (256 * byteAt k 2 + (65536 * byteAt k 3 +
        (16777216 * byteAt k 4 + (4294967296 * byteAt k 5 + 1099511627776 * byteAt k 6)))) =
        k / 256 := by unfold byteAt natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp : (byteAt k 0 : F) + ((256 : Nat) : F) * ((k / 256 : Nat) : F) = (k : F) := by
    have hnat : byteAt k 0 + 256 * (k / 256) = k := by unfold byteAt; omega
    have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hb0_eq : byteAt k 0 = k % 256 := by unfold byteAt; simp
  have hTail : EvalExprN world 2 [] (bytes8Env F k ++ [("x", .field (k : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_256_56: top byte must be zero")) [.var "b7", .literal (0 : F)])
        (.letValue (.bind "q")
          (.binary .add (.var "b1")
            (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b2"))
              (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b3"))
                (.binary .add (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b4"))
                  (.binary .add (.binary .mul (.literal ((4294967296 : Nat) : F)) (.var "b5"))
                    (.binary .mul (.literal ((1099511627776 : Nat) : F)) (.var "b6")))))))
          (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_256_56: recomposition failed"))
            [.binary .add (.var "b0") (.binary .mul (.literal ((256 : Nat) : F)) (.var "q")), .var "x"])
            (.tuple [.var "q", .var "b0"]))))
      h (.tuple [.field ((k / 256 : Nat) : F), .field ((k % 256 : Nat) : F)]) h := by
    refine mkF_let_wild (mkF_assertEq_field (.var (by simp [bytes8Env]; rfl)) .literal (by simp [hb7])) ?_
    refine mkF_let_bind (hm := h) (v := .field ((k / 256 : Nat) : F)) ?_ ?_
    · rw [← hqF]
      exact mkF_add (.var (by simp [bytes8Env]))
        (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
          (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
            (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
              (mkF_add (mkF_mul .literal (.var (by simp [bytes8Env])))
                (mkF_mul .literal (.var (by simp [bytes8Env])))))))
    · refine mkF_let_wild (mkF_assertEq_field
        (mkF_add (.var (by simp [bytes8Env])) (mkF_mul .literal (.var (by simp))))
        (.var (by simp [bytes8Env])) hrecomp) ?_
      refine .tuple (.cons (.var (by simp)) (.cons ?_ .nil))
      rw [← hb0_eq]; exact .var (by simp [bytes8Env])
  cases usePair
  · rw [show (divmod256_56Fn false).body =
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
                      (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_256_56: top byte must be zero")) [.var "b7", .literal 0])
                        (.letValue (.bind "q")
                          (.binary .add (.var "b1")
                            (.binary .add (.binary .mul (.literal 256) (.var "b2"))
                              (.binary .add (.binary .mul (.literal 65536) (.var "b3"))
                                (.binary .add (.binary .mul (.literal 16777216) (.var "b4"))
                                  (.binary .add (.binary .mul (.literal 4294967296) (.var "b5"))
                                    (.binary .mul (.literal 1099511627776) (.var "b6")))))))
                          (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_256_56: recomposition failed"))
                            [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "q")), .var "x"])
                            (.tuple [.var "q", .var "b0"]))))))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_false hbc hTail
  · rw [show (divmod256_56Fn true).body =
      .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                         .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_256_56: top byte must be zero")) [.var "b7", .literal 0])
                  (.letValue (.bind "q")
                    (.binary .add (.var "b1")
                      (.binary .add (.binary .mul (.literal 256) (.var "b2"))
                        (.binary .add (.binary .mul (.literal 65536) (.var "b3"))
                          (.binary .add (.binary .mul (.literal 16777216) (.var "b4"))
                            (.binary .add (.binary .mul (.literal 4294967296) (.var "b5"))
                              (.binary .mul (.literal 1099511627776) (.var "b6")))))))
                    (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_256_56: recomposition failed"))
                      [.binary .add (.var "b0") (.binary .mul (.literal 256) (.var "q")), .var "x"])
                      (.tuple [.var "q", .var "b0"])))))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_bytes8 (n := k) (hh.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
    exact mkF_check7_true hbc hTail

/-- Constructive forward builder for `Prog::divmod_small_56` (`a < 2^56`, `1 ≤ b ≤ 255`). -/
theorem evalFnN_divmod_small_56_mk {world : World F} {usePair : Bool}
    (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_small_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (divmodSmall56Fn usePair).body))
    {a b : Nat} (ha : a < natLimit) (hbPos : 0 < b) (hbLe : b ≤ 255) (h : Heap F) :
    EvalFnN world 3 (qualified "divmod_small_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h := by
  refine .intro (hpDiv _ (by simp [Value.type])) ?_
  let q : Nat := a / b
  let r : Nat := a % b
  have hqLt : q < natLimit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < 256 := by omega
  let dNat : Nat := r + 256 - b
  have hdLt : dNat < 256 := by dsimp only [dNat]; omega
  have hdF : (r : F) + ((256 : Nat) : F) - (b : F) = (dNat : F) := by
    have hadd : dNat + b = r + 256 := Nat.sub_add_cancel (by omega)
    have hcast : (dNat : F) + (b : F) = (r : F) + ((256 : Nat) : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hdiv : q * b + r = a := by dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hdivF : (q : F) * (b : F) + (r : F) = (a : F) := by
    have := congrArg (Nat.cast : Nat → F) hdiv; simpa [Nat.cast_add, Nat.cast_mul] using this
  let wit : Constant F := .tuple [.field (q : F), .field (r : F)]
  have hvalEq : (wit.toValue : SourceValue F) = .tuple [.field (q : F), .field (r : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  have hTail : EvalExprN world 3 []
      ([("d", .field (dNat : F))] ++ [("q", .field (q : F)), ("r", .field (r : F))] ++
        [("x", .field (a : F)), ("y", .field (b : F))])
      (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_small_56: q*y + r = x"))
        [.binary .add (.binary .mul (.var "q") (.var "y")) (.var "r"), .var "x"])
        (.tuple [.var "q", .var "r"])) h
      (.tuple [.field (q : F), .field (r : F)]) h := by
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_add (mkF_mul (.var (by simp)) (.var (by simp))) (.var (by simp)))
        (.var (by simp)) hdivF) ?_
    exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
  cases usePair
  · rw [show (divmodSmall56Fn false).body =
      .letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
        (.letValue .wildcard (.call "check_u56" (some []) [.var "q"])
          (.letValue (.bind "d") (.binary .sub (.binary .add (.var "r") (.literal 256)) (.var "y"))
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "r"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "d"])
                (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_small_56: q*y + r = x"))
                  [.binary .add (.binary .mul (.var "q") (.var "y")) (.var "r"), .var "x"])
                  (.tuple [.var "q", .var "r"])))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, qualifyName_check_u56,
      qualifyName_u8Byte_check, List.zip, List.zipWith]
    refine mkF_let_tuple2
      (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
        (hh.typed_tup2 _ _)) ?_
    refine mkF_let_wild
      (mkF_call (evalFnN_check_u56_mk hh hbc hpU56 hqLt h) (.cons (.var (by simp)) .nil)) ?_
    refine mkF_let_bind (v := .field (dNat : F))
      (by rw [← hdF]; exact mkF_sub (mkF_add (.var (by simp)) .literal) (.var (by simp))) ?_
    refine mkF_let_wild (mkF_call (hbc r hrLt h) (.cons (.var (by simp)) .nil)) ?_
    refine mkF_let_wild (mkF_call (hbc dNat hdLt h) (.cons (.var (by simp)) .nil)) ?_
    simpa using hTail
  · rw [show (divmodSmall56Fn true).body =
      .letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
        (.letValue .wildcard (.call "check_u56" (some []) [.var "q"])
          (.letValue (.bind "d") (.binary .sub (.binary .add (.var "r") (.literal 256)) (.var "y"))
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "r", .var "d"])
              (.letValue .wildcard (.builtin (.assertEq (assertion "divmod_small_56: q*y + r = x"))
                [.binary .add (.binary .mul (.var "q") (.var "y")) (.var "r"), .var "x"])
                (.tuple [.var "q", .var "r"]))))) from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, qualifyName_check_u56,
      qualifyName_u8_from_fields, List.zip, List.zipWith]
    refine mkF_let_tuple2
      (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
        (hh.typed_tup2 _ _)) ?_
    refine mkF_let_wild
      (mkF_call (evalFnN_check_u56_mk hh hbc hpU56 hqLt h) (.cons (.var (by simp)) .nil)) ?_
    refine mkF_let_bind (v := .field (dNat : F))
      (by rw [← hdF]; exact mkF_sub (mkF_add (.var (by simp)) .literal) (.var (by simp))) ?_
    refine mkF_let_wild
      (mkF_call (hbc r dNat hrLt hdLt h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    simpa using hTail

private theorem body_pow56LoopFn :
    pow56LoopFn.body =
      .matchValue (.var "exp")
        [(.literal 0, .var "acc"),
         (.wildcard,
          .letValue (.tuple [.bind "half", .bind "bit"])
            (.call "divmod_56" (some []) [.var "exp", .literal 2])
            (.letValue (.bind "acc2")
              (.matchValue (.var "bit")
                [(.literal 0, .var "acc"),
                 (.wildcard, .call "mul_56" (some []) [.var "acc", .var "base"])])
              (.matchValue (.var "half")
                [(.literal 0, .var "acc2"),
                 (.wildcard,
                  .letValue (.bind "b2") (.call "mul_56" (some []) [.var "base", .var "base"])
                    (.call "pow_56_loop" (some []) [.var "b2", .var "half", .var "acc2"]))])))] := rfl

/-- Constructive forward builder for `Prog::pow_56_loop`, handling ALL bases including
`base = 0` and `base = 1`, for any `exp < 2^m` with `acc * base ^ exp < natLimit`. -/
theorem evalFnN_pow_56_loop_mk {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpSub : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body))
    (hpLoop : WorldProvidesFnTyped world (qualified "pow_56_loop")
      [("base", .field), ("exp", .field), ("acc", .field)] (qualifyExprF F pow56LoopFn.body)) :
    ∀ (m : Nat) (base exp acc : Nat) (h : Heap F),
      exp < 2 ^ m → base < natLimit → exp < natLimit → acc < natLimit →
      (base = 0 ∨ 0 < acc) → acc * base ^ exp < natLimit →
      EvalFnN world (5 + m) (qualified "pow_56_loop")
        [.field (base : F), .field (exp : F), .field (acc : F)] h
        (.field ((acc * base ^ exp : Nat) : F)) h := by
  intro m
  induction m with
  | zero =>
    intro base exp acc h hexp _ _ _ _ _
    have he0 : exp = 0 := by omega
    subst he0
    refine .intro (hpLoop _ (by simp [Value.type])) ?_
    rw [body_pow56LoopFn]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_divmod_56, qualifyName_mul_56, qualifyName_pow_56_loop,
      List.zip, List.zipWith, Nat.pow_zero, Nat.mul_one]
    exact mkF_match_lit_hit (.var (by simp)) (.var (by simp))
  | succ m ih =>
    intro base exp acc h hexp hbaseLt hexpLt haccLt hinv0 hbound
    refine .intro (hpLoop _ (by simp [Value.type])) ?_
    rw [body_pow56LoopFn]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_divmod_56, qualifyName_mul_56, qualifyName_pow_56_loop,
      List.zip, List.zipWith]
    by_cases he0 : exp = 0
    · subst he0
      simp only [Nat.pow_zero, Nat.mul_one]
      exact mkF_match_lit_hit (.var (by simp)) (.var (by simp))
    · have hexpPos : 0 < exp := Nat.pos_of_ne_zero he0
      have hexpNeF : (exp : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hexpPos hexpLt
      refine mkF_match_lit_miss hexpNeF (.var (by simp)) ?_
      refine mkF_let_tuple2
        (mkF_call (evalFnN_divmod_56_mk hh hbc hpSplit hpU24 hpU56 hpSub hpMul hpDiv
          hexpLt (by omega) (by unfold natLimit; omega) h)
          (.cons (.var (by simp)) (.cons .literal .nil))) ?_
      let half : Nat := exp / 2
      let bit : Nat := exp % 2
      let acc2 : Nat := if bit = 0 then acc else acc * base
      have haccBaseLt : acc * base < natLimit := by
        rcases eq_or_ne base 0 with rfl | hbne
        · unfold natLimit; omega
        · have h1 : base ≤ base ^ exp := Nat.le_self_pow he0 base
          have h2 : acc * base ≤ acc * base ^ exp := Nat.mul_le_mul_left acc h1
          omega
      have hacc2Lt : acc2 < natLimit := by
        dsimp only [acc2]; split <;> assumption
      have evAcc2 : EvalExprN world (5 + (m + 1)) []
          ([("half", .field (half : F)), ("bit", .field (bit : F))] ++
            [("base", .field (base : F)), ("exp", .field (exp : F)), ("acc", .field (acc : F))])
          (.matchValue (.var "bit")
            [(.literal (0 : F), .var "acc"),
             (.wildcard, .call (qualified "mul_56") (some []) [.var "acc", .var "base"])])
          h (.field (acc2 : F)) h := by
        by_cases hbit : bit = 0
        · have hacc2Eq : acc2 = acc := by simp [acc2, hbit]
          rw [hacc2Eq]
          exact mkF_match_lit_hit (by rw [show (0 : F) = (bit : F) by simp [hbit]]; exact .var (by simp))
            (.var (by simp))
        · have hbit1 : bit = 1 := by dsimp only [bit] at *; omega
          have hacc2Eq : acc2 = acc * base := by simp [acc2, hbit]
          rw [hacc2Eq]
          refine mkF_match_lit_miss (x := (bit : F)) (by rw [hbit1]; simp) (.var (by simp)) ?_
          exact mkF_call (evalFnN_mul_56_mk hh hbc hpSplit hpU24 hpU56 hpMul haccLt hbaseLt haccBaseLt h)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
      refine mkF_let_bind evAcc2 ?_
      by_cases hhalf0 : half = 0
      · have hexp1 : exp = 1 := by dsimp only [half] at hhalf0; omega
        have hbit1 : bit = 1 := by dsimp only [bit]; omega
        have hresEq : acc2 = acc * base ^ exp := by simp [acc2, hbit1, hexp1]
        rw [← hresEq]
        exact mkF_match_lit_hit (by rw [show (0 : F) = (half : F) by simp [hhalf0]]; exact .var (by simp [half]))
          (.var (by simp))
      · have hhalfPos : 0 < half := Nat.pos_of_ne_zero hhalf0
        have hhalfLtM : half < 2 ^ m := by dsimp only [half]; rw [Nat.pow_succ] at hexp; omega
        have hhalfLt : half < natLimit := lt_of_le_of_lt (Nat.div_le_self exp 2) hexpLt
        have hhalfNeF : (half : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hhalfPos hhalfLt
        have hexpGe2 : 2 ≤ exp := by dsimp only [half] at hhalfPos; omega
        have hbbLt : base * base < natLimit := by
          rcases hinv0 with rfl | haccPos
          · unfold natLimit; omega
          · rcases eq_or_ne base 0 with rfl | hbne
            · unfold natLimit; omega
            · have hbPos : 0 < base := Nat.pos_of_ne_zero hbne
              have h1 : base * base = base ^ 2 := by ring
              have h2 : base ^ 2 ≤ base ^ exp := Nat.pow_le_pow_right hbPos hexpGe2
              have h3 : base ^ exp ≤ acc * base ^ exp := Nat.le_mul_of_pos_left _ haccPos
              omega
        have hinvNext : base * base = 0 ∨ 0 < acc2 := by
          rcases eq_or_ne base 0 with rfl | hbne
          · left; simp
          · right
            rcases hinv0 with rfl | haccPos
            · exact absurd rfl hbne
            · dsimp only [acc2]; split
              · exact haccPos
              · exact Nat.mul_pos haccPos (Nat.pos_of_ne_zero hbne)
        have hinv : acc2 * (base * base) ^ half = acc * base ^ exp := by
          have hpow2 : (base * base) ^ half = base ^ (2 * half) := by rw [Nat.pow_mul, Nat.pow_two]
          rw [hpow2]
          by_cases hbit : bit = 0
          · have h2h : 2 * half = exp := by dsimp only [half, bit] at *; omega
            simp [acc2, hbit, h2h]
          · have hbit1 : bit = 1 := by dsimp only [bit] at *; omega
            have h2h : 2 * half + 1 = exp := by dsimp only [half, bit] at *; omega
            simp only [acc2, hbit, ↓reduceIte]
            calc acc * base * base ^ (2 * half)
                = acc * (base ^ (2 * half) * base) := by ring
              _ = acc * base ^ (2 * half + 1) := by rw [← Nat.pow_succ]
              _ = acc * base ^ exp := by rw [h2h]
        refine mkF_match_lit_miss hhalfNeF (.var (by simp [half])) ?_
        refine mkF_let_bind
          (mkF_call (evalFnN_mul_56_mk hh hbc hpSplit hpU24 hpU56 hpMul hbaseLt hbaseLt hbbLt h)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
        rw [← hinv]
        have hrecCall := ih (base * base) half acc2 h hhalfLtM hbbLt hhalfLt hacc2Lt
          hinvNext (by rw [hinv]; exact hbound)
        exact mkF_call hrecCall
          (.cons (.var (by simp)) (.cons (.var (by simp [half])) (.cons (.var (by simp)) .nil)))

/-- Constructive forward builder for `Prog::pow_56` (`base, exp < 2^56`, `base ^ exp < 2^56`). -/
theorem evalFnN_pow_56_mk {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpSub : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body))
    (hpLoop : WorldProvidesFnTyped world (qualified "pow_56_loop")
      [("base", .field), ("exp", .field), ("acc", .field)] (qualifyExprF F pow56LoopFn.body))
    (hpPow : WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
      (qualifyExprF F pow56Fn.body))
    {base exp : Nat} (hbase : base < natLimit) (hexp : exp < natLimit)
    (hpow : base ^ exp < natLimit) (h : Heap F) :
    EvalFnN world 62 (qualified "pow_56") [.field (base : F), .field (exp : F)] h
      (.field ((base ^ exp : Nat) : F)) h := by
  refine .intro (hpPow _ (by simp [Value.type])) ?_
  rw [show pow56Fn.body = .call "pow_56_loop" (some []) [.var "base", .var "exp", .literal 1] from rfl]
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
    Nat.cast_one, qualifyName_pow_56_loop, List.zip, List.zipWith]
  have hloop := evalFnN_pow_56_loop_mk fc hh hbc hpSplit hpU24 hpU56 hpSub hpMul hpDiv hpLoop
    56 base exp 1 h (by unfold natLimit at hexp; omega) hbase hexp (by unfold natLimit; omega)
    (Or.inr (by omega)) (by simpa [Nat.one_mul] using hpow)
  exact mkF_call (by simpa [Nat.one_mul] using hloop)
    (.cons (.var (by simp)) (.cons (.var (by simp)) (.cons .literal .nil)))

/-- Constructive forward builder for `Prog::gcd_56` (`a, b < 2^56`), terminating in
explicit call depth `5 + b`. -/
theorem evalFnN_gcd_56_mk {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpSub : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body))
    (hpGcd : WorldProvidesFnTyped world (qualified "gcd_56") [("a", .field), ("b", .field)]
      (qualifyExprF F gcd56Fn.body)) :
    ∀ (b a : Nat) (h : Heap F), a < natLimit → b < natLimit →
      EvalFnN world (5 + b) (qualified "gcd_56") [.field (a : F), .field (b : F)] h
        (.field ((Nat.gcd a b : Nat) : F)) h := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro a h ha hb
    refine .intro (hpGcd _ (by simp [Value.type])) ?_
    rw [show gcd56Fn.body =
      .matchValue (.var "b")
        [(.literal 0, .var "a"),
         (.wildcard,
          .letValue (.tuple [.wildcard, .bind "r"]) (.call "divmod_56" (some []) [.var "a", .var "b"])
            (.call "gcd_56" (some []) [.var "b", .var "r"]))] from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      qualifyName_divmod_56, qualifyName_gcd_56, List.zip, List.zipWith]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.gcd_zero_right]
      exact mkF_match_lit_hit (.var (by simp)) (.var (by simp))
    · have hbPos : 0 < b := Nat.pos_of_ne_zero hb0
      have hbNeF : (b : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hbPos hb
      refine mkF_match_lit_miss hbNeF (.var (by simp)) ?_
      refine mkF_let_tuple2_wild1
        (mkF_call (evalFnN_divmod_56_mk hh hbc hpSplit hpU24 hpU56 hpSub hpMul hpDiv ha hbPos hb h)
          (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
      have hrLtB : a % b < b := Nat.mod_lt a hbPos
      have hrLt : a % b < natLimit := lt_trans hrLtB hb
      have hgcdEq : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]
      rw [← hgcdEq]
      exact mkF_call (ih (a % b) hrLtB b h hb hrLt)
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

/-- Constructive forward builder for `Prog::shl_56` (`x, k < 2^56`, `x <<< k < 2^56`). -/
theorem evalFnN_shl_56_mk {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpSub : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body))
    (hpLoop : WorldProvidesFnTyped world (qualified "pow_56_loop")
      [("base", .field), ("exp", .field), ("acc", .field)] (qualifyExprF F pow56LoopFn.body))
    (hpPow : WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
      (qualifyExprF F pow56Fn.body))
    (hpShl : WorldProvidesFnTyped world (qualified "shl_56") [("x", .field), ("k", .field)]
      (qualifyExprF F shl56Fn.body))
    {x k : Nat} (hx : x < natLimit) (hk : k < natLimit) (hshl : Nat.shiftLeft x k < natLimit)
    (h : Heap F) :
    EvalFnN world 63 (qualified "shl_56") [.field (x : F), .field (k : F)] h
      (.field ((Nat.shiftLeft x k : Nat) : F)) h := by
  refine .intro (hpShl _ (by simp [Value.type])) ?_
  rw [show shl56Fn.body =
    .matchValue (.var "x")
      [(.literal 0, .literal 0),
       (.wildcard, .call "mul_56" (some []) [.var "x", .call "pow_56" (some []) [.literal 2, .var "k"]])] from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    qualifyName_mul_56, qualifyName_pow_56, List.zip, List.zipWith]
  have hshlEq : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
  rw [hshlEq] at hshl ⊢
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Nat.zero_mul, Nat.cast_zero]
    exact mkF_match_lit_hit (.var (by simp)) .literal
  · have hxPos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxNeF : (x : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hxPos hx
    have hpowLt : 2 ^ k < natLimit := by
      have h1 : 2 ^ k ≤ x * 2 ^ k := Nat.le_mul_of_pos_left _ hxPos
      omega
    refine mkF_match_lit_miss hxNeF (.var (by simp)) ?_
    exact mkF_call
      (evalFnN_mul_56_mk hh hbc hpSplit hpU24 hpU56 hpMul hx hpowLt hshl h)
      (.cons (.var (by simp))
        (.cons (mkF_call
          (evalFnN_pow_56_mk fc hh hbc hpSplit hpU24 hpU56 hpSub hpMul hpDiv hpLoop hpPow
            (by unfold natLimit; omega) hk hpowLt h)
          (.cons .literal (.cons (.var (by simp)) .nil))) .nil))

/-- Constructive forward builder for `Prog::shr_56` (`x, k < 2^56`). -/
theorem evalFnN_shr_56_mk {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hh : HintTypesOk world) (hbc : ByteCheckFwd world usePair)
    (hpSplit : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hpU24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hpU56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hpSub : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hpMul : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body))
    (hpDiv : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body))
    (hpLoop : WorldProvidesFnTyped world (qualified "pow_56_loop")
      [("base", .field), ("exp", .field), ("acc", .field)] (qualifyExprF F pow56LoopFn.body))
    (hpPow : WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
      (qualifyExprF F pow56Fn.body))
    (hpShr : WorldProvidesFnTyped world (qualified "shr_56") [("x", .field), ("k", .field)]
      (qualifyExprF F shr56Fn.body))
    {x k : Nat} (hx : x < natLimit) (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 64 (qualified "shr_56") [.field (x : F), .field (k : F)] h
      (.field ((Nat.shiftRight x k : Nat) : F)) h := by
  refine .intro (hpShr _ (by simp [Value.type])) ?_
  rw [show shr56Fn.body =
    .letValue (.tuple [.wildcard, .bind "ge"]) (.call "sub_borrow_56" (some []) [.var "k", .literal 56])
      (.matchValue (.var "ge")
        [(.literal 1, .literal 0),
         (.wildcard,
          .letValue (.tuple [.bind "q", .wildcard])
            (.call "divmod_56" (some []) [.var "x", .call "pow_56" (some []) [.literal 2, .var "k"]])
            (.var "q"))]) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero, Nat.cast_one,
    qualifyName_sub_borrow_56, qualifyName_divmod_56, qualifyName_pow_56, List.zip, List.zipWith]
  have hshrEq : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
  rw [hshrEq]
  refine mkF_let_tuple2_wild1
    (mkF_call (evalFnN_sub_borrow_56_mk hh hbc hpSub hk (by unfold natLimit; omega) h)
      (.cons (.var (by simp)) (.cons .literal .nil))) ?_
  by_cases h56 : 56 ≤ k
  · have hdiv0 : x / 2 ^ k = 0 := by
      apply Nat.div_eq_of_lt
      have h1 : natLimit ≤ 2 ^ k := by unfold natLimit; exact Nat.pow_le_pow_right (by omega) h56
      omega
    rw [hdiv0, Nat.cast_zero]
    exact mkF_match_lit_hit (by simp only [h56, ↓reduceIte, Nat.cast_one]; exact .var (by simp)) .literal
  · have hk56 : k < 56 := by omega
    have hpowLt : 2 ^ k < natLimit := by
      unfold natLimit
      exact Nat.pow_lt_pow_right (by omega) hk56
    have hpowPos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    refine mkF_match_lit_miss (x := ((if 56 ≤ k then 1 else 0 : Nat) : F))
      (by simp [h56]) (.var (by simp)) ?_
    have hmatchPat : world.matchPattern [] h (.tuple [.bind "q", .wildcard])
        (.tuple [.field ((x / 2 ^ k : Nat) : F), .field ((x % 2 ^ k : Nat) : F)]) =
        .ok (some [("q", .field ((x / 2 ^ k : Nat) : F))]) := by
      simp only [World.matchPattern]; rw [matchPatternWith]
      simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
        pure, Except.pure]
      rw [matchPatternWith]; simp only [pure, Except.pure]
      rw [matchPatternWith]; simp only [pure, Except.pure, List.append_nil]
    refine .letValue
      (mkF_call
        (evalFnN_divmod_56_mk hh hbc hpSplit hpU24 hpU56 hpSub hpMul hpDiv hx hpowPos hpowLt h)
        (.cons (.var (by simp))
          (.cons (mkF_call
            (evalFnN_pow_56_mk fc hh hbc hpSplit hpU24 hpU56 hpSub hpMul hpDiv hpLoop hpPow
              (by unfold natLimit; omega) hk hpowLt h)
            (.cons .literal (.cons (.var (by simp)) .nil))) .nil)))
      hmatchPat (.var (by simp))

/-! #### Constructive Forward Builders for `UInt8` / `UInt64` Library Operations -/

/-- Pure `Nat` identity: `(a + b) = (a ^^^ b) + 2 * (a &&& b)`. -/
private theorem add_eq_xor_add_two_mul_and (a b : Nat) :
    a + b = Nat.xor a b + 2 * Nat.land a b := by
  induction a using Nat.strongRecOn generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha
      have hx0 : Nat.xor 0 b = b := Nat.zero_xor b
      have ha0 : Nat.land 0 b = 0 := Nat.zero_and b
      omega
    · have hdiv : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hrec := ih (a / 2) hdiv (b / 2)
      have hxor_div : Nat.xor a b / 2 = Nat.xor (a / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro j
        change ((a ^^^ b) / 2 ^ 1).testBit j = ((a / 2 ^ 1) ^^^ (b / 2 ^ 1)).testBit j
        rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have hxor_mod : Nat.xor a b % 2 = Nat.xor (a % 2) (b % 2) := by
        have htb : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor a b 0
        have hmod2 : ∀ n : Nat, n.testBit 0 = decide (n % 2 = 1) := fun n => Nat.testBit_zero n
        change (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2)
        rw [hmod2, hmod2, hmod2] at htb
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;>
        rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hx0 | hx0 <;>
        simp [ha0, hb0, hx0] at htb ⊢
      have hand_div : Nat.land a b / 2 = Nat.land (a / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro j
        change ((a &&& b) / 2 ^ 1).testBit j = ((a / 2 ^ 1) &&& (b / 2 ^ 1)).testBit j
        rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have hand_mod : Nat.land a b % 2 = Nat.land (a % 2) (b % 2) := by
        have htb : (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) := Nat.testBit_and a b 0
        have hmod2 : ∀ n : Nat, n.testBit 0 = decide (n % 2 = 1) := fun n => Nat.testBit_zero n
        change (a &&& b) % 2 = (a % 2) &&& (b % 2)
        rw [hmod2, hmod2, hmod2] at htb
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;>
        rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hx0 | hx0 <;>
        simp [ha0, hb0, hx0] at htb ⊢
      have hmod : a % 2 + b % 2 = Nat.xor (a % 2) (b % 2) + 2 * Nat.land (a % 2) (b % 2) := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;>
        simp [h, h']
      omega

/-- Pure `Nat` identity: `a + b + (a ^^^ b) = 2 * (a ||| b)`. -/
private theorem add_add_xor_eq_two_mul_or (a b : Nat) :
    a + b + Nat.xor a b = 2 * Nat.lor a b := by
  have h1 := add_eq_xor_add_two_mul_and a b
  have hdisj : Nat.land (Nat.xor a b) (Nat.land a b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    change ((a ^^^ b) &&& (a &&& b)).testBit j = (0 : Nat).testBit j
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases a.testBit j <;> cases b.testBit j <;> rfl
  have hxor' : Nat.xor (Nat.xor a b) (Nat.land a b) = Nat.lor a b := by
    apply Nat.eq_of_testBit_eq; intro j
    change ((a ^^^ b) ^^^ (a &&& b)).testBit j = (a ||| b).testBit j
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
    cases a.testBit j <;> cases b.testBit j <;> rfl
  have hsum := add_eq_xor_add_two_mul_and (Nat.xor a b) (Nat.land a b)
  rw [hxor', hdisj] at hsum
  omega

/-- Constructive forward contracts for the `UInt8`/`UInt64` library functions invoked
by `TypedLower` at tier `.u64` (bitwise `Nat` primitives + `UInt64` conversion/bitwise). -/
structure U8U64FwdContracts (world : World F) : Prop where
  u8_to_field_mk : ∀ (b : Nat) (h : Heap F),
    EvalFnN world 0 "UInt8::to_field" [.field (b : F)] h (.field (b : F)) h
  u8_raw_xor_mk : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFnN world 0 "UInt8::raw_xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h
  u8_raw_and_mk : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFnN world 1 "UInt8::raw_and" [.field (a : F), .field (b : F)] h
      (.field ((Nat.land a b : Nat) : F)) h
  u8_raw_or_mk : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFnN world 1 "UInt8::raw_or" [.field (a : F), .field (b : F)] h
      (.field ((Nat.lor a b : Nat) : F)) h
  u8_and_mk : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFnN world 2 "UInt8::and" [.field (a : F), .field (b : F)] h
      (.field ((Nat.land a b : Nat) : F)) h
  u8_or_mk : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFnN world 2 "UInt8::or" [.field (a : F), .field (b : F)] h
      (.field ((Nat.lor a b : Nat) : F)) h
  u8_xor_mk : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
    EvalFnN world 1 "UInt8::xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h
  u64_to_field_mk : ∀ (n : Nat) (w : SourceValue F) (h : Heap F),
    isU64Val n w → n < natLimit →
    EvalFnN world 1 "UInt64::to_field" [w] h (.field (n : F)) h
  u64_from_field_mk : ∀ (n : Nat) (h : Heap F), n < natLimit →
    EvalFnN world 2 "UInt64::from_field" [.field (n : F)] h (u64WordOfNat F n) h
  u64_and_mk : ∀ (a b : Nat) (wa wb : SourceValue F) (h : Heap F),
    isU64Val a wa → isU64Val b wb →
    EvalFnN world 3 "UInt64::and" [wa, wb] h (u64WordOfNat F (Nat.land a b)) h
  u64_or_mk : ∀ (a b : Nat) (wa wb : SourceValue F) (h : Heap F),
    isU64Val a wa → isU64Val b wb →
    EvalFnN world 3 "UInt64::or" [wa, wb] h (u64WordOfNat F (Nat.lor a b)) h
  u64_xor_mk : ∀ (a b : Nat) (wa wb : SourceValue F) (h : Heap F),
    isU64Val a wa → isU64Val b wb →
    EvalFnN world 3 "UInt64::xor" [wa, wb] h (u64WordOfNat F (Nat.xor a b)) h

private abbrev u8fF (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

/-- Expected elaborated body of `UInt64::to_field(x)`. -/
def u64ToFieldExpr : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "x") <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u64 -> field: value exceeds 2^56 (top byte must be zero)",
                           runtimeCheck := true })
      [u8fF (.var "b7"), .literal (0 : F)]) <|
  .binary .add
    (.binary .add
      (.binary .add
        (.binary .add
          (.binary .add
            (.binary .add (u8fF (.var "b0"))
              (.binary .mul (.literal (256 : F)) (u8fF (.var "b1"))))
            (.binary .mul (.literal (65536 : F)) (u8fF (.var "b2"))))
          (.binary .mul (.literal (16777216 : F)) (u8fF (.var "b3"))))
        (.binary .mul (.literal (4294967296 : F)) (u8fF (.var "b4"))))
      (.binary .mul (.literal (1099511627776 : F)) (u8fF (.var "b5"))))
    (.binary .mul (.literal (281474976710656 : F)) (u8fF (.var "b6")))

/-- Expected elaborated body of `UInt64::from_field(value)`. -/
def u64FromFieldExpr : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) (.var "value") "bytes_le") <|
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.var "h0", .var "h1"]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.var "h2", .var "h3"]) <|
  .letValue (.tuple [.bind "b4", .bind "b5"])
    (.call "UInt8::from_fields" (some []) [.var "h4", .var "h5"]) <|
  .letValue (.tuple [.bind "b6", .bind "b7"])
    (.call "UInt8::from_fields" (some []) [.var "h6", .var "h7"]) <|
  .letValue (.bind "bytes")
    (.array [.var "b0", .var "b1", .var "b2", .var "b3",
             .var "b4", .var "b5", .var "b6", .var "b7"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u64 bytes do not recompose to the field value",
                           runtimeCheck := false })
      [.call "UInt64::to_field" (some []) [.var "bytes"], .var "value"]) <|
  .var "bytes"

/-- Expected elaborated body of `UInt64::{and,or,xor}(a, b)`. -/
def u64BitwiseExpr (op : String) : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                     .bind "a4", .bind "a5", .bind "a6", .bind "a7"]) (.var "a") <|
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "b") <|
  .array
    [.call op (some []) [.var "a0", .var "b0"],
     .call op (some []) [.var "a1", .var "b1"],
     .call op (some []) [.var "a2", .var "b2"],
     .call op (some []) [.var "a3", .var "b3"],
     .call op (some []) [.var "a4", .var "b4"],
     .call op (some []) [.var "a5", .var "b5"],
     .call op (some []) [.var "a6", .var "b6"],
     .call op (some []) [.var "a7", .var "b7"]]

/-- Computable typed check for the `UInt8`/`UInt64` library functions needed by
`U8U64FwdContracts`. -/
def checkU8U64LibFwd (s : Generic.Source F) : Bool :=
  checkFnTyped s "UInt8::to_field" [("byte", .field)] u8ToFieldExpr &&
  checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr &&
  checkFnTyped s "UInt8::raw_and" [("a", .field), ("b", .field)] u8RawAndExpr &&
  checkFnTyped s "UInt8::raw_or" [("a", .field), ("b", .field)] u8RawOrExpr &&
  checkFnTyped s "UInt8::and" [("a", .field), ("b", .field)] u8AndExpr &&
  checkFnTyped s "UInt8::or" [("a", .field), ("b", .field)] u8OrExpr &&
  checkFnTyped s "UInt8::xor" [("a", .field), ("b", .field)] u8XorExpr &&
  checkFnTyped s "UInt64::to_field" [("x", u64CoreTy)] u64ToFieldExpr &&
  checkFnTyped s "UInt64::from_field" [("value", .field)] u64FromFieldExpr &&
  checkFnTyped s "UInt64::and" [("a", u64CoreTy), ("b", u64CoreTy)] (u64BitwiseExpr "UInt8::and") &&
  checkFnTyped s "UInt64::or" [("a", u64CoreTy), ("b", u64CoreTy)] (u64BitwiseExpr "UInt8::or") &&
  checkFnTyped s "UInt64::xor" [("a", u64CoreTy), ("b", u64CoreTy)] (u64BitwiseExpr "UInt8::xor")

private theorem byteAt_bitwise (op : Bool → Bool → Bool) (hff : op false false = false)
    (a b i : Nat) :
    byteAt (Nat.bitwise op a b) i = Nat.bitwise op (byteAt a i) (byteAt b i) := by
  have hpow : 256 ^ i = 2 ^ (8 * i) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  have hmod : ∀ n : Nat, n % 256 = n % 2 ^ 8 := fun _ => rfl
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [byteAt, hpow, hmod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and, Nat.testBit_bitwise hff,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  · have hlt : Nat.bitwise op ((a / 2 ^ (8 * i)) % 2 ^ 8) ((b / 2 ^ (8 * i)) % 2 ^ 8) < 2 ^ 8 :=
      Nat.bitwise_lt_two_pow (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))).symm

private theorem byteAt_land (a b i : Nat) : byteAt (Nat.land a b) i = Nat.land (byteAt a i) (byteAt b i) :=
  byteAt_bitwise and rfl a b i

private theorem byteAt_lor (a b i : Nat) : byteAt (Nat.lor a b) i = Nat.lor (byteAt a i) (byteAt b i) :=
  byteAt_bitwise or rfl a b i

private theorem byteAt_xor (a b i : Nat) : byteAt (Nat.xor a b) i = Nat.xor (byteAt a i) (byteAt b i) :=
  byteAt_bitwise bne rfl a b i

private theorem byteAt_u64Pack {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let n := U64.pack b0 b1 b2 b3 b4 b5 b6 b7
    byteAt n 0 = b0 ∧ byteAt n 1 = b1 ∧ byteAt n 2 = b2 ∧ byteAt n 3 = b3 ∧
    byteAt n 4 = b4 ∧ byteAt n 5 = b5 ∧ byteAt n 6 = b6 ∧ byteAt n 7 = b7 := by
  dsimp only
  unfold byteAt U64.pack
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Constructively build `U8U64FwdContracts s.world` directly from `checkTables s = true`
and `checkU8U64LibFwd s = true` over any `FieldCompatible64 F` field! -/
theorem u8u64FwdContracts_of_check (fc : FieldCompatible64 F) {s : Generic.Source F}
    (ht : checkTables s = true) (hf : checkU8U64LibFwd s = true) :
    U8U64FwdContracts s.world := by
  simp only [checkU8U64LibFwd, Bool.and_eq_true, and_assoc] at hf
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hf
  have tables := u8TablesMatch_of_check ht
  have p_toF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c1
  have p_fromF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c2
  have p_rAnd := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c3
  have p_rOr := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c4
  have p_and := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c5
  have p_or := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c6
  have p_xor := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c7
  have p_64toF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c8
  have p_64fromF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c9
  have p_64and := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c10
  have p_64or := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c11
  have p_64xor := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) c12
  have h2ne0 : ((2 : Nat) : F) ≠ 0 := fc.ne_zero_of_pos56 (by omega) (by unfold natLimit; omega)
  have htoF : ∀ (b : Nat) (h : Heap F),
      EvalFnN s.world 0 "UInt8::to_field" [.field (b : F)] h (.field (b : F)) h :=
    fun b h => .intro (p_toF _ (by simp [Value.type])) (.var (by simp))
  have hfromF : ByteCheckFwd s.world true :=
    byteCheckFwd_true_of_provides
      (fun _ _ ha hb h => evalFnN_u8_range_pair_source tables ha hb h) p_fromF
  have hrawXor : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
      EvalFnN s.world 0 "UInt8::raw_xor" [.field (a : F), .field (b : F)] h
        (.field ((Nat.xor a b : Nat) : F)) h :=
    fun _ _ h ha hb => evalFnN_u8_raw_xor_source tables ha hb h
  have hrawAnd : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
      EvalFnN s.world 1 "UInt8::raw_and" [.field (a : F), .field (b : F)] h
        (.field ((Nat.land a b : Nat) : F)) h := by
    intro a b h ha hb
    refine .intro (p_rAnd _ (by simp [Value.type])) ?_
    unfold u8RawAndExpr
    refine mkF_let_bind (mkF_call (hrawXor a b h ha hb) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    have hdivEq : (((a : F) + (b : F)) - ((Nat.xor a b : Nat) : F)) / (2 : F) = ((Nat.land a b : Nat) : F) := by
      have hnat := add_eq_xor_add_two_mul_and a b
      have hcast : (a : F) + (b : F) = ((Nat.xor a b : Nat) : F) + (2 : F) * ((Nat.land a b : Nat) : F) := by
        have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
      have hsub : ((a : F) + (b : F)) - ((Nat.xor a b : Nat) : F) = (2 : F) * ((Nat.land a b : Nat) : F) := by
        linear_combination hcast
      rw [hsub, mul_div_cancel_left₀ _ (by simpa using h2ne0)]
    rw [← hdivEq]
    exact mkF_div (by simpa using h2ne0) (mkF_sub (mkF_add (.var (by simp)) (.var (by simp))) (.var (by simp))) .literal
  have hrawOr : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
      EvalFnN s.world 1 "UInt8::raw_or" [.field (a : F), .field (b : F)] h
        (.field ((Nat.lor a b : Nat) : F)) h := by
    intro a b h ha hb
    refine .intro (p_rOr _ (by simp [Value.type])) ?_
    unfold u8RawOrExpr
    refine mkF_let_bind (mkF_call (hrawXor a b h ha hb) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    have hdivEq : (((a : F) + (b : F)) + ((Nat.xor a b : Nat) : F)) / (2 : F) = ((Nat.lor a b : Nat) : F) := by
      have hnat := add_add_xor_eq_two_mul_or a b
      have hcast : ((a : F) + (b : F)) + ((Nat.xor a b : Nat) : F) = (2 : F) * ((Nat.lor a b : Nat) : F) := by
        have := congrArg (Nat.cast : Nat → F) hnat; simpa [Nat.cast_add, Nat.cast_mul] using this
      rw [hcast, mul_div_cancel_left₀ _ (by simpa using h2ne0)]
    rw [← hdivEq]
    exact mkF_div (by simpa using h2ne0) (mkF_add (mkF_add (.var (by simp)) (.var (by simp))) (.var (by simp))) .literal
  have hu8And : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
      EvalFnN s.world 2 "UInt8::and" [.field (a : F), .field (b : F)] h
        (.field ((Nat.land a b : Nat) : F)) h := fun a b h ha hb =>
    .intro (p_and _ (by simp [Value.type]))
      (mkF_call (hrawAnd a b h ha hb) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)))
  have hu8Or : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
      EvalFnN s.world 2 "UInt8::or" [.field (a : F), .field (b : F)] h
        (.field ((Nat.lor a b : Nat) : F)) h := fun a b h ha hb =>
    .intro (p_or _ (by simp [Value.type]))
      (mkF_call (hrawOr a b h ha hb) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)))
  have hu8Xor : ∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
      EvalFnN s.world 1 "UInt8::xor" [.field (a : F), .field (b : F)] h
        (.field ((Nat.xor a b : Nat) : F)) h := fun a b h ha hb =>
    .intro (p_xor _ (by simp [Value.type]))
      (mkF_call (hrawXor a b h ha hb) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)))
  have hu64ToF : ∀ (n : Nat) (w : SourceValue F) (h : Heap F),
      isU64Val n w → n < natLimit →
      EvalFnN s.world 1 "UInt64::to_field" [w] h (.field (n : F)) h := by
    intro n w h hw hn
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩ := hw
    have hb7 : b7 = 0 := by unfold U64.pack natLimit at hn; omega
    subst hb7
    have hpackF :
        (((((((b0 : F) + (256 : F) * (b1 : F)) + (65536 : F) * (b2 : F)) +
            (16777216 : F) * (b3 : F)) + (4294967296 : F) * (b4 : F)) +
            (1099511627776 : F) * (b5 : F)) + (281474976710656 : F) * (b6 : F)) =
        ((U64.pack b0 b1 b2 b3 b4 b5 b6 0 : Nat) : F) := by
      unfold U64.pack; push_cast; ring
    refine .intro (p_64toF _ (by simp [Value.type, u64CoreTy])) ?_
    unfold u64ToFieldExpr
    refine .letValue (.var (by simp))
      (matchPat_array8 "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7"
        (.field (b0 : F)) (.field (b1 : F)) (.field (b2 : F)) (.field (b3 : F))
        (.field (b4 : F)) (.field (b5 : F)) (.field (b6 : F)) (.field ((0 : Nat) : F))) ?_
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_call (htoF 0 h) (.cons (.var (by simp)) .nil)) .literal (by simp)) ?_
    rw [← hpackF]
    exact mkF_add (mkF_add (mkF_add (mkF_add (mkF_add (mkF_add
      (mkF_call (htoF b0 h) (.cons (.var (by simp)) .nil))
      (mkF_mul .literal (mkF_call (htoF b1 h) (.cons (.var (by simp)) .nil))))
      (mkF_mul .literal (mkF_call (htoF b2 h) (.cons (.var (by simp)) .nil))))
      (mkF_mul .literal (mkF_call (htoF b3 h) (.cons (.var (by simp)) .nil))))
      (mkF_mul .literal (mkF_call (htoF b4 h) (.cons (.var (by simp)) .nil))))
      (mkF_mul .literal (mkF_call (htoF b5 h) (.cons (.var (by simp)) .nil))))
      (mkF_mul .literal (mkF_call (htoF b6 h) (.cons (.var (by simp)) .nil)))
  have hu64FromF : ∀ (n : Nat) (h : Heap F), n < natLimit →
      EvalFnN s.world 2 "UInt64::from_field" [.field (n : F)] h (u64WordOfNat F n) h := by
    intro n h hn
    have hw : isU64Val n (u64WordOfNat F n) := isU64Val_u64WordOfNat (lt_trans hn (by decide))
    refine .intro (p_64fromF _ (by simp [Value.type])) ?_
    unfold u64FromFieldExpr
    have hvalEq : ((bytes8Const F n).toValue : SourceValue F) = u64WordOfNat F n := by
      simp [bytes8Const, u64WordOfNat, Constant.toValue, Value.mapAddress]
    refine .letValue (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (source_typed_array8 s _ _ _ _ _ _ _ _))
      (matchPat_array8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
    refine mkF_let_tuple2 (mkF_call (hfromF (byteAt n 0) (byteAt n 1) (byteAt_lt n 0) (byteAt_lt n 1) h)
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    refine mkF_let_tuple2 (mkF_call (hfromF (byteAt n 2) (byteAt n 3) (byteAt_lt n 2) (byteAt_lt n 3) h)
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    refine mkF_let_tuple2 (mkF_call (hfromF (byteAt n 4) (byteAt n 5) (byteAt_lt n 4) (byteAt_lt n 5) h)
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    refine mkF_let_tuple2 (mkF_call (hfromF (byteAt n 6) (byteAt n 7) (byteAt_lt n 6) (byteAt_lt n 7) h)
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
    refine mkF_let_bind (v := u64WordOfNat F n)
      (.array (.cons (.var (by simp)) (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) (.cons (.var (by simp))
          (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))))))) ?_
    refine mkF_let_wild
      (mkF_assertEq_field (mkF_call (hu64ToF n (u64WordOfNat F n) h hw hn) (.cons (.var (by simp)) .nil))
        (.var (by simp)) rfl) ?_
    exact .var (by simp)
  have mk64Bitwise : ∀ (fnNm opNm : String) (f : Nat → Nat → Nat) (dOp : Nat),
      dOp < 3 →
      (∀ a b i, byteAt (f a b) i = f (byteAt a i) (byteAt b i)) →
      WorldProvidesFnTyped s.world fnNm [("a", u64CoreTy), ("b", u64CoreTy)] (u64BitwiseExpr opNm) →
      (∀ (a b : Nat) (h : Heap F), a < 256 → b < 256 →
        EvalFnN s.world dOp opNm [.field (a : F), .field (b : F)] h (.field ((f a b : Nat) : F)) h) →
      ∀ (a b : Nat) (wa wb : SourceValue F) (h : Heap F),
        isU64Val a wa → isU64Val b wb →
        EvalFnN s.world 3 fnNm [wa, wb] h (u64WordOfNat F (f a b)) h := by
    intro fnNm opNm f dOp hdOp hbyte hp hop a b wa wb h hwa hwb
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hwa
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwb
    obtain ⟨ea0, ea1, ea2, ea3, ea4, ea5, ea6, ea7⟩ := byteAt_u64Pack ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
    obtain ⟨eb0, eb1, eb2, eb3, eb4, eb5, eb6, eb7⟩ := byteAt_u64Pack hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    have hu64Eq : u64WordOfNat F (f (U64.pack a0 a1 a2 a3 a4 a5 a6 a7) (U64.pack b0 b1 b2 b3 b4 b5 b6 b7)) =
        .tuple [.field ((f a0 b0 : Nat) : F), .field ((f a1 b1 : Nat) : F),
                .field ((f a2 b2 : Nat) : F), .field ((f a3 b3 : Nat) : F),
                .field ((f a4 b4 : Nat) : F), .field ((f a5 b5 : Nat) : F),
                .field ((f a6 b6 : Nat) : F), .field ((f a7 b7 : Nat) : F)] := by
      simp only [u64WordOfNat, hbyte, ea0, ea1, ea2, ea3, ea4, ea5, ea6, ea7,
        eb0, eb1, eb2, eb3, eb4, eb5, eb6, eb7]
    rw [hu64Eq]
    refine .intro (hp _ (by simp [Value.type, u64CoreTy])) ?_
    unfold u64BitwiseExpr
    refine .letValue (.var (by simp))
      (matchPat_array8 "a0" "a1" "a2" "a3" "a4" "a5" "a6" "a7"
        (.field (a0 : F)) (.field (a1 : F)) (.field (a2 : F)) (.field (a3 : F))
        (.field (a4 : F)) (.field (a5 : F)) (.field (a6 : F)) (.field (a7 : F))) ?_
    refine .letValue (.var (by simp))
      (matchPat_array8 "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7"
        (.field (b0 : F)) (.field (b1 : F)) (.field (b2 : F)) (.field (b3 : F))
        (.field (b4 : F)) (.field (b5 : F)) (.field (b6 : F)) (.field (b7 : F))) ?_
    exact .array
      (.cons (mkF_call (hop a0 b0 h ha0 hb0) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a1 b1 h ha1 hb1) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a2 b2 h ha2 hb2) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a3 b3 h ha3 hb3) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a4 b4 h ha4 hb4) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a5 b5 h ha5 hb5) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a6 b6 h ha6 hb6) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp)
      (.cons (mkF_call (hop a7 b7 h ha7 hb7) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) hdOp) .nil))))))))
  exact
    { u8_to_field_mk := htoF
      u8_raw_xor_mk := hrawXor
      u8_raw_and_mk := hrawAnd
      u8_raw_or_mk := hrawOr
      u8_and_mk := hu8And
      u8_or_mk := hu8Or
      u8_xor_mk := hu8Xor
      u64_to_field_mk := hu64ToF
      u64_from_field_mk := hu64FromF
      u64_and_mk := mk64Bitwise "UInt64::and" "UInt8::and" Nat.land 2 (by omega) byteAt_land p_64and hu8And
      u64_or_mk := mk64Bitwise "UInt64::or" "UInt8::or" Nat.lor 2 (by omega) byteAt_lor p_64or hu8Or
      u64_xor_mk := mk64Bitwise "UInt64::xor" "UInt8::xor" Nat.xor 1 (by omega) byteAt_xor p_64xor hu8Xor }

/-! #### `TypedForwardWorld` & Executable Check Discharge -/

/-- Typed, zero-vacuity forward world hypothesis for a `TypedLower`-lowered program:
every function preparation clause matches `SourceFunction.prepare` verbatim
(`WorldProvidesFnWellFormed` / `WorldProvidesFnTyped`), with ZERO untyped `WorldProvidesFn`. -/
structure TypedForwardWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (enums : String → Option Aiur.EnumDecl) (world : World F) : Prop where
  lowered : TypedLower.lowerProgram P cert sched = .ok lp
  enumsOk : EnumsMatchLowered P cert (scanFeatures P) lp.demand enums
  hints : HintTypesOk world
  byteCheck : lp.tier ≠ .none → ByteCheckFwd world (lp.tier == .u32 || lp.tier == .u64)
  u8u64 : lp.tier = .u64 → U8U64FwdContracts world
  providesFn : ∀ g ∈ lp.program.functions,
    WorldProvidesFnWellFormed enums world (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, tyToCore ty))
      (qualifyExprF F g.body)

/-- Executable typed check that every function in `prog` is present in `s.program` with
exact core parameter types and qualified body. -/
def checkFunctionsTyped (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.functions.all fun g =>
    checkFnTyped s (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, tyToCore ty))
      (qualifyExprF F g.body)

/-- Complete executable forward-world check for a prepared `Generic.Source F` across ALL
four linking tiers (`.none`, `.byte256`, `.u32`, `.u64`). -/
def checkTypedForwardWorld (s : Generic.Source F) (P : Program) (cert : ShapeCert)
    (lp : LoweredProgram) : Bool :=
  let tablesOk := match lp.tier with
    | .none => true
    | .byte256 => checkU8ByteTable s
    | .u32 => checkTables s &&
        checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr
    | .u64 => checkTables s && checkU8U64LibFwd s
  tablesOk && checkTypedEnums s P cert lp && checkFunctionsTyped s lp.program

/-- Constructively discharge `TypedForwardWorld P cert sched lp s.program.enum? s.world` directly from
`checkTypedForwardWorld s P cert lp = true` on ANY real `Generic.Source F`! -/
theorem typedForwardWorld_of_check (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
    (s : Generic.Source F)
    (hchk : checkTypedForwardWorld s P cert lp = true) :
    TypedForwardWorld P cert sched lp s.program.enum? s.world := by
  have hkeys : (P.ctors.map (·.key)).Nodup := (typedLowerProgram_inv hlow).1
  unfold checkTypedForwardWorld at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨htables, henums⟩, hfuncs⟩ := hchk
  refine
    { lowered := hlow
      enumsOk := enumsMatchLowered_of_check hkeys henums
      hints := hintTypesOk_of_source s
      byteCheck := ?_
      u8u64 := ?_
      providesFn := ?_ }
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact byteCheckFwd_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact byteCheckFwd_true_of_check htables.1 htables.2
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      have hff : checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr = true := by
        unfold checkU8U64LibFwd at htables
        simp only [Bool.and_eq_true] at htables
        exact htables.2.1.1.1.1.1.1.1.1.1.1.2
      exact byteCheckFwd_true_of_check htables.1 hff
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact u8u64FwdContracts_of_check fc htables.1 htables.2
  · intro g hg
    have h1 := List.all_eq_true.mp hfuncs g hg
    have hnoDollar : (qualified g.name).toList.head? ≠ some '$' := by
      simp [qualified, moduleName]
    exact worldProvidesFnWellFormed_of_checkFnTyped hnoDollar h1

/-! #### Helper Accessors on `TypedForwardWorld` -/

private theorem provides_demandedHelper {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world) (g : Fn)
    (hmem : g ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64))
    (hef : (g.params.map fun (nm, ty) => (nm, tyToCore ty)).all (fun p => isEnumFreeCoreTy p.2) = true) :
    WorldProvidesFnTyped world (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, tyToCore ty)) (qualifyExprF F g.body) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ := typedLowerProgram_inv fw.lowered
  have hgMem : g ∈ lp.program.functions := by
    rw [hfuncs]
    apply List.mem_append_right
    apply List.mem_append_left
    rw [← hdem']
    exact hmem
  exact (fw.providesFn g hgMem).toTyped hef

theorem TypedForwardWorld.providesCheckU8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needCheckU56 = true ∨ lp.demand.needMul56 = true ∨ lp.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "check_u8") [("x", .field)]
      (qualifyExprF F (checkU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hc : (lp.demand.needCheckU56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true := by
    rcases hd with h | h | h <;> simp [h]
  simpa [checkU8Fn, tyToCore] using provides_demandedHelper fw
    (checkU8Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hc]) (by simp [checkU8Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesCheckU16 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needCheckU16 = true) :
    WorldProvidesFnTyped world (qualified "check_u16") [("x", .field)]
      (qualifyExprF F (checkU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [checkU16Fn, tyToCore] using provides_demandedHelper fw
    (checkU16Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [checkU16Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesCheckU24 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needCheckU24 = true ∨ lp.demand.needMul56 = true) :
    WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (checkU24Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hc : (lp.demand.needCheckU24 || lp.demand.needMul56) = true := by
    rcases hd with h | h <;> simp [h]
  simpa [checkU24Fn, tyToCore] using provides_demandedHelper fw
    (checkU24Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hc]) (by simp [checkU24Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesCheckU56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needCheckU56 = true ∨ lp.demand.needMul56 = true ∨ lp.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (checkU56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hc : (lp.demand.needCheckU56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true := by
    rcases hd with h | h | h <;> simp [h]
  simpa [checkU56Fn, tyToCore] using provides_demandedHelper fw
    (checkU56Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hc]) (by simp [checkU56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesSubBorrow56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrow56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [subBorrow56Fn, tyToCore] using provides_demandedHelper fw
    (subBorrow56Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [subBorrow56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesSubBorrowU8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_u8") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrowU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [subBorrowU8Fn, tyToCore] using provides_demandedHelper fw
    (subBorrowU8Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [subBorrowU8Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesSubBorrowU16 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_u16") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrowU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [subBorrowU16Fn, tyToCore] using provides_demandedHelper fw
    (subBorrowU16Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [subBorrowU16Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesSubBorrowU32 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_u32") [("x", .field), ("y", .field)]
      (qualifyExprF F (subBorrowU32Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [subBorrowU32Fn, tyToCore] using provides_demandedHelper fw
    (subBorrowU32Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [subBorrowU32Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesSplit32_24 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needMul56 = true) :
    WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (split32_24Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [split32_24Fn, tyToCore] using provides_demandedHelper fw
    (split32_24Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [split32_24Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesMul56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needMul56 = true) :
    WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F mul56Fn.body) := by
  simpa [mul56Fn, tyToCore] using provides_demandedHelper fw mul56Fn
    (by unfold demandedHelpers; simp [hd]) (by simp [mul56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesDivMod56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F divmod56Fn.body) := by
  simpa [divmod56Fn, tyToCore] using provides_demandedHelper fw divmod56Fn
    (by unfold demandedHelpers; simp [hd]) (by simp [divmod56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesDivModU8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_u8") [("x", .field), ("y", .field)]
      (qualifyExprF F (divmodU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [divmodU8Fn, tyToCore] using provides_demandedHelper fw
    (divmodU8Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [divmodU8Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesDivMod256_56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_256_56") [("x", .field)]
      (qualifyExprF F (divmod256_56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [divmod256_56Fn, tyToCore] using provides_demandedHelper fw
    (divmod256_56Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [divmod256_56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesDivModSmall56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_small_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (divmodSmall56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  simpa [divmodSmall56Fn, tyToCore] using provides_demandedHelper fw
    (divmodSmall56Fn (lp.tier == .u32 || lp.tier == .u64))
    (by unfold demandedHelpers; simp [hd]) (by simp [divmodSmall56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesPow56Loop {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needPow56 = true) :
    WorldProvidesFnTyped world (qualified "pow_56_loop")
      [("base", .field), ("exp", .field), ("acc", .field)]
      (qualifyExprF F pow56LoopFn.body) := by
  simpa [pow56LoopFn, tyToCore] using provides_demandedHelper fw pow56LoopFn
    (by unfold demandedHelpers; simp [hd]) (by simp [pow56LoopFn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesPow56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needPow56 = true) :
    WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
      (qualifyExprF F pow56Fn.body) := by
  simpa [pow56Fn, tyToCore] using provides_demandedHelper fw pow56Fn
    (by unfold demandedHelpers; simp [hd]) (by simp [pow56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesGcd56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needGcd56 = true) :
    WorldProvidesFnTyped world (qualified "gcd_56") [("a", .field), ("b", .field)]
      (qualifyExprF F gcd56Fn.body) := by
  simpa [gcd56Fn, tyToCore] using provides_demandedHelper fw gcd56Fn
    (by unfold demandedHelpers; simp [hd]) (by simp [gcd56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesShl56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needShl56 = true) :
    WorldProvidesFnTyped world (qualified "shl_56") [("x", .field), ("k", .field)]
      (qualifyExprF F shl56Fn.body) := by
  simpa [shl56Fn, tyToCore] using provides_demandedHelper fw shl56Fn
    (by unfold demandedHelpers; simp [hd]) (by simp [shl56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesShr56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needShr56 = true) :
    WorldProvidesFnTyped world (qualified "shr_56") [("x", .field), ("k", .field)]
      (qualifyExprF F shr56Fn.body) := by
  simpa [shr56Fn, tyToCore] using provides_demandedHelper fw shr56Fn
    (by unfold demandedHelpers; simp [hd]) (by simp [shr56Fn, tyToCore, isEnumFreeCoreTy])

theorem TypedForwardWorld.providesDataToObj {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needDataCoerce = true) {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) (hv : validData P cert d = true) :
    WorldProvidesFnWellFormed enums world (qualified (dataToObjFnName d))
      [("x", repCoreTy P cert (scanFeatures P) (.data d))]
      (qualifyExprF F (dataToObjFn { P, cert, feat := scanFeatures P, sched } d D).body) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ := typedLowerProgram_inv fw.lowered
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hget : cert.datas.zipIdx[d]? = some (D, d) := by
      rw [List.getElem?_zipIdx]
      change (cert.data? d).map (fun x => (x, 0 + d)) = some (D, d)
      rw [hD]; simp
    exact List.mem_of_getElem? hget
  have hmem : dataToObjFn cx d D ∈ demandedDataCoerceFns cx lp.demand := by
    unfold demandedDataCoerceFns
    simp only [hd, ↓reduceIte, List.mem_flatten]
    refine ⟨[dataToObjFn cx d D, objToDataFn cx d D], ?_, List.mem_cons_self⟩
    rw [List.mem_filterMap]
    exact ⟨(D, d), hmemZip, by simp [cx, hv]⟩
  have hwf := fw.providesFn (dataToObjFn cx d D) (by
    rw [hfuncs]
    apply List.mem_append_right
    apply List.mem_append_right
    rw [← hdem']
    exact hmem)
  simpa [dataToObjFn, TCx.aiurTy, tyToCore_aiurTyOf, cx] using hwf

theorem TypedForwardWorld.providesObjToData {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hd : lp.demand.needDataCoerce = true) {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) (hv : validData P cert d = true) :
    WorldProvidesFnWellFormed enums world (qualified (objToDataFnName d))
      [("x", .enum objQName)]
      (qualifyExprF F (objToDataFn { P, cert, feat := scanFeatures P, sched } d D).body) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem', _, _, _, hfuncs⟩ := typedLowerProgram_inv fw.lowered
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hget : cert.datas.zipIdx[d]? = some (D, d) := by
      rw [List.getElem?_zipIdx]
      change (cert.data? d).map (fun x => (x, 0 + d)) = some (D, d)
      rw [hD]; simp
    exact List.mem_of_getElem? hget
  have hmem : objToDataFn cx d D ∈ demandedDataCoerceFns cx lp.demand := by
    unfold demandedDataCoerceFns
    simp only [hd, ↓reduceIte, List.mem_flatten]
    refine ⟨[dataToObjFn cx d D, objToDataFn cx d D], ?_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rw [List.mem_filterMap]
    exact ⟨(D, d), hmemZip, by simp [cx, hv]⟩
  have hwf := fw.providesFn (objToDataFn cx d D) (by
    rw [hfuncs]
    apply List.mem_append_right
    apply List.mem_append_right
    rw [← hdem']
    exact hmem)
  simpa [objToDataFn, objTy, objName, tyToCore, objQName, qualifyName, qualified, moduleName,
    Instance.symbol, Lower.hasDoubleColon, cx] using hwf

/-- Constructive `UInt32` library forward contracts wrapping `U32WorldSpecBounded` from
`InlineFuseDriverBridge` (directly discharged from `checkTables` + `checkU32LibTyped` +
`checkU32ProgHelpers` on real `Generic.Source F`, zero vacuity). -/
abbrev U32LibFwdContracts (world : World F) (u32D : Nat) : Prop :=
  InlineFuseDriverBridge.U32WorldSpecBounded world u32D

/-- Constructively build `U32LibFwdContracts s.world InlineFuseDriverBridge.u32SpecDepth`
directly from the executable typed source check `InlineFuseDriverBridge.checkU32WorldSpec s = true`. -/
theorem u32LibFwdContracts_of_check (fc : FieldCompatible64 F) {s : Generic.Source F}
    (hchk : InlineFuseDriverBridge.checkU32WorldSpec s = true) :
    U32LibFwdContracts s.world InlineFuseDriverBridge.u32SpecDepth :=
  InlineFuseDriverBridge.u32WorldSpecBounded_of_check fc hchk

end GadgetBuilders

/-! ## Section 2: Host Hint Completeness (`ValidHostHints` / `DeterministicHintComplete`) -/

section HostHintCompleteness

variable {F : Type} [Field F] [DecidableEq F]

/-- Canonical field-to-natural decoder below Goldilocks (`2^64 - 2^32 + 1`). -/
def CanonicalToNat (F : Type) [NatCast F] (toNat : F → Nat) : Prop :=
  ∀ n : Nat, n < fieldBound64 → toNat (n : F) = n

/-- Goldilocks (`ZMod 18446744069414584321`) with `ZMod.val` is canonical below `fieldBound64`. -/
theorem canonicalToNat_goldilocks : CanonicalToNat U32.Goldilocks.F ZMod.val := by
  intro n hn
  have hlt : n < U32.Goldilocks.modulus := by
    have hmod : U32.Goldilocks.modulus = fieldBound64 := rfl
    omega
  simpa using ZMod.val_natCast_of_lt hlt

/-- Host-hint validity connecting `Hints.dispatcher toNat` to `EvalExpr.hint`:
`toNat` is canonical below `fieldBound64` and `world` accepts the core types of all
four host hint channels (`bytes_le`, `u32.bytes`, `ixcc.divmod`, `ixcc.divmod64`). -/
structure ValidHostHints (world : World F) (toNat : F → Nat) : Prop where
  canonical : CanonicalToNat F toNat
  hintTypes : HintTypesOk world

/-- Strongest deterministic hint completeness on a real `Generic.Source F`:
`s.checkedHints (Hints.dispatcher toNat)` returns `.ok` with the exact arithmetic witness
on every valid input to `bytes_le`, `u32.bytes`, `ixcc.divmod`, and `ixcc.divmod64`. -/
structure DeterministicHintComplete (s : Generic.Source F) (toNat : F → Nat) : Prop where
  valid : ValidHostHints s.world toNat
  bytes_le_ok : ∀ n : Nat, n < fieldBound64 →
    ∃ wit hty,
      s.checkedHints (Hints.dispatcher toNat) "bytes_le" (.field (n : F))
        ((Aiur.Generic.Ty.array .field 8).subst []).toCore = .ok ⟨wit, hty⟩ ∧
      wit = .tuple ((List.range 8).map fun i => .field ((byteAt n i : Nat) : F))
  u32_bytes_ok : ∀ n : Nat, n < fieldBound64 →
    ∃ wit hty,
      s.checkedHints (Hints.dispatcher toNat) "u32.bytes" (.field (n : F))
        ((Aiur.Generic.Ty.array .field 4).subst []).toCore = .ok ⟨wit, hty⟩ ∧
      wit = .tuple ((List.range 4).map fun i => .field ((byteAt n i : Nat) : F))
  divmod_ok : ∀ a b : Nat, a < fieldBound64 → b < fieldBound64 →
    ∃ wit hty,
      s.checkedHints (Hints.dispatcher toNat) "ixcc.divmod"
        (.tuple [.field (a : F), .field (b : F)])
        ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore = .ok ⟨wit, hty⟩ ∧
      wit = .tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]
  divmod64_ok : ∀ a b : Nat, a < U64.base → b < U64.base →
    ∃ wit hty,
      s.checkedHints (Hints.dispatcher toNat) "ixcc.divmod64"
        (.tuple [u64WordOfNat F a, u64WordOfNat F b])
        ((Aiur.Generic.Ty.tuple [.field, .field, .field, .field]).subst []).toCore = .ok ⟨wit, hty⟩ ∧
      wit = .tuple [.field (((a / b) % 4294967296 : Nat) : F),
                    .field (((a / b) / 4294967296 : Nat) : F),
                    .field (((a % b) % 4294967296 : Nat) : F),
                    .field (((a % b) / 4294967296 : Nat) : F)]

omit [DecidableEq F] in
/-- **Constructive `bytes_le` witness existence:** for any `k ≤ 8` and `n < 2^(8*k)`,
the 8-byte little-endian decomposition exists, matches `Hints.dispatcher toNat "bytes_le"`,
passes `world.typed`, has all bytes `< 256`, zero top bytes (`i ≥ k`), and recomposes to `n`! -/
theorem bytes_le_hint_exists {world : World F} {toNat : F → Nat}
    (vh : ValidHostHints world toNat) {k n : Nat} (hk : k ≤ 8) (hn : n < 2 ^ (8 * k))
    (hn64 : n < fieldBound64) :
    ∃ bs : List Nat,
      bs.length = 8 ∧
      (∀ b ∈ bs, b < 256) ∧
      (∀ i, k ≤ i → i < 8 → bs[i]?.getD 0 = 0) ∧
      (List.range k).foldr (fun i acc => bs[i]?.getD 0 * 256 ^ i + acc) 0 = n ∧
      Hints.dispatcher toNat "bytes_le" (.field (n : F)) =
        .ok (.tuple (bs.map fun b => .field (b : F))) ∧
      world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
        (.tuple (bs.map fun b => .field (b : F))) = true := by
  let bs : List Nat := (List.range 8).map (byteAt n)
  have hrecomp : ∀ m : Nat, m ≤ 8 →
      (List.range m).foldr (fun i acc => bs[i]?.getD 0 * 256 ^ i + acc) 0 = n % 256 ^ m := by
    intro m hm
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
      have hshift : ∀ (xs : List Nat) (c : Nat),
          xs.foldr (fun i acc => bs[i]?.getD 0 * 256 ^ i + acc) c =
          xs.foldr (fun i acc => bs[i]?.getD 0 * 256 ^ i + acc) 0 + c := by
        intro xs c; induction xs with
        | nil => simp
        | cons x tl iht => simp [iht]; omega
      rw [hshift, ih (by omega)]
      have hm8 : m < 8 := by omega
      have hget : bs[m]? = some (byteAt n m) := by simp [bs, hm8]
      rw [hget]
      simp only [Option.getD_some, byteAt]
      have hpow : 256 ^ (m + 1) = 256 ^ m * 256 := Nat.pow_succ _ _
      rw [hpow]
      have hpos : 0 < 256 ^ m := Nat.pos_of_ne_zero (by positivity)
      have hmod_mul : n % (256 ^ m * 256) = n % 256 ^ m + 256 ^ m * ((n / 256 ^ m) % 256) := by
        have h1 : 256 ^ m * (n / 256 ^ m) + n % 256 ^ m = n := Nat.div_add_mod n (256 ^ m)
        have h2 : 256 * ((n / 256 ^ m) / 256) + (n / 256 ^ m) % 256 = n / 256 ^ m :=
          Nat.div_add_mod (n / 256 ^ m) 256
        have hdecomp : n = (256 ^ m * 256) * ((n / 256 ^ m) / 256) +
            (n % 256 ^ m + 256 ^ m * ((n / 256 ^ m) % 256)) := by
          calc n = 256 ^ m * (n / 256 ^ m) + n % 256 ^ m := h1.symm
            _ = 256 ^ m * (256 * ((n / 256 ^ m) / 256) + (n / 256 ^ m) % 256) + n % 256 ^ m := by rw [h2]
            _ = (256 ^ m * 256) * ((n / 256 ^ m) / 256) +
                  (n % 256 ^ m + 256 ^ m * ((n / 256 ^ m) % 256)) := by ring
        have hlt1 : n % 256 ^ m < 256 ^ m := Nat.mod_lt n hpos
        have hlt2 : (n / 256 ^ m) % 256 < 256 := Nat.mod_lt _ (by omega)
        have hlt : n % 256 ^ m + 256 ^ m * ((n / 256 ^ m) % 256) < 256 ^ m * 256 := by
          have hle : (n / 256 ^ m) % 256 + 1 ≤ 256 := hlt2
          have hmul : 256 ^ m * ((n / 256 ^ m) % 256 + 1) ≤ 256 ^ m * 256 :=
            Nat.mul_le_mul_left _ hle
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hmod_mul, Nat.mul_comm (256 ^ m)]
  have hpowEq : 256 ^ k = 2 ^ (8 * k) := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  refine ⟨bs, by simp [bs], ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact byteAt_lt n i
  · intro i hki hi8
    have hget : bs[i]? = some (byteAt n i) := by simp [bs, hi8]
    rw [hget]
    simp only [Option.getD_some]
    apply byteAt_eq_zero
    have h1 : 2 ^ (8 * k) ≤ 256 ^ i := by
      rw [← hpowEq]; exact Nat.pow_le_pow_right (by omega) hki
    omega
  · rw [hrecomp k hk, hpowEq, Nat.mod_eq_of_lt hn]
  · simp [Hints.dispatcher, Aiur.Library.U64.hints, vh.canonical n hn64, bs, byteAt, List.range_succ]
  · simpa [bs, List.range_succ, List.map] using
      vh.hintTypes.typed_arr8 (byteAt n 0 : F) (byteAt n 1 : F) (byteAt n 2 : F) (byteAt n 3 : F)
        (byteAt n 4 : F) (byteAt n 5 : F) (byteAt n 6 : F) (byteAt n 7 : F)

omit [DecidableEq F] in
/-- **Constructive `u32.bytes` witness existence:** for any `n < 2^32`, the 4-byte LE
decomposition matches `Hints.dispatcher toNat "u32.bytes"`, passes `world.typed`,
has all bytes `< 256`, and packs via `U32.pack` to `n`. -/
theorem u32_bytes_hint_exists {world : World F} {toNat : F → Nat}
    (vh : ValidHostHints world toNat) {n : Nat} (hn : n < U32.base) :
    ∃ b0 b1 b2 b3 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      U32.pack b0 b1 b2 b3 = n ∧
      Hints.dispatcher toNat "u32.bytes" (.field (n : F)) =
        .ok (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) ∧
      world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
        (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) = true := by
  have hn64 : n < fieldBound64 := lt_trans hn (by decide)
  refine ⟨byteAt n 0, byteAt n 1, byteAt n 2, byteAt n 3,
    byteAt_lt n 0, byteAt_lt n 1, byteAt_lt n 2, byteAt_lt n 3,
    by unfold byteAt U32.pack U32.base at *; omega, ?_, vh.hintTypes.typed_arr4 _ _ _ _⟩
  simp [Hints.dispatcher, Aiur.Library.U64.hints, Aiur.Library.U32.hints,
    vh.canonical n hn64, byteAt, List.range_succ]

omit [DecidableEq F] in
/-- **Constructive `ixcc.divmod` witness existence:** for any `a < 2^56` and `0 < b < 2^56`,
`(a / b, a % b)` matches `Hints.dispatcher toNat "ixcc.divmod"`, passes `world.typed`,
and satisfies `b * q + r = a ∧ r < b ∧ q < natLimit`. -/
theorem divmod_hint_exists {world : World F} {toNat : F → Nat}
    (vh : ValidHostHints world toNat) {a b : Nat}
    (ha : a < natLimit) (hbPos : 0 < b) (hb : b < natLimit) :
    ∃ q r : Nat,
      q < natLimit ∧ r < b ∧ b * q + r = a ∧
      Hints.dispatcher toNat "ixcc.divmod" (.tuple [.field (a : F), .field (b : F)]) =
        .ok (.tuple [.field (q : F), .field (r : F)]) ∧
      world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore
        (.tuple [.field (q : F), .field (r : F)]) = true := by
  have ha64 : a < fieldBound64 := lt_trans ha (by decide)
  have hb64 : b < fieldBound64 := lt_trans hb (by decide)
  refine ⟨a / b, a % b, Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha,
    Nat.mod_lt a hbPos, Nat.div_add_mod a b, ?_, vh.hintTypes.typed_tup2 _ _⟩
  simp [Hints.dispatcher, vh.canonical a ha64, vh.canonical b hb64]

omit [DecidableEq F] in
private theorem wordOfBytes_u64 {toNat : F → Nat} (hcan : CanonicalToNat F toNat)
    {n : Nat} (hn : n < U64.base) :
    Hints.wordOfBytes toNat
      [.field (byteAt n 0 : F), .field (byteAt n 1 : F), .field (byteAt n 2 : F), .field (byteAt n 3 : F),
       .field (byteAt n 4 : F), .field (byteAt n 5 : F), .field (byteAt n 6 : F), .field (byteAt n 7 : F)] =
      some n := by
  have hlt : ∀ i, byteAt n i < fieldBound64 := fun i => lt_trans (byteAt_lt n i) (by decide)
  simp only [Hints.wordOfBytes, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
    hcan _ (hlt 0), hcan _ (hlt 1), hcan _ (hlt 2), hcan _ (hlt 3),
    hcan _ (hlt 4), hcan _ (hlt 5), hcan _ (hlt 6), hcan _ (hlt 7),
    byteAt_lt n 0, byteAt_lt n 1, byteAt_lt n 2, byteAt_lt n 3,
    byteAt_lt n 4, byteAt_lt n 5, byteAt_lt n 6, byteAt_lt n 7, ↓reduceIte, Option.some.injEq]
  unfold byteAt U64.base at *; omega

omit [DecidableEq F] in
/-- **Constructive `ixcc.divmod64` witness existence:** for any `a < 2^64` and `0 < b < 2^64`,
the 32-bit half decomposition `(q_lo, q_hi, r_lo, r_hi)` matches `Hints.dispatcher toNat "ixcc.divmod64"`,
passes `world.typed`, and satisfies `b * (q_lo + 2^32 * q_hi) + (r_lo + 2^32 * r_hi) = a`. -/
theorem divmod64_hint_exists {world : World F} {toNat : F → Nat}
    (vh : ValidHostHints world toNat) {a b : Nat}
    (ha : a < U64.base) (hbPos : 0 < b) (hb : b < U64.base) :
    ∃ qLo qHi rLo rHi : Nat,
      qLo < U32.base ∧ qHi < U32.base ∧ rLo < U32.base ∧ rHi < U32.base ∧
      rLo + U32.base * rHi < b ∧
      b * (qLo + U32.base * qHi) + (rLo + U32.base * rHi) = a ∧
      Hints.dispatcher toNat "ixcc.divmod64"
        (.tuple [bytes8Const F a, bytes8Const F b]) =
        .ok (.tuple [.field (qLo : F), .field (qHi : F), .field (rLo : F), .field (rHi : F)]) ∧
      world.typed ((Aiur.Generic.Ty.tuple [.field, .field, .field, .field]).subst []).toCore
        (.tuple [.field (qLo : F), .field (qHi : F), .field (rLo : F), .field (rHi : F)]) = true := by
  let q := a / b
  let r := a % b
  have hqLt : q < U64.base := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < U64.base := lt_trans hrLtB hb
  refine ⟨q % 4294967296, q / 4294967296, r % 4294967296, r / 4294967296,
    by unfold U32.base; omega, by unfold U32.base U64.base at *; omega,
    by unfold U32.base; omega, by unfold U32.base U64.base at *; omega,
    by unfold U32.base; omega,
    by
      have h1 : q % 4294967296 + U32.base * (q / 4294967296) = q := by unfold U32.base; omega
      have h2 : r % 4294967296 + U32.base * (r / 4294967296) = r := by unfold U32.base; omega
      rw [h1, h2]; exact Nat.div_add_mod a b,
    ?_, vh.hintTypes.typed_tup4 _ _ _ _⟩
  simp only [Hints.dispatcher, bytes8Const, wordOfBytes_u64 vh.canonical ha,
    wordOfBytes_u64 vh.canonical hb, q, r]

omit [Field F] in
private theorem checkedHints_ok_of_provide (s : Generic.Source F) {d : HintDispatcher F}
    {nm : String} {k : SourceValue F} {kc : Constant F} {ty : Aiur.Ty} {wit : Constant F}
    (hkc : k.toConstant? = some kc) (hd : d nm kc = .ok wit)
    (hty : s.world.typed ty wit = true) :
    s.checkedHints d nm k ty = .ok ⟨wit, hty⟩ := by
  simp [Generic.Source.checkedHints, HintDispatcher.provide, hkc, hd,
    bind, Except.bind, pure, Except.pure, hty]

/-- Every `Generic.Source F` over a field with canonical `toNat` satisfies
`DeterministicHintComplete s toNat` unconditionally! -/
theorem deterministicHintComplete_of_source (s : Generic.Source F) {toNat : F → Nat}
    (hcan : CanonicalToNat F toNat) :
    DeterministicHintComplete s toNat := by
  have vh : ValidHostHints s.world toNat := ⟨hcan, hintTypesOk_of_source s⟩
  refine ⟨vh, ?_, ?_, ?_, ?_⟩
  · intro n hn
    let wit : Constant F := .tuple ((List.range 8).map fun i => .field ((byteAt n i : Nat) : F))
    have hty : s.world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore wit = true := by
      simpa [wit, List.range_succ, List.map] using
        source_typed_array8 s (byteAt n 0 : F) (byteAt n 1 : F) (byteAt n 2 : F) (byteAt n 3 : F)
          (byteAt n 4 : F) (byteAt n 5 : F) (byteAt n 6 : F) (byteAt n 7 : F)
    refine ⟨wit, hty, checkedHints_ok_of_provide s (kc := .field (n : F)) (by simp [Value.toConstant?]) ?_ hty, rfl⟩
    simp [Hints.dispatcher, Aiur.Library.U64.hints, hcan n hn, wit, byteAt]
  · intro n hn
    let wit : Constant F := .tuple ((List.range 4).map fun i => .field ((byteAt n i : Nat) : F))
    have hty : s.world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore wit = true := by
      simpa [wit, List.range_succ, List.map] using
        source_typed_array4 s (byteAt n 0 : F) (byteAt n 1 : F) (byteAt n 2 : F) (byteAt n 3 : F)
    refine ⟨wit, hty, checkedHints_ok_of_provide s (kc := .field (n : F)) (by simp [Value.toConstant?]) ?_ hty, rfl⟩
    simp [Hints.dispatcher, Aiur.Library.U64.hints, Aiur.Library.U32.hints, hcan n hn, wit, byteAt]
  · intro a b ha hb
    let wit : Constant F := .tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]
    have hty : s.world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore wit = true :=
      source_typed_tuple2 s _ _
    have htc : (Value.tuple [.field (a : F), .field (b : F)] : SourceValue F).toConstant? =
        some (.tuple [.field (a : F), .field (b : F)]) := by
      simp [Value.toConstant?]
    refine ⟨wit, hty, checkedHints_ok_of_provide s htc ?_ hty, rfl⟩
    simp [Hints.dispatcher, hcan a ha, hcan b hb, wit]
  · intro a b ha hb
    let wit : Constant F :=
      .tuple [.field (((a / b) % 4294967296 : Nat) : F),
              .field (((a / b) / 4294967296 : Nat) : F),
              .field (((a % b) % 4294967296 : Nat) : F),
              .field (((a % b) / 4294967296 : Nat) : F)]
    have hty : s.world.typed ((Aiur.Generic.Ty.tuple [.field, .field, .field, .field]).subst []).toCore wit = true :=
      source_typed_tuple4 s _ _ _ _
    have htc : (Value.tuple [u64WordOfNat F a, u64WordOfNat F b]).toConstant? =
        some (.tuple [bytes8Const F a, bytes8Const F b]) := by
      simp [u64WordOfNat, bytes8Const, Value.toConstant?]
    refine ⟨wit, hty, checkedHints_ok_of_provide s htc ?_ hty, rfl⟩
    simp [Hints.dispatcher, bytes8Const, wordOfBytes_u64 hcan ha, wordOfBytes_u64 hcan hb, wit]

/-- Unconditional deterministic host-hint completeness over `Aiur.Library.U32.Goldilocks.F`. -/
theorem deterministicHintComplete_goldilocks (s : Generic.Source U32.Goldilocks.F) :
    DeterministicHintComplete s ZMod.val :=
  deterministicHintComplete_of_source s canonicalToNat_goldilocks

end HostHintCompleteness

end IxCC.AiurBackend.TypedForward

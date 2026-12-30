import IxCCAiur.PrimLinkDefs
import Batteries.Tactic.OpenPrivate
import IxCCAiur.KernelPrimWorldCheck
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompressionCore
import IxCCAiur.WorldTransform
import IxCCAiur.CompiledCert
import IxCCAiur.TypedClaim

/-! # Certified Dynamic Verified-Primitive Linking for `IxCCAiur` (`IxCCAiur.KernelPrimLink`)

Provides certified `@[circuit_intrinsic "ixvm.prim.*"]` lowering, `TypedRep` adapter synthesis,
demand-driven multi-field linking, and end-to-end backward soundness bridging `IxCCAiur`-compiled
programs (including `IxCK` / `IxVM`) to the verified, hand-tuned `KernelPrim` chips proved in
`IxCCAiur.KernelPrimSpec` — with zero TCB expansion:

1. **Verified Kernel Primitive Taxonomy (`KernelPrimOp`, 36 ops across 4 families)**:
   - Multi-limb `Nat` (`"ixvm.prim.nat_{succ,pred,add,sub,mul,div,mod,div_mod,pow,gcd,beq,ble,blt,
     land,lor,xor,shl,shr}"`) → `KernelPrim::klimbs_*`.
   - Signed `Int` (`"ixvm.prim.int_{neg,nat_abs,add,sub,mul,ediv,emod,bdiv,bmod,pow}"`) →
     `KernelPrim::int_*`.
   - Arbitrary-width `BitVec` (`"ixvm.prim.bitvec_{to_nat,ult}"`) → `KernelPrim::bitvec_*`.
   - `String` / `Bytes::Stream` & UTF-8 (`"ixvm.prim.str_{eq,append,byte_size,utf8_valid,
     utf8_encode,last_char}"`) → `KernelPrim::bytestream_*` / `KernelPrim::utf8_*`.
2. **`TypedRep` Adapter Synthesis & Proved Adapter Soundness**:
   - Supports direct canonical `KernelPrim` ABI (`Lists::List<UInt64::U64>`,
     `(Field, Lists::List<UInt64::U64>)`, `Bytes::Stream`, `Field`, `()`),
   - Scalar `Field` (`< 2^56`) `Nat` ABI via `KernelPrim::klimbs_{of_field,to_field}`,
   - Boxed `Prog::Obj`, `UInt64::U64`, `Bool` 2-ctor enums (`BoolEnumDesc`), 2-field structs
     (`Prod2Desc`), `Prog::D<id>` limb lists (`DataLimbListDesc`), and `Prog::D<id>` byte lists
     (`CompressionIntrinsics.DataByteListSpec`).
   - Proves `EvalFn` soundness for both generated recursive limb-list adapters
     (`eval_dataLimbListToKlimbs_sound`, `eval_klimbsToDataLimbList_sound`).
3. **Lowering Pass (`lowerKernelPrimOps`, `lowerKernelPrimProgram`), Resolver & Validator**:
   - `resolveKernelPrimBindings` & fail-closed `validateKernelPrimBindings` from
     `Schedule.CircuitSchedule`,
   - Strictly plain (`Lower.isPlainExpr = true`) proofs (`kernelPrimOpExpr_plain`,
     `kernelPrimOpBody_plain`, `lowerKernelPrimExpr_plain`, `lowerKernelPrimFn_plain`,
     `lowerKernelPrimOps_plain`).
4. **Deduplicated Demand-Driven Linker & World Check**:
   - `usesKernelPrimLibrary`, `linkedProgramWithKernelPrimNat`, `linkedProgramWithKernelPrim`,
     `checkKernelPrimLinkedWorld`, and `checkKernelPrimLinkedWorld_sound`.
5. **Certified Per-Op & Whole-Program Backward Soundness**:
   - `KernelPrimOpSpec` & `evalFn_kernelPrimOp_sound` discharging all 35 ops directly from
     `KernelPrimSpec.KernelPrimContracts`.
   - `evalExpr_kernelPrimScalarNatBody_inv` discharging all 16 scalar `Field` `< 2^56`
     `Nat` ops directly from `KernelPrimContracts` (exact mathematical `Nat` ops + automatic
     `< 2^56` range enforcement!).
   - Whole-program backward simulation (`lowerKernelPrimOpsCore_backward`,
     `lowerKernelPrimOps_backward`, `KernelPrimLowerBridge`, concrete 3-field corollaries for
     Goldilocks / BN254 `Fr` / BLS12-381 `Fr`), and end-to-end `Claim.Accepted` /
     `KernelPrimCert` composition.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.KernelPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible isU64Val WorldHasFn
   evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_call_inv
   evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv evalExpr_let_bind_inv
   evalExpr_let_tuple2_inv)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedRep (u32Ty u64Ty Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_call_inv evalExprN_store_inv evalExprN_load_inv)
open IxCC.AiurBackend.Blake3Spec
  (evalExpr_var_eq selectArm_nil_inv selectArm_cons_inv)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel)
open IxCC.AiurBackend.CompressionIntrinsics
  (DataByteListSpec findDataByteListSpec AliasSpec checkAliasEntry LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld aliasEntry_sound_of_check)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF depth_characteristic_goldilocks depth_characteristic_bn254 depth_characteristic_bls12381
   natLimit_le_goldilocks natLimit_le_bn254 natLimit_le_bls12381
   val_natCast_lt_zmod vals_of_fields_zmod checkCompressionWorld_sound)
open IxCC.AiurBackend.FieldLowerProof
  (fieldCompatible64_bn254 fieldCompatible64_bls12381)
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsTy intValTy limbsVal CanonLimbs LRep RepLimbs RepLimbsC
   RepInt ValidUtf8Bytes utf8LastCodepoint
   lrep_mono repLimbs_mono repLimbsC_mono repU64_iff_isU64Val
   evalExprN_var_eq evalExprN_call0_inv evalExprN_call1_inv evalExprN_call2_inv
   evalExprN_match_inv evalExprN_match_lit_wild_inv
   kernelPrimModule checkKernelPrimWorld KernelPrimContracts)

open private dataByteListToStreamFnsOf streamToDataByteListFnsOf wrapBoolResult wrapLimbsToObjBN unwrapLimbsParam wrapLimbsResult unwrapStreamParam wrapStreamResult unwrapIntParam wrapIntResult limbsParamAdapters limbsResultAdapters streamParamAdapters streamResultAdapters intParamAdapters intResultAdapters KernelPrimLink.dedupFnsByName strObjSourceLayout from IxCCAiur.PrimLinkDefs

/-! ### Proved `EvalFn` Soundness of Limb-List Adapters (`DataLimbListRel`) -/

section LimbListAdapterSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Representation relation for a monomorphic `Prog::D<id>` limb list on heap `h`. -/
inductive DataLimbListRel (en nilCtor consCtor : String) (limbIsU64 : Bool) (h : Heap F) :
    List UInt64 → SourceValue F → Prop where
  | nil : DataLimbListRel en nilCtor consCtor limbIsU64 h [] (.construct en nilCtor [])
  | cons {l : UInt64} {ls : List UInt64} {vh : SourceValue F} {addr : Nat} {vt : SourceValue F}
      (hhead : if limbIsU64 then RepU64 h l vh else l.toNat < natLimit ∧ vh = .field (l.toNat : F))
      (atAddr : h[addr]? = some vt)
      (tail : DataLimbListRel en nilCtor consCtor limbIsU64 h ls vt) :
      DataLimbListRel en nilCtor consCtor limbIsU64 h (l :: ls)
        (.construct en consCtor [vh, .ptr (.enum en) addr])

omit [DecidableEq F] in
theorem DataLimbListRel.mono {en nilCtor consCtor : String} {limbIsU64 : Bool}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {ls : List UInt64} {v : SourceValue F},
      DataLimbListRel en nilCtor consCtor limbIsU64 h₁ ls v →
      DataLimbListRel en nilCtor consCtor limbIsU64 h₂ ls v
  | _, _, .nil => .nil
  | _, _, .cons hh hat htl =>
    .cons (by
      cases limbIsU64 with
      | true => exact (repU64_iff_isU64Val h₂ _ _).mpr ((repU64_iff_isU64Val h₁ _ _).mp hh)
      | false => exact hh) (ext.getElem?_eq hat) (DataLimbListRel.mono ext htl)

omit [DecidableEq F] in
theorem DataLimbListRel.type_eq {en nilCtor consCtor : String} {limbIsU64 : Bool}
    {h : Heap F} {ls : List UInt64} {v : SourceValue F}
    (hr : DataLimbListRel en nilCtor consCtor limbIsU64 h ls v) :
    v.type = .enum en := by
  cases hr <;> simp

private theorem hasDoubleColon_append_of_false {pfx s : String}
    (hp : hasDoubleColon pfx.toList = false) (hs : hasDoubleColon s.toList = false)
    (hlast : pfx.toList.getLast? ≠ some ':') :
    hasDoubleColon (pfx ++ s).toList = false := by
  rw [String.toList_append]
  have aux : ∀ (a b : List Char),
      hasDoubleColon a = false → hasDoubleColon b = false →
      a.getLast? ≠ some ':' → hasDoubleColon (a ++ b) = false := by
    intro a
    induction a with
    | nil => intro b _ hb _; exact hb
    | cons c1 rest ih =>
      intro b ha hb hlast'
      cases rest with
      | nil =>
        cases b with
        | nil => rw [List.append_nil]; exact ha
        | cons d1 btail =>
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast'
          simp only [List.cons_append, List.nil_append, hasDoubleColon, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Or.inl hlast', hb⟩
      | cons c2 rtail =>
        simp only [hasDoubleColon, Bool.or_eq_false_iff] at ha
        simp only [List.cons_append, hasDoubleColon, Bool.or_eq_false_iff]
        exact ⟨ha.1, ih b ha.2 hb (by rw [List.getLast?_cons_cons] at hlast'; exact hlast')⟩
  exact aux pfx.toList s.toList hp hs hlast

private theorem qualifyName_dataLimbListToKlimbs (d : DataLimbListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    qualifyName (dataLimbListToKlimbsName d) = qualified (dataLimbListToKlimbsName d) := by
  have hf : hasDoubleColon (dataLimbListToKlimbsName d).toList = false := by
    unfold dataLimbListToKlimbsName
    cases d.limbIsU64 <;>
      exact hasDoubleColon_append_of_false (by decide) hno (by decide)
  simp [qualifyName, hf]

private theorem qualifyName_klimbsToDataLimbList (d : DataLimbListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    qualifyName (klimbsToDataLimbListName d) = qualified (klimbsToDataLimbListName d) := by
  have hf : hasDoubleColon (klimbsToDataLimbListName d).toList = false := by
    unfold klimbsToDataLimbListName
    cases d.limbIsU64 <;>
      exact hasDoubleColon_append_of_false (by decide) hno (by decide)
  simp [qualifyName, hf]

private theorem qualifyName_eq_of_no_colon {s : String} (hno : hasDoubleColon s.toList = false) :
    qualifyName s = qualified s := by
  simp [qualifyName, hno]

private theorem eval_dataLimbListToKlimbs_N {world : World F} (fc : FieldCompatible F)
    (c : KernelPrimContracts world) (d : DataLimbListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (dataLimbListToKlimbsName d)) ["xs"]
      (qualifyExprF F (dataLimbListToKlimbsBody d))) :
    ∀ (depth : Nat) {ls : List UInt64} {v r : SourceValue F} {h h' : Heap F},
      DataLimbListRel (qualified d.enumName) d.nilCtor d.consCtor d.limbIsU64 h ls v →
      EvalFnN world depth (qualified (dataLimbListToKlimbsName d)) [v] h r h' →
      Heap.Extends h h' ∧ LRep h' ls r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro ls v r h h' hrel evN
    have hplain : isPlainExpr (qualifyExprF F (dataLimbListToKlimbsBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]
      exact isPlainExpr_dataLimbListToKlimbsBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hqEn := qualifyName_eq_of_no_colon hno
    have hqSelf := qualifyName_dataLimbListToKlimbs d hno
    have hqNil : qualifyName "KernelPrim::klimbs_nil" = "KernelPrim::klimbs_nil" := by
      simp [qualifyName, hasDoubleColon]
    have hqCons : qualifyName "KernelPrim::klimbs_cons" = "KernelPrim::klimbs_cons" := by
      simp [qualifyName, hasDoubleColon]
    have hqFF : qualifyName "UInt64::from_field" = "UInt64::from_field" := by
      simp [qualifyName, hasDoubleColon]
    simp only [dataLimbListToKlimbsBody, matchE, vE, callE, letE, qualifyExprF, qualifyExpr,
      qualifyPat, Lower.qualifyTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, Option.map_some, hqEn, hqSelf, hqNil, hqCons] at body
    cases body with
    | matchValue evScr hsel evArm =>
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
      have hCtorNm : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
        simp [constructorName, Generic.Ty.toCore, Instance.symbol]
      cases hrel with
      | nil =>
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨_, _, calNil⟩ := evalExprN_call0_inv evArm
          exact c.klimbs_nil _ _ _ calNil.toEvalFn
        · exfalso
          simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | @cons l rest vh addr vt hh hat htl =>
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso
          simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨vw, hmW, evW, k1⟩ := evalExprN_let_bind_inv evArm
            have hvw : RepU64 h l vw ∧ hmW = h := by
              cases h64 : d.limbIsU64 with
              | true =>
                simp only [h64, ↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map] at evW
                simp only [h64, ↓reduceIte] at hh
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evW
                exact ⟨hh, rfl⟩
              | false =>
                simp only [h64, Bool.false_eq_true, ↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map,
                  List.map, Option.map_some, hqFF] at evW
                simp only [h64, Bool.false_eq_true, ↓reduceIte] at hh
                obtain ⟨hlLim, rfl⟩ := hh
                obtain ⟨_, vhd', _, _, evhd', calFF⟩ := evalExprN_call1_inv evW
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd'
                obtain ⟨n, hn, heq, hu64, hHeq⟩ := c.u64.from_field _ _ _ _ calFF.toEvalFn
                have hnl : n = l.toNat :=
                  fc.natCast_inj56 hn hlLim (Value.field.inj heq).symm
                subst hnl
                exact ⟨(repU64_iff_isU64Val h l vw).mpr hu64, hHeq⟩
            obtain ⟨hRepW, rfl⟩ := hvw
            obtain ⟨_, vw', vtl', _, hmRec, _, evw', evtl', calCons⟩ := evalExprN_call2_inv k1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
            obtain ⟨d', vt', _, hlt, evt', calRec⟩ := evalExprN_call1_inv evtl'
            obtain ⟨vptr, evptr, hload⟩ := evalExprN_load_inv evt'
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evptr
            simp [loadValue, hat, htl.type_eq, bind, Except.bind, pure, Except.pure] at hload
            subst hload
            obtain ⟨ext1, hrec⟩ := ih d' hlt htl calRec
            have hRepW' : RepU64 hmRec l vw :=
              (repU64_iff_isU64Val hmRec l vw).mpr ((repU64_iff_isU64Val _ l vw).mp hRepW)
            obtain ⟨ext2, hcons⟩ := c.klimbs_cons l rest vw vtl' hmRec _ _ hRepW' hrec calCons.toEvalFn
            exact ⟨ext1.trans ext2, hcons⟩
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Proved `EvalFn` Soundness of `dataLimbListToKlimbsFn`**:
converts any well-formed `Prog::D<id>` limb list (`UInt64::U64` or `< 2^56` `Field` elements)
into a canonical `KernelPrim` `LRep` limb list with monotonic heap extension. -/
theorem eval_dataLimbListToKlimbs_sound {world : World F} (fc : FieldCompatible F)
    (c : KernelPrimContracts world) (d : DataLimbListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (dataLimbListToKlimbsName d)) ["xs"]
      (qualifyExprF F (dataLimbListToKlimbsBody d)))
    {ls : List UInt64} {v r : SourceValue F} {h h' : Heap F}
    (hrel : DataLimbListRel (qualified d.enumName) d.nilCtor d.consCtor d.limbIsU64 h ls v)
    (ev : EvalFn world (qualified (dataLimbListToKlimbsName d)) [v] h r h') :
    Heap.Extends h h' ∧ LRep h' ls r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_dataLimbListToKlimbs_N fc c d hno hfn depth hrel evN

private theorem eval_klimbsToDataLimbList_N {world : World F}
    (c : KernelPrimContracts world) (d : DataLimbListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (klimbsToDataLimbListName d)) ["xs"]
      (qualifyExprF F (klimbsToDataLimbListBody d))) :
    ∀ (depth : Nat) {ls : List UInt64} {p r : SourceValue F} {h h' : Heap F},
      LRep h ls p →
      EvalFnN world depth (qualified (klimbsToDataLimbListName d)) [p] h r h' →
      Heap.Extends h h' ∧
      DataLimbListRel (qualified d.enumName) d.nilCtor d.consCtor d.limbIsU64 h' ls r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro ls p r h h' hp evN
    have hplain : isPlainExpr (qualifyExprF F (klimbsToDataLimbListBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]
      exact isPlainExpr_klimbsToDataLimbListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hqEn := qualifyName_eq_of_no_colon hno
    have hqSelf := qualifyName_klimbsToDataLimbList d hno
    have hqStep : qualifyName "KernelPrim::klimbs_step" = "KernelPrim::klimbs_step" := by
      simp [qualifyName, hasDoubleColon]
    have hqTF : qualifyName "UInt64::to_field" = "UInt64::to_field" := by
      simp [qualifyName, hasDoubleColon]
    simp only [klimbsToDataLimbListBody, matchE, vE, callE, letE, qualifyExprF, qualifyExpr,
      qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, Option.map_some, hqEn, hqSelf, hqStep, Nat.cast_zero] at body
    cases body with
    | letValue evStep hmStep k1 =>
      rename_i inp _ binds
      obtain ⟨_, vp', _, _, evp', calStep⟩ := evalExprN_call1_inv evStep
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      obtain ⟨hStepHeap, hstep⟩ := c.klimbs_step ls p _ _ _ hp calStep.toEvalFn
      rcases hStepHeap.symm with rfl
      have hInst : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
        simp [instanceName, Instance.symbol]
      rcases hstep with ⟨rfl, wz, _, rfl⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, rfl⟩
      · simp [World.matchPattern, matchPatternWith, matchListWith] at hmStep
        subst hmStep
        obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨_, evNil⟩ | ⟨hne, _⟩
        · cases evNil with
          | construct ea =>
            cases ea
            rw [hInst]
            exact ⟨Heap.Extends.refl h, .nil⟩
        · exact absurd rfl hne
      · simp [World.matchPattern, matchPatternWith, matchListWith] at hmStep
        subst hmStep
        obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨h10, _⟩ | ⟨_, evCons⟩
        · exact absurd (Value.field.inj h10) one_ne_zero
        · obtain ⟨vh, hmH, evH, k2⟩ := evalExprN_let_bind_inv evCons
          have hvh : (if d.limbIsU64 then RepU64 h l vh else l.toNat < natLimit ∧ vh = .field (l.toNat : F)) ∧
              hmH = h := by
            cases h64 : d.limbIsU64 with
            | true =>
              simp only [h64, ↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map] at evH
              simp only [↓reduceIte]
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evH
              exact ⟨hvl, rfl⟩
            | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map,
                List.map, Option.map_some, hqTF] at evH
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, vhd', _, _, evhd', calTF⟩ := evalExprN_call1_inv evH
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd'
              obtain ⟨hlLim, rfl, hHeq⟩ :=
                c.u64.to_field l.toNat vl _ _ _ ((repU64_iff_isU64Val h l vl).mp hvl) calTF.toEvalFn
              exact ⟨⟨hlLim, rfl⟩, hHeq⟩
          obtain ⟨hHead, rfl⟩ := hvh
          cases k2 with
          | construct ea =>
            cases ea with | cons evOutH ea1 =>
            cases ea1 with | cons evStore ea2 =>
            cases ea2
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evOutH
            obtain ⟨vt, hmRec, evRec, rfl, rfl⟩ := evalExprN_store_inv evStore
            obtain ⟨d', vtl', _, hlt, evtl', calRec⟩ := evalExprN_call1_inv evRec
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
            obtain ⟨ext1, htlRel⟩ := ih d' hlt hvr calRec
            have hType : vt.type = .enum (qualified d.enumName) := htlRel.type_eq
            rw [hType, hInst]
            refine ⟨ext1.trans (Heap.Extends.snoc _ _),
              .cons (by
                cases h64 : d.limbIsU64 with
                | true =>
                  simp only [h64, ↓reduceIte] at hHead ⊢
                  exact (repU64_iff_isU64Val _ l vh).mpr ((repU64_iff_isU64Val _ l vh).mp hHead)
                | false =>
                  simp only [h64, Bool.false_eq_true, ↓reduceIte] at hHead ⊢
                  exact hHead)
                (by simp) (htlRel.mono (Heap.Extends.snoc _ _))⟩

/-- **Proved `EvalFn` Soundness of `klimbsToDataLimbListFn`**:
converts any `KernelPrim` `LRep` limb list into a well-formed `Prog::D<id>` limb list
(enforcing `< 2^56` per limb whenever `d.limbIsU64 = false`) with monotonic heap extension. -/
theorem eval_klimbsToDataLimbList_sound {world : World F}
    (c : KernelPrimContracts world) (d : DataLimbListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (klimbsToDataLimbListName d)) ["xs"]
      (qualifyExprF F (klimbsToDataLimbListBody d)))
    {ls : List UInt64} {p r : SourceValue F} {h h' : Heap F}
    (hp : LRep h ls p)
    (ev : EvalFn world (qualified (klimbsToDataLimbListName d)) [p] h r h') :
    Heap.Extends h h' ∧
    DataLimbListRel (qualified d.enumName) d.nilCtor d.consCtor d.limbIsU64 h' ls r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_klimbsToDataLimbList_N c d hno hfn depth hp evN

end LimbListAdapterSoundness

/-! ### Plainness Preservation Proofs (`Lower.isPlainExpr = true`, Zero `sorry`) -/

private theorem isPlainList_vars (ns : List String) :
    isPlainList (ns.map vE) = true := by
  induction ns with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

private theorem isPlainList_paramVars (ps : List (String × Lower.Ty)) :
    isPlainList (ps.map fun p => vE p.1) = true := by
  induction ps with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

private theorem isPlainList_ofFieldVars (ns : List String) :
    isPlainList (ns.map fun nm => callE "KernelPrim::klimbs_of_field" [vE nm]) = true := by
  induction ns with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.map, isPlainList, Bool.and_eq_true]
    exact ⟨rfl, ih⟩

theorem kernelPrimOpExpr_plain {op : KernelPrimOp} {xs : List Expr} {e : Expr}
    (h : kernelPrimOpExpr op xs = some e) (hxs : isPlainList xs = true) :
    isPlainExpr e = true := by
  unfold kernelPrimOpExpr at h
  split at h
  · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
  · cases h

theorem kernelPrimScalarNatBody_plain {op : KernelPrimOp} {ps : List String} {e : Expr}
    (h : kernelPrimScalarNatBody op ps = some e) :
    isPlainExpr e = true := by
  unfold kernelPrimScalarNatBody at h
  split at h
  · split at h
    · injection h with h; subst h
      exact isPlainList_ofFieldVars ps
    · injection h with h; subst h
      show (isPlainList (ps.map fun nm => callE "KernelPrim::klimbs_of_field" [vE nm]) && true) = true
      rw [isPlainList_ofFieldVars]; rfl
  · cases h

private theorem wrapBoolResult_plain {enums : List Aiur.Generic.EnumDecl} {ty : Lower.Ty}
    {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapBoolResult enums ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapBoolResult at h
  split at h
  · injection h with h; subst h; exact hraw
  · split at h
    · injection h with h; subst h; simp [Lower.natE, Lower.mk, isPlainExpr, isPlainList, hraw]
    · cases hf : findBoolEnumDesc enums ty with
      | none => simp [hf] at h
      | some bd =>
        simp only [hf, Option.some.injEq] at h; subst h
        simp [matchE, isPlainExpr, isPlainArms, isPlainList, hraw]

private theorem wrapLimbsToObjBN_plain {raw : Expr} (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapLimbsToObjBN raw) = true := by
  simp [wrapLimbsToObjBN, letE, matchE, callE, vE, litE, Lower.natE, Lower.mk,
    isPlainExpr, isPlainArms, isPlainList, hraw]

private theorem unwrapLimbsParam_plain {enums : List Aiur.Generic.EnumDecl}
    {p : String × Lower.Ty} {e : Expr} {w : Expr → Expr}
    (h : unwrapLimbsParam enums p = some (e, w)) :
    isPlainExpr e = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true := by
  unfold unwrapLimbsParam at h
  repeat any_goals split at h
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by simp [matchE, callE, vE, isPlainExpr, isPlainArms, isPlainList], fun _ hb => hb⟩
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, fun body hb => by simp [isPlainExpr, vE, hb]⟩
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · cases h

private theorem wrapLimbsResult_plain {enums : List Aiur.Generic.EnumDecl} {ty : Lower.Ty}
    {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapLimbsResult enums ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapLimbsResult at h
  repeat any_goals split at h
  · injection h with h; subst h; exact hraw
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · injection h with h; subst h; exact wrapLimbsToObjBN_plain hraw
  · injection h with h; subst h; simp [Lower.natE, Lower.mk, callE, isPlainExpr, isPlainList, hraw]
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · cases h

private theorem unwrapStreamParam_plain {enums : List Aiur.Generic.EnumDecl}
    {p : String × Lower.Ty} {e : Expr}
    (h : unwrapStreamParam enums p = some e) :
    isPlainExpr e = true := by
  unfold unwrapStreamParam at h
  repeat any_goals split at h
  · injection h with h; subst h; rfl
  · injection h with h; subst h; rfl
  · cases h

private theorem wrapStreamResult_plain {enums : List Aiur.Generic.EnumDecl} {ty : Lower.Ty}
    {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapStreamResult enums ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapStreamResult at h
  repeat any_goals split at h
  · injection h with h; subst h; exact hraw
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · cases h

private theorem unwrapIntParam_plain {enums : List Aiur.Generic.EnumDecl}
    {p : String × Lower.Ty} {e : Expr} {w : Expr → Expr}
    (h : unwrapIntParam enums p = some (e, w)) :
    isPlainExpr e = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true := by
  unfold unwrapIntParam at h
  split at h
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · cases hpd : findProd2Desc enums p.2 with
    | none => simp [hpd] at h
    | some pd =>
      simp only [hpd] at h
      cases hfst : (pd.fstTy == .field) with
      | true =>
        simp only [hfst, ↓reduceIte] at h
        cases hmE : unwrapLimbsParam enums ("_kp_im_" ++ p.1, pd.sndTy) with
        | none => simp [hmE] at h
        | some mw =>
          rcases mw with ⟨mE, wrapM⟩
          simp only [hmE, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hmPlain, hwrapM⟩ := unwrapLimbsParam_plain hmE
          exact ⟨by simp [isPlainExpr, isPlainList, vE, hmPlain],
            fun body hb => by cases pd.boxed <;> simp [isPlainExpr, vE, hwrapM body hb]⟩
      | false =>
        simp only [hfst, Bool.false_eq_true, ↓reduceIte] at h
        cases hb : findBoolEnumDesc enums pd.fstTy with
        | none => simp [hb] at h
        | some bd =>
          simp only [hb] at h
          cases hmE : unwrapLimbsParam enums ("_kp_im_" ++ p.1, pd.sndTy) with
          | none => simp [hmE] at h
          | some mw =>
            rcases mw with ⟨mE, wrapM⟩
            simp only [hmE, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hmPlain, hwrapM⟩ := unwrapLimbsParam_plain hmE
            exact ⟨by simp [isPlainExpr, isPlainList, isPlainArms, matchE, vE, litE, hmPlain],
              fun body hb' => by cases pd.boxed <;> simp [isPlainExpr, vE, hwrapM body hb']⟩

private theorem wrapIntResult_plain {enums : List Aiur.Generic.EnumDecl} {ty : Lower.Ty}
    {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapIntResult enums ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapIntResult at h
  split at h
  · injection h with h; subst h; exact hraw
  · cases hpd : findProd2Desc enums ty with
    | none => simp [hpd] at h
    | some pd =>
      simp only [hpd] at h
      cases hs : wrapBoolResult enums pd.fstTy (vE "_kp_rs") with
      | none => simp [hs] at h
      | some sOut =>
        cases hm : wrapLimbsResult enums pd.sndTy (vE "_kp_rm") with
        | none => simp [hs, hm] at h
        | some mOut =>
          simp only [hs, hm, Option.some.injEq] at h; subst h
          cases pd.boxed <;>
            simp [isPlainExpr, isPlainList, hraw, wrapBoolResult_plain rfl hs,
              wrapLimbsResult_plain rfl hm]

private theorem kernelPrimAdaptedBody_plain {enums : List Aiur.Generic.EnumDecl}
    {op : KernelPrimOp} {params : List (String × Lower.Ty)} {resultTy : Lower.Ty} {e : Expr}
    (h : kernelPrimAdaptedBody enums op params resultTy = some e) :
    isPlainExpr e = true := by
  cases op with
  | natSucc | natPred =>
    rcases params with _ | ⟨pa, _ | _⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases ha : unwrapLimbsParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        simp only [ha] at h
        rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
        obtain ⟨haP, hwA⟩ := unwrapLimbsParam_plain ha
        exact hwA _ (wrapLimbsResult_plain (by simp [callE, isPlainExpr, isPlainList, haP]) hr)
    · cases h
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natLand | natLor | natXor | natShl | natShr | bitvecToNat =>
    rcases params with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapLimbsParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        cases hb : unwrapLimbsParam enums pb with
        | none => simp [ha, hb] at h
        | some bw =>
          rcases bw with ⟨bE, wB⟩
          simp only [ha, hb] at h
          rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
          obtain ⟨haP, hwA⟩ := unwrapLimbsParam_plain ha
          obtain ⟨hbP, hwB⟩ := unwrapLimbsParam_plain hb
          exact hwA _ (hwB _ (wrapLimbsResult_plain (by simp [callE, isPlainExpr, isPlainList, haP, hbP]) hr))
    · cases h
  | natBeq | natBle | natBlt =>
    rcases params with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapLimbsParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        cases hb : unwrapLimbsParam enums pb with
        | none => simp [ha, hb] at h
        | some bw =>
          rcases bw with ⟨bE, wB⟩
          simp only [ha, hb] at h
          rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
          obtain ⟨haP, hwA⟩ := unwrapLimbsParam_plain ha
          obtain ⟨hbP, hwB⟩ := unwrapLimbsParam_plain hb
          exact hwA _ (hwB _ (wrapBoolResult_plain (by simp [callE, isPlainExpr, isPlainList, haP, hbP]) hr))
    · cases h
  | natDivMod =>
    rcases params with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapLimbsParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        cases hb : unwrapLimbsParam enums pb with
        | none => simp [ha, hb] at h
        | some bw =>
          rcases bw with ⟨bE, wB⟩
          simp only [ha, hb] at h
          obtain ⟨haP, hwA⟩ := unwrapLimbsParam_plain ha
          obtain ⟨hbP, hwB⟩ := unwrapLimbsParam_plain hb
          split at h
          · next tq tr =>
            cases hq : wrapLimbsResult enums tq (vE "_kp_q") with
            | none => simp [hq] at h
            | some qOut =>
              cases hr : wrapLimbsResult enums tr (vE "_kp_r") with
              | none => simp [hq, hr] at h
              | some rOut =>
                simp only [hq, hr, Option.some.injEq] at h; subst h
                exact hwA _ (hwB _ (by
                  simp [callE, isPlainExpr, isPlainList, haP, hbP,
                    wrapLimbsResult_plain rfl hq, wrapLimbsResult_plain rfl hr]))
          · cases hpd : findProd2Desc enums resultTy with
            | none => simp [hpd] at h
            | some pd =>
              simp only [hpd] at h
              cases hq : wrapLimbsResult enums pd.fstTy (vE "_kp_q") with
              | none => simp [hq] at h
              | some qOut =>
                cases hr : wrapLimbsResult enums pd.sndTy (vE "_kp_r") with
                | none => simp [hq, hr] at h
                | some rOut =>
                  simp only [hq, hr, Option.some.injEq] at h; subst h
                  exact hwA _ (hwB _ (by
                    cases pd.boxed <;>
                      simp [callE, isPlainExpr, isPlainList, haP, hbP,
                        wrapLimbsResult_plain rfl hq, wrapLimbsResult_plain rfl hr]))
    · cases h
  | bitvecUlt =>
    rcases params with _ | ⟨pw, _ | ⟨pl, _ | ⟨pr, _ | _⟩⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases h
    · cases hw : unwrapLimbsParam enums pw with
      | none => simp [hw] at h
      | some ww =>
        rcases ww with ⟨wE, wW⟩
        cases hl : unwrapLimbsParam enums pl with
        | none => simp [hw, hl] at h
        | some lw =>
          rcases lw with ⟨lE, wL⟩
          cases hr' : unwrapLimbsParam enums pr with
          | none => simp [hw, hl, hr'] at h
          | some rw' =>
            rcases rw' with ⟨rE, wR⟩
            simp only [hw, hl, hr'] at h
            rcases Option.map_eq_some_iff.mp h with ⟨out, ho, rfl⟩
            obtain ⟨hwP, hWW⟩ := unwrapLimbsParam_plain hw
            obtain ⟨hlP, hWL⟩ := unwrapLimbsParam_plain hl
            obtain ⟨hrP, hWR⟩ := unwrapLimbsParam_plain hr'
            exact hWW _ (hWL _ (hWR _ (wrapBoolResult_plain
              (by simp [callE, isPlainExpr, isPlainList, hwP, hlP, hrP]) ho)))
    · cases h
  | intNeg =>
    rcases params with _ | ⟨pa, _ | _⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases ha : unwrapIntParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        simp only [ha] at h
        rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
        obtain ⟨haP, hwA⟩ := unwrapIntParam_plain ha
        exact hwA _ (wrapIntResult_plain (by simp [callE, isPlainExpr, isPlainList, haP]) hr)
    · cases h
  | intNatAbs =>
    rcases params with _ | ⟨pa, _ | _⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases ha : unwrapIntParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        simp only [ha] at h
        rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
        obtain ⟨haP, hwA⟩ := unwrapIntParam_plain ha
        exact hwA _ (wrapLimbsResult_plain (by simp [callE, isPlainExpr, isPlainList, haP]) hr)
    · cases h
  | intAdd | intSub | intMul | intEdiv | intEmod =>
    rcases params with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapIntParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        cases hb : unwrapIntParam enums pb with
        | none => simp [ha, hb] at h
        | some bw =>
          rcases bw with ⟨bE, wB⟩
          simp only [ha, hb] at h
          rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
          obtain ⟨haP, hwA⟩ := unwrapIntParam_plain ha
          obtain ⟨hbP, hwB⟩ := unwrapIntParam_plain hb
          exact hwA _ (hwB _ (wrapIntResult_plain (by simp [callE, isPlainExpr, isPlainList, haP, hbP]) hr))
    · cases h
  | intBdiv | intBmod | intPow =>
    rcases params with _ | ⟨pa, _ | ⟨pm, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapIntParam enums pa with
      | none => simp [ha] at h
      | some aw =>
        rcases aw with ⟨aE, wA⟩
        cases hm : unwrapLimbsParam enums pm with
        | none => simp [ha, hm] at h
        | some mw =>
          rcases mw with ⟨mE, wM⟩
          simp only [ha, hm] at h
          rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
          obtain ⟨haP, hwA⟩ := unwrapIntParam_plain ha
          obtain ⟨hmP, hwM⟩ := unwrapLimbsParam_plain hm
          exact hwA _ (hwM _ (wrapIntResult_plain (by simp [callE, isPlainExpr, isPlainList, haP, hmP]) hr))
    · cases h
  | strEq =>
    rcases params with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapStreamParam enums pa with
      | none => simp [ha] at h
      | some aE =>
        cases hb : unwrapStreamParam enums pb with
        | none => simp [ha, hb] at h
        | some bE =>
          simp only [ha, hb] at h
          exact wrapBoolResult_plain (by simp [callE, isPlainExpr, isPlainList,
            unwrapStreamParam_plain ha, unwrapStreamParam_plain hb]) h
    · cases h
  | strAppend =>
    rcases params with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ha : unwrapStreamParam enums pa with
      | none => simp [ha] at h
      | some aE =>
        cases hb : unwrapStreamParam enums pb with
        | none => simp [ha, hb] at h
        | some bE =>
          simp only [ha, hb] at h
          exact wrapStreamResult_plain (by simp [callE, isPlainExpr, isPlainList,
            unwrapStreamParam_plain ha, unwrapStreamParam_plain hb]) h
    · cases h
  | strByteSize | strLastChar =>
    rcases params with _ | ⟨pa, _ | _⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases ha : unwrapStreamParam enums pa with
      | none => simp [ha] at h
      | some aE =>
        simp only [ha] at h
        split at h
        · injection h with h; subst h
          simp [callE, isPlainExpr, isPlainList, unwrapStreamParam_plain ha]
        · split at h
          · injection h with h; subst h
            simp [callE, isPlainExpr, isPlainList, unwrapStreamParam_plain ha]
          · split at h
            · injection h with h; subst h
              simp [callE, isPlainExpr, isPlainList, unwrapStreamParam_plain ha]
            · split at h
              · injection h with h; subst h
                simp [callE, isPlainExpr, isPlainList, unwrapStreamParam_plain ha]
              · split at h
                · injection h with h; subst h
                  simp [Lower.natE, Lower.mk, callE, isPlainExpr, isPlainList, unwrapStreamParam_plain ha]
                · cases h
    · cases h
  | strUtf8Valid =>
    rcases params with _ | ⟨pa, _ | _⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases ha : unwrapStreamParam enums pa with
      | none => simp [ha] at h
      | some aE =>
        simp only [ha] at h
        split at h
        · injection h with h; subst h
          simp [callE, isPlainExpr, isPlainList, unwrapStreamParam_plain ha]
        · cases h
    · cases h
  | strUtf8Encode =>
    rcases params with _ | ⟨⟨cp, cpTy⟩, _ | ⟨pt, _ | _⟩⟩ <;> simp only [kernelPrimAdaptedBody] at h
    · cases h
    · cases h
    · cases ht : unwrapStreamParam enums pt with
      | none => simp [ht] at h
      | some tE =>
        simp only [ht] at h
        split at h
        · exact wrapStreamResult_plain (by simp [callE, vE, isPlainExpr, isPlainList,
            unwrapStreamParam_plain ht]) h
        · split at h
          · exact wrapStreamResult_plain (by simp [callE, vE, isPlainExpr, isPlainList,
              unwrapStreamParam_plain ht]) h
          · split at h
            · exact wrapStreamResult_plain (by simp [callE, vE, isPlainExpr, isPlainList,
                unwrapStreamParam_plain ht]) h
            · split at h
              · exact wrapStreamResult_plain (by simp [callE, vE, isPlainExpr, isPlainList,
                  unwrapStreamParam_plain ht]) h
              · split at h
                · split at h
                  · exact wrapStreamResult_plain (by
                      simp [matchE, callE, vE, isPlainExpr, isPlainArms, isPlainList,
                        unwrapStreamParam_plain ht]) h
                  · rcases Option.map_eq_some_iff.mp h with ⟨out, hr, rfl⟩
                    have ho := wrapStreamResult_plain (by simp [callE, vE, isPlainExpr, isPlainList,
                      unwrapStreamParam_plain ht]) hr
                    simp [isPlainExpr, vE, ho]
                · cases h
    · cases h

/-- Every function body produced by `kernelPrimOpBody` is strictly plain (`isPlainExpr = true`). -/
theorem kernelPrimOpBody_plain {op : KernelPrimOp} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {enums : List Aiur.Generic.EnumDecl} {e : Expr}
    (h : kernelPrimOpBody op params resultTy enums = some e) :
    isPlainExpr e = true := by
  unfold kernelPrimOpBody at h
  split at h
  · injection h with h; subst h
    simp [callE, isPlainExpr, isPlainList_paramVars]
  · split at h
    · exact kernelPrimScalarNatBody_plain h
    · split at h
      · exact kernelPrimAdaptedBody_plain h
      · cases h

theorem isPlainExpr_lowerKernelPrimCall (bindings : List KernelPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) {xs' : List Expr}
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerKernelPrimCall bindings inlineOps nm targs xs') = true := by
  unfold lowerKernelPrimCall
  split
  · cases bindings.find? (·.fnName == nm) with
    | none => simp [isPlainExpr, hxs]
    | some b =>
      dsimp only
      split
      · simp [isPlainExpr, hxs]
      · cases he : kernelPrimOpExpr b.op xs' with
        | none => simp only [Option.getD_none, isPlainExpr, hxs]
        | some e => exact kernelPrimOpExpr_plain he hxs
  · simp [isPlainExpr, hxs]

mutual

/-- `lowerKernelPrimExpr` preserves `Lower.isPlainExpr = true` on every expression. -/
theorem lowerKernelPrimExpr_plain (bindings : List KernelPrimBinding) (inlineOps : Bool) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerKernelPrimExpr bindings inlineOps e) = true
  | .call nm targs xs, h =>
    isPlainExpr_lowerKernelPrimCall bindings inlineOps nm targs
      (lowerKernelPrimExprList_plain bindings inlineOps xs h)
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    lowerKernelPrimExprList_plain bindings inlineOps xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    lowerKernelPrimExpr_plain bindings inlineOps x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerKernelPrimExpr, isPlainExpr,
      lowerKernelPrimExpr_plain bindings inlineOps x h.1,
      lowerKernelPrimExpr_plain bindings inlineOps y h.2,
      Bool.and_self]
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerKernelPrimExpr, isPlainExpr,
      lowerKernelPrimExpr_plain bindings inlineOps s h.1,
      lowerKernelPrimArms_plain bindings inlineOps arms h.2,
      Bool.and_self]
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerKernelPrimExprList_plain (bindings : List KernelPrimBinding) (inlineOps : Bool) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerKernelPrimExprList bindings inlineOps xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    simp only [lowerKernelPrimExprList, isPlainList,
      lowerKernelPrimExpr_plain bindings inlineOps x h.1,
      lowerKernelPrimExprList_plain bindings inlineOps xs h.2,
      Bool.and_self]

theorem lowerKernelPrimArms_plain (bindings : List KernelPrimBinding) (inlineOps : Bool) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerKernelPrimArms bindings inlineOps arms) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    simp only [lowerKernelPrimArms, isPlainArms,
      lowerKernelPrimExpr_plain bindings inlineOps b h.1,
      lowerKernelPrimArms_plain bindings inlineOps rest h.2,
      Bool.and_self]

end

private theorem mem_dedupFnsByName {seen : List String} :
    ∀ {xs : List Fn} {f : Fn}, f ∈ KernelPrimLink.dedupFnsByName seen xs → f ∈ xs
  | [], _, h => by simp [KernelPrimLink.dedupFnsByName] at h
  | g :: rest, f, h => by
    unfold KernelPrimLink.dedupFnsByName at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupFnsByName h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupFnsByName hrest)

private theorem limbsParamAdapters_plain (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    ∀ g ∈ limbsParamAdapters enums ty, isPlainExpr g.body = true := by
  intro g hg
  unfold limbsParamAdapters at hg
  cases hf : findDataLimbListDesc enums ty with
  | none => simp [hf] at hg
  | some d =>
    simp only [hf, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact isPlainExpr_dataLimbListToKlimbsBody d

private theorem limbsResultAdapters_plain (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    ∀ g ∈ limbsResultAdapters enums ty, isPlainExpr g.body = true := by
  intro g hg
  unfold limbsResultAdapters at hg
  cases hf : findDataLimbListDesc enums ty with
  | none => simp [hf] at hg
  | some d =>
    simp only [hf, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact isPlainExpr_klimbsToDataLimbListBody d

private theorem streamParamAdapters_plain (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    ∀ g ∈ streamParamAdapters enums ty, isPlainExpr g.body = true := by
  intro g hg
  unfold streamParamAdapters at hg
  cases hf : findDataByteListSpec enums ty with
  | none => simp [hf] at hg
  | some s =>
    simp only [hf] at hg
    rcases s with ⟨d, hObj, tObj⟩
    cases tObj with
    | true =>
      simp only [dataByteListToStreamFnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact WitnessIO.isPlainExpr_objSpineToStreamBody d
      · exact WitnessIO.isPlainExpr_tailObjByteListToStreamBody d hObj
    | false =>
      cases hObj with
      | true =>
        simp only [dataByteListToStreamFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        subst hg; exact WitnessIO.isPlainExpr_objByteListToStreamBody d
      | false =>
        simp only [dataByteListToStreamFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        subst hg; exact WitnessIO.isPlainExpr_dataByteListToStreamBody d

private theorem streamResultAdapters_plain (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    ∀ g ∈ streamResultAdapters enums ty, isPlainExpr g.body = true := by
  intro g hg
  unfold streamResultAdapters at hg
  cases hf : findDataByteListSpec enums ty with
  | none => simp [hf] at hg
  | some s =>
    simp only [hf] at hg
    rcases s with ⟨d, hObj, tObj⟩
    cases tObj with
    | true =>
      simp only [streamToDataByteListFnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact WitnessIO.isPlainExpr_streamToObjSpineBody d
      · exact WitnessIO.isPlainExpr_streamToTailObjByteListBody d hObj
    | false =>
      cases hObj with
      | true =>
        simp only [streamToDataByteListFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        subst hg; exact WitnessIO.isPlainExpr_streamToObjByteListBody d
      | false =>
        simp only [streamToDataByteListFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        subst hg; exact WitnessIO.isPlainExpr_streamToDataByteListBody d

private theorem intParamAdapters_plain (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    ∀ g ∈ intParamAdapters enums ty, isPlainExpr g.body = true := by
  intro g hg
  unfold intParamAdapters at hg
  cases hf : findProd2Desc enums ty with
  | none => simp [hf] at hg
  | some pd => simp only [hf] at hg; exact limbsParamAdapters_plain enums pd.sndTy g hg

private theorem intResultAdapters_plain (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    ∀ g ∈ intResultAdapters enums ty, isPlainExpr g.body = true := by
  intro g hg
  unfold intResultAdapters at hg
  cases hf : findProd2Desc enums ty with
  | none => simp [hf] at hg
  | some pd => simp only [hf] at hg; exact limbsResultAdapters_plain enums pd.sndTy g hg

private theorem adaptersForKernelPrimFn_plain (enums : List Aiur.Generic.EnumDecl)
    (b : KernelPrimBinding) (f : Fn) :
    ∀ g ∈ adaptersForKernelPrimFn enums b f, isPlainExpr g.body = true := by
  have hnil : ∀ g ∈ ([] : List Fn), isPlainExpr g.body = true := fun _ h => nomatch h
  have hL : ∀ {xs ys : List Fn},
      (∀ g ∈ xs, isPlainExpr g.body = true) → (∀ g ∈ ys, isPlainExpr g.body = true) →
      ∀ g ∈ xs ++ ys, isPlainExpr g.body = true := fun hx hy g hg =>
    (List.mem_append.mp hg).elim (hx g) (hy g)
  unfold adaptersForKernelPrimFn
  repeat any_goals split
  all_goals first
    | exact hnil
    | exact streamParamAdapters_plain _ _
    | exact hL (limbsParamAdapters_plain _ _) (limbsResultAdapters_plain _ _)
    | exact hL (hL (limbsParamAdapters_plain _ _) (limbsParamAdapters_plain _ _)) (limbsResultAdapters_plain _ _)
    | exact hL (limbsParamAdapters_plain _ _) (limbsParamAdapters_plain _ _)
    | exact hL (hL (limbsParamAdapters_plain _ _) (limbsParamAdapters_plain _ _))
        (hL (limbsResultAdapters_plain _ _) (limbsResultAdapters_plain _ _))
    | exact hL (hL (limbsParamAdapters_plain _ _) (limbsParamAdapters_plain _ _)) hnil
    | exact hL (hL (limbsParamAdapters_plain _ _) (limbsParamAdapters_plain _ _)) (limbsParamAdapters_plain _ _)
    | exact hL (intParamAdapters_plain _ _) (intResultAdapters_plain _ _)
    | exact hL (intParamAdapters_plain _ _) (limbsResultAdapters_plain _ _)
    | exact hL (hL (intParamAdapters_plain _ _) (intParamAdapters_plain _ _)) (intResultAdapters_plain _ _)
    | exact hL (hL (intParamAdapters_plain _ _) (limbsParamAdapters_plain _ _)) (intResultAdapters_plain _ _)
    | exact hL (streamParamAdapters_plain _ _) (streamParamAdapters_plain _ _)
    | exact hL (hL (streamParamAdapters_plain _ _) (streamParamAdapters_plain _ _)) (streamResultAdapters_plain _ _)
    | exact hL (streamParamAdapters_plain _ _) (streamResultAdapters_plain _ _)

/-- `lowerKernelPrimFn` preserves `Lower.isPlainExpr = true`. -/
theorem lowerKernelPrimFn_plain (bindings : List KernelPrimBinding) (inlineOps : Bool) {f : Fn}
    (enums : List Aiur.Generic.EnumDecl := [])
    (hf : isPlainExpr f.body = true) :
    isPlainExpr (lowerKernelPrimFn bindings inlineOps f enums).body = true := by
  unfold lowerKernelPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerKernelPrimExpr_plain bindings inlineOps f.body hf
  | some b =>
    dsimp only
    cases htp : f.typeParams.isEmpty with
    | true =>
      simp only
      cases hbody : kernelPrimOpBody b.op f.params f.result enums with
      | some body' => exact kernelPrimOpBody_plain hbody
      | none => exact lowerKernelPrimExpr_plain bindings inlineOps f.body hf
    | false => exact lowerKernelPrimExpr_plain bindings inlineOps f.body hf

/-- `lowerKernelPrimOps` (including optional `pruneUnreachable`) preserves
`Lower.isPlainExpr = true` on every surviving function body. -/
theorem lowerKernelPrimOps_plain (cfg : KernelPrimConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerKernelPrimOps cfg fns, isPlainExpr f.body = true := by
  have hcore : ∀ f ∈ lowerKernelPrimOpsCore cfg fns, isPlainExpr f.body = true := by
    intro f hf
    unfold lowerKernelPrimOpsCore at hf
    dsimp only at hf
    split at hf
    · exact hfns f hf
    · rcases List.mem_append.mp hf with hmap | hadapt
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
        exact lowerKernelPrimFn_plain _ _ _ (hfns g hg)
      · have hraw := mem_dedupFnsByName hadapt
        obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
        cases hfind : (activeKernelPrimBindings cfg).find? (·.fnName == g.name) with
        | none => simp [hfind] at hmem
        | some b =>
          simp only [hfind] at hmem
          exact adaptersForKernelPrimFn_plain cfg.enums b g f hmem
  unfold lowerKernelPrimOps
  split
  · intro f hf
    unfold pruneUnreachable at hf
    exact hcore f (List.mem_filter.mp hf).1
  · exact hcore

private theorem flatMap_eq_nil_of {α β : Type} {f : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = []) → xs.flatMap f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_eq_nil_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- With `enums = []`, no adapter functions are demanded. -/
theorem demandedKernelPrimAdapters_nil (active : List KernelPrimBinding) (fns : List Fn) :
    demandedKernelPrimAdapters [] active fns = [] := by
  unfold demandedKernelPrimAdapters
  dsimp only
  rw [flatMap_eq_nil_of fun f _ => by
    cases active.find? (·.fnName == f.name) with
    | none => rfl
    | some b => simp [adaptersForKernelPrimFn]]
  rfl

/-- When `cfg.enums = []`, `lowerKernelPrimOpsCore` appends no adapters and maps
`lowerKernelPrimFn` with default `enums := []`. -/
theorem lowerKernelPrimOpsCore_nil_enums {cfg : KernelPrimConfig} (h : cfg.enums = [])
    (fns : List Fn) :
    lowerKernelPrimOpsCore cfg fns =
      let active := activeKernelPrimBindings cfg
      if active.isEmpty then fns
      else fns.map (fun f => lowerKernelPrimFn active cfg.inlineOps f) := by
  unfold lowerKernelPrimOpsCore
  simp only [h, demandedKernelPrimAdapters_nil, List.append_nil]

/-! ## Section 5: Certified Per-Op & Whole-Program Backward Soundness -/

section PerOpSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Canonical mathematical specification of every `KernelPrimOp` on its canonical Formal Aiur
arguments `args`, input heap `h`, output value `r`, and output heap `h'`. -/
def KernelPrimOpSpec (F : Type) [Field F] [DecidableEq F] :
    KernelPrimOp → Heap F → Heap F → List (SourceValue F) → SourceValue F → Prop
  | .natSucc, h, h', args, r =>
    ∀ a pa, args = [pa] → RepLimbs h a pa → Heap.Extends h h' ∧ RepLimbs h' (a + 1) r
  | .natPred, h, h', args, r =>
    ∀ a pa, args = [pa] → RepLimbs h a pa → Heap.Extends h h' ∧ RepLimbsC h' (a - 1) r
  | .natAdd, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (a + b) r
  | .natSub, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbsC h' (a - b) r
  | .natMul, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (a * b) r
  | .natDiv, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbsC h' (a / b) r
  | .natMod, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbsC h' (a % b) r
  | .natDivMod, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
        RepLimbsC h' (a / b) vq ∧ RepLimbsC h' (a % b) vr
  | .natPow, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (a ^ b) r
  | .natGcd, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.gcd a b) r
  | .natBeq, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ r = .field (if a = b then 1 else 0)
  | .natBle, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ r = .field (if a ≤ b then 1 else 0)
  | .natBlt, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ r = .field (if a < b then 1 else 0)
  | .natLand, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.land a b) r
  | .natLor, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.lor a b) r
  | .natXor, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.xor a b) r
  | .natShl, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.shiftLeft a b) r
  | .natShr, h, h', args, r =>
    ∀ a b pa pb, args = [pa, pb] → RepLimbs h a pa → RepLimbs h b pb →
      Heap.Extends h h' ∧ RepLimbsC h' (Nat.shiftRight a b) r
  | .intNeg, h, h', args, r =>
    ∀ za va, args = [va] → RepInt h za va → Heap.Extends h h' ∧ RepInt h' (-za) r
  | .intNatAbs, h, h', args, r =>
    ∀ za va, args = [va] → RepInt h za va → Heap.Extends h h' ∧ RepLimbsC h' za.natAbs r
  | .intAdd, h, h', args, r =>
    ∀ za zb va vb, args = [va, vb] → RepInt h za va → RepInt h zb vb →
      Heap.Extends h h' ∧ RepInt h' (za + zb) r
  | .intSub, h, h', args, r =>
    ∀ za zb va vb, args = [va, vb] → RepInt h za va → RepInt h zb vb →
      Heap.Extends h h' ∧ RepInt h' (za - zb) r
  | .intMul, h, h', args, r =>
    ∀ za zb va vb, args = [va, vb] → RepInt h za va → RepInt h zb vb →
      Heap.Extends h h' ∧ RepInt h' (za * zb) r
  | .intEdiv, h, h', args, r =>
    ∀ za zb va vb, args = [va, vb] → RepInt h za va → RepInt h zb vb →
      Heap.Extends h h' ∧ RepInt h' (za.ediv zb) r
  | .intEmod, h, h', args, r =>
    ∀ za zb va vb, args = [va, vb] → RepInt h za va → RepInt h zb vb →
      Heap.Extends h h' ∧ RepInt h' (za.emod zb) r
  | .intBdiv, h, h', args, r =>
    ∀ za nm va pm, args = [va, pm] → RepInt h za va → RepLimbs h nm pm →
      Heap.Extends h h' ∧ RepInt h' (za.bdiv nm) r
  | .intBmod, h, h', args, r =>
    ∀ za nm va pm, args = [va, pm] → RepInt h za va → RepLimbs h nm pm →
      Heap.Extends h h' ∧ RepInt h' (za.bmod nm) r
  | .intPow, h, h', args, r =>
    ∀ za ne va pe, args = [va, pe] → RepInt h za va → RepLimbs h ne pe →
      Heap.Extends h h' ∧ RepInt h' (za ^ ne) r
  | .bitvecToNat, h, h', args, r =>
    ∀ nw nn pw pn, args = [pw, pn] → RepLimbs h nw pw → RepLimbs h nn pn →
      Heap.Extends h h' ∧ RepLimbsC h' (nn % 2 ^ nw) r
  | .bitvecUlt, h, h', args, r =>
    ∀ nw nl nr pw pl pr, args = [pw, pl, pr] →
      RepLimbs h nw pw → RepLimbs h nl pl → RepLimbs h nr pr →
      Heap.Extends h h' ∧ r = .field (if nl % 2 ^ nw < nr % 2 ^ nw then 1 else 0)
  | .strEq, h, h', args, r =>
    ∀ sa sb pa pb, args = [pa, pb] → ByteStreamRel h sa pa → ByteStreamRel h sb pb →
      r = .field (if sa = sb then 1 else 0) ∧ h' = h
  | .strAppend, h, h', args, r =>
    ∀ sa sb pa pb, args = [pa, pb] → ByteStreamRel h sa pa → ByteStreamRel h sb pb →
      Heap.Extends h h' ∧ ByteStreamRel h' (sa ++ sb) r
  | .strByteSize, h, h', args, r =>
    ∀ sa pa, args = [pa] → ByteStreamRel h sa pa → r = .field (sa.length : F) ∧ h' = h
  | .strUtf8Valid, h, h', args, r =>
    ∀ bs p, args = [p] → ByteStreamRel h bs p → r = .tuple [] ∧ h' = h ∧ ValidUtf8Bytes bs
  | .strUtf8Encode, h, h', args, r =>
    ∀ (ch : Char) bs ptail, args = [.field (ch.toNat : F), ptail] → ByteStreamRel h bs ptail →
      Heap.Extends h h' ∧ ByteStreamRel h' (String.utf8EncodeChar ch ++ bs) r
  | .strLastChar, h, h', args, r =>
    ∀ bs p, args = [p] → ByteStreamRel h bs p →
      h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
        r = .field (utf8LastCodepoint cs : F)

/-- **Unified Per-Op Operational Soundness**: under `KernelPrimContracts world`, any `EvalFn`
derivation of `op.qualifiedCall` satisfies `KernelPrimOpSpec F op` (and extends the heap). -/
theorem evalFn_kernelPrimOp_sound {world : World F}
    (c : KernelPrimContracts world) {op : KernelPrimOp}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world op.qualifiedCall args h r h') :
    Heap.Extends h h' ∧ KernelPrimOpSpec F op h h' args r := by
  refine ⟨ev.heap_extends, ?_⟩
  cases op with
  | natSucc => rintro a pa rfl ha; exact c.nat_succ a pa h r h' ha ev
  | natPred => rintro a pa rfl ha; exact c.nat_pred a pa h r h' ha ev
  | natAdd => rintro a b pa pb rfl ha hb; exact c.nat_add a b pa pb h r h' ha hb ev
  | natSub => rintro a b pa pb rfl ha hb; exact c.nat_sub a b pa pb h r h' ha hb ev
  | natMul => rintro a b pa pb rfl ha hb; exact c.nat_mul a b pa pb h r h' ha hb ev
  | natDiv => rintro a b pa pb rfl ha hb; exact c.nat_div a b pa pb h r h' ha hb ev
  | natMod => rintro a b pa pb rfl ha hb; exact c.nat_mod a b pa pb h r h' ha hb ev
  | natDivMod => rintro a b pa pb rfl ha hb; exact c.nat_div_mod a b pa pb h r h' ha hb ev
  | natPow => rintro a b pa pb rfl ha hb; exact c.nat_pow a b pa pb h r h' ha hb ev
  | natGcd => rintro a b pa pb rfl ha hb; exact c.nat_gcd a b pa pb h r h' ha hb ev
  | natBeq => rintro a b pa pb rfl ha hb; exact c.nat_beq a b pa pb h r h' ha hb ev
  | natBle => rintro a b pa pb rfl ha hb; exact c.nat_ble a b pa pb h r h' ha hb ev
  | natBlt => rintro a b pa pb rfl ha hb; exact c.nat_blt a b pa pb h r h' ha hb ev
  | natLand => rintro a b pa pb rfl ha hb; exact c.nat_land a b pa pb h r h' ha hb ev
  | natLor => rintro a b pa pb rfl ha hb; exact c.nat_lor a b pa pb h r h' ha hb ev
  | natXor => rintro a b pa pb rfl ha hb; exact c.nat_xor a b pa pb h r h' ha hb ev
  | natShl => rintro a b pa pb rfl ha hb; exact c.nat_shl a b pa pb h r h' ha hb ev
  | natShr => rintro a b pa pb rfl ha hb; exact c.nat_shr a b pa pb h r h' ha hb ev
  | intNeg => rintro za va rfl ha; exact c.int_neg za va h r h' ha ev
  | intNatAbs => rintro za va rfl ha; exact c.int_nat_abs za va h r h' ha ev
  | intAdd => rintro za zb va vb rfl ha hb; exact c.int_add za zb va vb h r h' ha hb ev
  | intSub => rintro za zb va vb rfl ha hb; exact c.int_sub za zb va vb h r h' ha hb ev
  | intMul => rintro za zb va vb rfl ha hb; exact c.int_mul za zb va vb h r h' ha hb ev
  | intEdiv => rintro za zb va vb rfl ha hb; exact c.int_ediv za zb va vb h r h' ha hb ev
  | intEmod => rintro za zb va vb rfl ha hb; exact c.int_emod za zb va vb h r h' ha hb ev
  | intBdiv => rintro za nm va pm rfl ha hm; exact c.int_bdiv za nm va pm h r h' ha hm ev
  | intBmod => rintro za nm va pm rfl ha hm; exact c.int_bmod za nm va pm h r h' ha hm ev
  | intPow => rintro za ne va pe rfl ha he; exact c.int_pow za ne va pe h r h' ha he ev
  | bitvecToNat => rintro nw nn pw pn rfl hw hn; exact c.bitvec_to_nat nw nn pw pn h r h' hw hn ev
  | bitvecUlt =>
    rintro nw nl nr pw pl pr rfl hw hl hr; exact c.bitvec_ult nw nl nr pw pl pr h r h' hw hl hr ev
  | strEq => rintro sa sb pa pb rfl ha hb; exact c.str_eq sa sb pa pb h r h' ha hb ev
  | strAppend => rintro sa sb pa pb rfl ha hb; exact c.str_append sa sb pa pb h r h' ha hb ev
  | strByteSize => rintro sa pa rfl ha; exact c.str_byte_size sa pa h r h' ha ev
  | strUtf8Valid => rintro bs p rfl hbs; exact c.str_utf8_valid bs p h r h' hbs ev
  | strUtf8Encode => rintro ch bs pt rfl hpt; exact c.str_utf8_encode ch bs pt h r h' hpt ev
  | strLastChar => rintro bs p rfl hbs; exact c.str_last_char bs p h r h' hbs ev

/-- Per-op call-site inversion for `kernelPrimOpExpr`. -/
theorem evalExpr_kernelPrimOpExpr_inv {world : World F} {locals : Environment F Nat}
    {op : KernelPrimOp} {xs : List Expr} {e : Expr}
    (hop : kernelPrimOpExpr op xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ vs hm,
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
      vs.length = op.arity ∧
      EvalFn world op.qualifiedCall vs hm r h' := by
  unfold kernelPrimOpExpr at hop
  split at hop
  · next hlen =>
    injection hop with he; subst he
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_kernelPrimOp, map_qualifyExprF] at ev
    obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
    have hvsLen : vs.length = xs.length := by
      have hL : ∀ (es : List (Aiur.Generic.Expr F)) {h1 h2 : Heap F} {vals : List (SourceValue F)},
          EvalArgs world [] locals es h1 vals h2 → vals.length = es.length := by
        intro es
        induction es with
        | nil => intro _ _ _ ea; cases ea; rfl
        | cons _ _ ih => intro _ _ _ ea; cases ea with | cons _ tl => simp [ih tl]
      have h1 := hL _ eva
      rw [List.length_map] at h1
      exact h1
    exact ⟨vs, hm, eva, hvsLen.trans (beq_iff_eq.mp hlen), hcal⟩
  · cases hop

private theorem find_zip_nodup_mem {α β : Type} [DecidableEq α]
    {ks : List α} {vs : List β} (hnodup : ks.Nodup) (hlen : ks.length = vs.length)
    {k : α} {v : β} (hmem : (k, v) ∈ ks.zip vs) :
    (ks.zip vs).find? (·.1 == k) = some (k, v) := by
  induction ks generalizing vs with
  | nil => simp at hmem
  | cons a ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · injection hhead with hka hvb; subst hka; subst hvb; simp
      · have hkMem : k ∈ ks := (List.of_mem_zip htail).1
        have hne : a ≠ k := fun heq => hnodup.1 (heq ▸ hkMem)
        have hbeq : (a == k) = false := beq_false_of_ne hne
        simp only [List.zip_cons_cons, List.find?_cons, hbeq]
        exact ih hnodup.2 hlen htail

private theorem evalArgs_paramVars_inv {world : World F} {locals : Environment F Nat}
    {ks : List String} {vs : List (SourceValue F)}
    (hlook : ∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v))
    (hlen : ks.length = vs.length) {h : Heap F} :
    ∀ {vals : List (SourceValue F)} {h' : Heap F},
      EvalArgs world [] locals ((ks.map vE).map (qualifyExprF F)) h vals h' →
      vals = vs ∧ h' = h := by
  induction ks generalizing vs h with
  | nil =>
    cases vs with
    | nil => intro vals h' ev; cases ev; exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      intro vals h' ev
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      cases ev with
      | cons evHd evTl =>
        have hkv : locals.find? (·.1 == k) = some (k, v) :=
          hlook k v (by simp)
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hkv evHd
        have htl : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
          fun k' v' hm => hlook k' v' (by simp [hm])
        obtain ⟨rfl, rfl⟩ := ih htl hlen evTl
        exact ⟨rfl, rfl⟩

private theorem one_lt_natLimit : 1 < natLimit := by unfold natLimit; omega
private theorem zero_lt_natLimit : 0 < natLimit := by unfold natLimit; omega

/-- **Per-Op Soundness for Scalar `Field` (`< 2^56`) `Nat` Adapter Bodies**:
for all 16 scalar `Nat` ops (`natSucc`, `natPred`, `natAdd`, `natSub`, `natMul`, `natDiv`,
`natMod`, `natPow`, `natGcd`, `natBeq`, `natBle`, `natLand`, `natLor`, `natXor`, `natShl`,
`natShr`), any `EvalExpr` derivation of `kernelPrimScalarNatBody op paramNames` under
`KernelPrimContracts` enforces `< 2^56` on every input and output and returns the exact Lean
`Nat` value `op.evalScalarNat ns`. -/
theorem evalExpr_kernelPrimScalarNatBody_inv {world : World F}
    (c : KernelPrimContracts world) {op : KernelPrimOp}
    {paramNames : List String} {args : List (SourceValue F)} {body : Expr}
    (hnd : paramNames.Nodup)
    (hlen : args.length = paramNames.length)
    (hbody : kernelPrimScalarNatBody op paramNames = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] (paramNames.zip args) (qualifyExprF F body) h r h') :
    ∃ ns res,
      ns.length = op.arity ∧
      (∀ n ∈ ns, n < natLimit) ∧
      op.evalScalarNat ns = some res ∧
      res < natLimit ∧
      args = ns.map (fun (n : Nat) => .field (n : F)) ∧
      r = .field (res : F) ∧
      Heap.Extends h h' := by
  have hqOfF : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := by
    simp [qualifyName, hasDoubleColon]
  have hqToF : qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" := by
    simp [qualifyName, hasDoubleColon]
  unfold kernelPrimScalarNatBody at hbody
  split at hbody
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨hsc, hpLen⟩ := hcond
    -- Helper for unary scalar Nat ops (`natSucc`, `natPred`)
    have hunary : ∀ (pa : String) (va : SourceValue F),
        paramNames = [pa] → args = [va] → op.isScalarBoolNatOp = false →
        body = callE "KernelPrim::klimbs_to_field"
          [callE op.qualifiedCall [callE "KernelPrim::klimbs_of_field" [vE pa]]] →
        ∃ a hm1 hm2 paL vres,
          a < natLimit ∧ va = .field (a : F) ∧
          Heap.Extends h hm1 ∧ RepLimbsC hm1 a paL ∧
          EvalFn world op.qualifiedCall [paL] hm1 vres hm2 ∧
          EvalFn world "KernelPrim::klimbs_to_field" [vres] hm2 r h' := by
      intro pa va hpn harg _ hbEq
      subst hpn harg hbEq
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, Option.map_some, hqOfF, hqToF, qualifyName_kernelPrimOp] at ev
      obtain ⟨vres, hm2, evOp, calToF⟩ := evalExpr_call1_inv ev
      obtain ⟨paL, hm1, evOfF, calOp⟩ := evalExpr_call1_inv evOp
      obtain ⟨va', _, eva', calOfF⟩ := evalExpr_call1_inv evOfF
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
      obtain ⟨ext1, a, ha, rfl, hrepA⟩ := c.klimbs_of_field _ _ _ _ calOfF
      exact ⟨a, hm1, hm2, paL, vres, ha, rfl, ext1, hrepA, calOp, calToF⟩
    -- Helper for binary scalar Nat ops returning `Nat`
    have hbinaryNat : ∀ (pa pb : String) (va vb : SourceValue F),
        pa ≠ pb → paramNames = [pa, pb] → args = [va, vb] → op.isScalarBoolNatOp = false →
        body = callE "KernelPrim::klimbs_to_field"
          [callE op.qualifiedCall
            [callE "KernelPrim::klimbs_of_field" [vE pa],
             callE "KernelPrim::klimbs_of_field" [vE pb]]] →
        ∃ a b hm1 hm2 hm3 paL pbL vres,
          a < natLimit ∧ b < natLimit ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
          Heap.Extends h hm1 ∧ Heap.Extends hm1 hm2 ∧
          RepLimbsC hm1 a paL ∧ RepLimbsC hm2 b pbL ∧
          EvalFn world op.qualifiedCall [paL, pbL] hm2 vres hm3 ∧
          EvalFn world "KernelPrim::klimbs_to_field" [vres] hm3 r h' := by
      intro pa pb va vb hne hpn harg _ hbEq
      subst hpn harg hbEq
      have hneB : (pa == pb) = false := beq_false_of_ne hne
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, Option.map_some, hqOfF, hqToF, qualifyName_kernelPrimOp] at ev
      obtain ⟨vres, hm3, evOp, calToF⟩ := evalExpr_call1_inv ev
      obtain ⟨paL, pbL, hm1, hm2, evOfA, evOfB, calOp⟩ := evalExpr_call2_inv evOp
      obtain ⟨va', _, eva', calOfA⟩ := evalExpr_call1_inv evOfA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
      obtain ⟨ext1, a, ha, rfl, hrepA⟩ := c.klimbs_of_field _ _ _ _ calOfA
      obtain ⟨vb', _, evb', calOfB⟩ := evalExpr_call1_inv evOfB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [hneB]; rfl) evb'
      obtain ⟨ext2, b, hb, rfl, hrepB⟩ := c.klimbs_of_field _ _ _ _ calOfB
      exact ⟨a, b, _, hm2, hm3, paL, pbL, vres, ha, hb, rfl, rfl,
        ext1, ext2, hrepA, hrepB, calOp, calToF⟩
    -- Helper for binary scalar Bool-returning Nat ops (`natBeq`, `natBle`)
    have hbinaryBool : ∀ (pa pb : String) (va vb : SourceValue F),
        pa ≠ pb → paramNames = [pa, pb] → args = [va, vb] → op.isScalarBoolNatOp = true →
        body = callE op.qualifiedCall
          [callE "KernelPrim::klimbs_of_field" [vE pa],
           callE "KernelPrim::klimbs_of_field" [vE pb]] →
        ∃ a b hm1 hm2 paL pbL,
          a < natLimit ∧ b < natLimit ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
          Heap.Extends h hm1 ∧ Heap.Extends hm1 hm2 ∧
          RepLimbsC hm1 a paL ∧ RepLimbsC hm2 b pbL ∧
          EvalFn world op.qualifiedCall [paL, pbL] hm2 r h' := by
      intro pa pb va vb hne hpn harg _ hbEq
      subst hpn harg hbEq
      have hneB : (pa == pb) = false := beq_false_of_ne hne
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, Option.map_some, hqOfF, qualifyName_kernelPrimOp] at ev
      obtain ⟨paL, pbL, hm1, hm2, evOfA, evOfB, calOp⟩ := evalExpr_call2_inv ev
      obtain ⟨va', _, eva', calOfA⟩ := evalExpr_call1_inv evOfA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
      obtain ⟨ext1, a, ha, rfl, hrepA⟩ := c.klimbs_of_field _ _ _ _ calOfA
      obtain ⟨vb', _, evb', calOfB⟩ := evalExpr_call1_inv evOfB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [hneB]; rfl) evb'
      obtain ⟨ext2, b, hb, rfl, hrepB⟩ := c.klimbs_of_field _ _ _ _ calOfB
      exact ⟨a, b, _, hm2, paL, pbL, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp⟩
    cases op with
    | natDivMod | intNeg | intNatAbs | intAdd | intSub | intMul | intEdiv | intEmod
    | intBdiv | intBmod | intPow | bitvecToNat | bitvecUlt
    | strEq | strAppend | strByteSize | strUtf8Valid | strUtf8Encode | strLastChar =>
      simp [KernelPrimOp.isScalarNatOp] at hsc
    | natSucc =>
      rcases paramNames with _ | ⟨pa, _ | _⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | _⟩ <;> simp at hlen
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, _, _, _, _, ha, rfl, ext1, hrepA, calOp, calToF⟩ :=
        hunary pa va rfl rfl rfl hbody.symm
      obtain ⟨ext2, hres⟩ := c.nat_succ a _ _ _ _ hrepA.toRepLimbs calOp
      obtain ⟨ext3, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a], a + 1, rfl, by simp [ha], rfl, hlim, rfl, rfl, (ext1.trans ext2).trans ext3⟩
    | natPred =>
      rcases paramNames with _ | ⟨pa, _ | _⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | _⟩ <;> simp at hlen
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, _, _, _, _, ha, rfl, ext1, hrepA, calOp, calToF⟩ :=
        hunary pa va rfl rfl rfl hbody.symm
      obtain ⟨ext2, hres⟩ := c.nat_pred a _ _ _ _ hrepA.toRepLimbs calOp
      obtain ⟨ext3, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres.toRepLimbs calToF
      exact ⟨[a], a - 1, rfl, by simp [ha], rfl, hlim, rfl, rfl, (ext1.trans ext2).trans ext3⟩
    | natAdd =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_add a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], a + b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natSub =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_sub a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres.toRepLimbs calToF
      exact ⟨[a, b], a - b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natMul =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_mul a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], a * b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natDiv =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_div a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres.toRepLimbs calToF
      exact ⟨[a, b], a / b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natMod =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_mod a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres.toRepLimbs calToF
      exact ⟨[a, b], a % b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natPow =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_pow a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], a ^ b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natGcd =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_gcd a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], Nat.gcd a b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natBeq =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, ↓reduceIte, List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp⟩ :=
        hbinaryBool pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hr⟩ := c.nat_beq a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      refine ⟨[a, b], if a = b then 1 else 0, rfl, by simp [ha, hb], rfl,
        by split_ifs <;> first | exact one_lt_natLimit | exact zero_lt_natLimit, rfl, ?_,
        (ext1.trans ext2).trans ext3⟩
      rw [hr]; split_ifs <;> simp
    | natBle =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, ↓reduceIte, List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp⟩ :=
        hbinaryBool pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hr⟩ := c.nat_ble a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      refine ⟨[a, b], if a ≤ b then 1 else 0, rfl, by simp [ha, hb], rfl,
        by split_ifs <;> first | exact one_lt_natLimit | exact zero_lt_natLimit, rfl, ?_,
        (ext1.trans ext2).trans ext3⟩
      rw [hr]; split_ifs <;> simp
    | natBlt =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, ↓reduceIte, List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp⟩ :=
        hbinaryBool pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hr⟩ := c.nat_blt a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      refine ⟨[a, b], if a < b then 1 else 0, rfl, by simp [ha, hb], rfl,
        by split_ifs <;> first | exact one_lt_natLimit | exact zero_lt_natLimit, rfl, ?_,
        (ext1.trans ext2).trans ext3⟩
      rw [hr]; split_ifs <;> simp
    | natLand =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_land a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], Nat.land a b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natLor =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_lor a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], Nat.lor a b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natXor =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_xor a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], Nat.xor a b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natShl =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_shl a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres calToF
      exact ⟨[a, b], Nat.shiftLeft a b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
    | natShr =>
      rcases paramNames with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩ <;> simp [KernelPrimOp.arity] at hpLen
      rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      have hne : pa ≠ pb := by simp at hnd; exact hnd
      simp only [KernelPrimOp.isScalarBoolNatOp, Bool.false_eq_true, ↓reduceIte,
        List.map, Option.some.injEq] at hbody
      obtain ⟨a, b, _, _, _, _, _, _, ha, hb, rfl, rfl, ext1, ext2, hrepA, hrepB, calOp, calToF⟩ :=
        hbinaryNat pa pb va vb hne rfl rfl rfl hbody.symm
      obtain ⟨ext3, hres⟩ := c.nat_shr a b _ _ _ _ _ (repLimbs_mono ext2 hrepA.toRepLimbs) hrepB.toRepLimbs calOp
      obtain ⟨ext4, hlim, rfl⟩ := c.klimbs_to_field _ _ _ _ _ hres.toRepLimbs calToF
      exact ⟨[a, b], Nat.shiftRight a b, rfl, by simp [ha, hb], rfl, hlim, rfl, rfl,
        ((ext1.trans ext2).trans ext3).trans ext4⟩
  · cases hbody

end PerOpSoundness

/-! ### Whole-Program Backward Simulation for `lowerKernelPrimOps` (`KernelPrimIntrinsicWorld`) -/

section WholeProgramBackward

variable {F : Type} [Field F] [DecidableEq F]

/-- Reference-world semantic specification of a `KernelPrimBinding` `b` in `wOrig`:
* `noColon`: `b.fnName` is a local `Prog` function name (unqualified).
* `canonical`: any `EvalFn` of `b.op.qualifiedCall` (which satisfies `KernelPrimOpSpec` under
  `KernelPrimContracts`) refines `Prog::<b.fnName>` on the same arguments and heaps.
* `scalarNat`: whenever `b.op.isScalarNatOp = true`, any `< 2^56` scalar `Nat` evaluation
  matching `b.op.evalScalarNat` with monotonic heap extension refines `Prog::<b.fnName>`. -/
structure KernelPrimBindingSpec (wOrig : World F) (b : KernelPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical :
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = b.op.arity →
      EvalFn wOrig b.op.qualifiedCall args h r h' →
      KernelPrimOpSpec F b.op h h' args r →
      EvalFn wOrig (qualified b.fnName) args h r h'
  scalarNat :
    b.op.isScalarNatOp = true →
    ∀ (ns : List Nat) (res : Nat) (h h' : Heap F),
      ns.length = b.op.arity →
      (∀ n ∈ ns, n < natLimit) →
      b.op.evalScalarNat ns = some res →
      res < natLimit →
      Heap.Extends h h' →
      EvalFn wOrig (qualified b.fnName) (ns.map fun (n : Nat) => .field (n : F)) h (.field (res : F)) h'

/-- Demand-gated contract world for `lowerKernelPrimOps`:
requires `KernelPrimContracts wOrig` only when `active` is non-empty, together with
`KernelPrimBindingSpec` for every active binding. -/
structure KernelPrimIntrinsicWorld (wOrig : World F) (active : List KernelPrimBinding) : Prop where
  contracts : active ≠ [] → KernelPrimContracts wOrig
  bindings_ok : ∀ b ∈ active, KernelPrimBindingSpec wOrig b

private theorem evalArgs_lift_forall2 {wOrig : World F} {locals : Environment F Nat} :
    ∀ {xs xs' : List Expr}
      (_hrel : List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h') xs xs')
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs wOrig [] locals (xs'.map (qualifyExprF F)) h vs h' →
      EvalArgs wOrig [] locals (xs.map (qualifyExprF F)) h vs h'
  | [], [], .nil, _, _, _, ev => by cases ev; exact .nil
  | _ :: _, _ :: _, .cons hhd htl, _, _, _, ev => by
    cases ev with
    | cons evhd evtl => exact .cons (hhd _ _ _ evhd) (evalArgs_lift_forall2 htl evtl)

private theorem selectArm_lift_backward {wOrig : World F} {h : Heap F}
    {v : SourceValue F} :
    ∀ {arms arms' : List (Pat × Expr)}
      (_hrel : List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2) arms arms')
      {bs : Environment F Nat} {body' : Aiur.Generic.Expr F},
      SourceSemantics.selectArm wOrig [] h v
        (arms'.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (bs, body')) →
      ∃ body : Aiur.Generic.Expr F,
        SourceSemantics.selectArm wOrig [] h v
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bs, body)) ∧
        ∀ loc h1 h2 r,
          EvalExpr wOrig [] loc body' h1 r h2 →
          EvalExpr wOrig [] loc body h1 r h2
  | [], [], .nil, _, _, hsel => by simp [SourceSemantics.selectArm] at hsel
  | (p1, b1) :: tl, (p2, b2) :: tl', .cons hhd htl, bs, body', hsel => by
    obtain ⟨rfl, hb⟩ := hhd
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : wOrig.matchPattern [] h (qualifyPatF F p1) v with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      rw [hm] at hsel
      cases o with
      | some binds =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨qualifyExprF F b1, rfl, fun loc h1 h2 r ev => hb loc h1 h2 r ev⟩
      | none => exact selectArm_lift_backward htl hsel

private theorem evalExpr_lowerKernelPrimCall_backward {wOrig : World F}
    {bindings : List KernelPrimBinding} {inlineOps : Bool}
    (hspec : KernelPrimIntrinsicWorld wOrig bindings)
    {locals : Environment F Nat} {nm : String} {targs : Option (List Lower.Ty)}
    {xs xs' : List Expr}
    (hrel : List.Forall₂ (fun x x' =>
      ∀ h h' r,
        EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
        EvalExpr wOrig [] locals (qualifyExprF F x) h r h') xs xs')
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] locals
      (qualifyExprF F (lowerKernelPrimCall bindings inlineOps nm targs xs')) h r h') :
    EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
  have hfallback :
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs')) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
    intro evc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at evc ⊢
    cases evc with
    | call ea ef => exact .call (evalArgs_lift_forall2 hrel ea) ef
  unfold lowerKernelPrimCall at ev
  by_cases hcond : (inlineOps && targs == some []) = true
  · simp only [hcond, ↓reduceIte] at ev
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨_, rfl⟩ := hcond
    cases hfind : bindings.find? (·.fnName == nm) with
    | none => rw [hfind] at ev; exact hfallback ev
    | some b =>
      rw [hfind] at ev
      have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
      have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
      have hbNm : b.fnName = nm := by
        have := List.find?_some hfind
        simpa [beq_iff_eq] using this
      have hbSpec := hspec.bindings_ok b hbMem
      have hqn : qualifyName nm = qualified b.fnName := by
        rw [← hbNm]; exact qualifyName_eq_of_no_colon hbSpec.noColon
      have hInst : instanceName [] (qualified b.fnName) (some []) = qualified b.fnName := by
        simp [instanceName, Instance.symbol]
      cases hinl : b.canInline with
      | false =>
        simp only [hinl, Bool.not_false, ↓reduceIte] at ev
        exact hfallback ev
      | true =>
        simp only [hinl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
        cases he : kernelPrimOpExpr b.op xs' with
        | none => rw [he] at ev; exact hfallback ev
        | some e =>
          rw [he] at ev
          obtain ⟨vs, hm, eva', hlen, hcal⟩ := evalExpr_kernelPrimOpExpr_inv he ev
          have eva := evalArgs_lift_forall2 hrel eva'
          have ⟨_, hopSpec⟩ := evalFn_kernelPrimOp_sound (hspec.contracts hneNil) hcal
          have hfn := hbSpec.canonical vs hm h' r hlen hcal hopSpec
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
            Option.map_some, List.map_nil]
          exact .call eva (by rwa [hInst])
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev
    exact hfallback ev

mutual

/-- **Core Expression Backward Simulation for `lowerKernelPrimExpr`**. -/
theorem evalExpr_lowerKernelPrimExpr_backward {wOrig : World F}
    {bindings : List KernelPrimBinding} {inlineOps : Bool}
    (hspec : KernelPrimIntrinsicWorld wOrig bindings) :
    ∀ (e : Expr) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExpr wOrig [] locals
        (qualifyExprF F (lowerKernelPrimExpr bindings inlineOps e)) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F e) h r h'
  | .call nm targs xs, locals, h, h', r, ev =>
    evalExpr_lowerKernelPrimCall_backward hspec
      (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals) ev
  | .tuple xs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple ea =>
      exact .tuple (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals) ea)
  | .array xs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | array ea =>
      exact .array (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals) ea)
  | .construct ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | construct ea =>
      exact .construct (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals) ea)
  | .constructAs ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | constructAs ea =>
      exact .constructAs (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals) ea)
  | .record ty fs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | record ea =>
      exact .record (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec fs locals) ea)
  | .update ty fs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | update ea hu =>
      exact .update (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec fs locals) ea) hu
  | .builtin op xs, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin ea ha =>
      exact .builtin (evalArgs_lift_forall2 (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals) ea) ha
  | .repeat x n, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» evx => exact .«repeat» (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx)
  | .index x i, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index evx hp => exact .index (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .slice x a b, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice evx hs => exact .slice (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) hs
  | .member x f, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | member evx hm => exact .member (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) hm
  | .project x i, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project evx hp => exact .project (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .store x, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store evx => exact .store (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx)
  | .load x, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load evx hl => exact .load (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) hl
  | .hint ty x ch, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint evx ht => exact .hint (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) ht
  | .neg x, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg evx ho => exact .neg (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) ho
  | .binary op x y, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evl evr ho =>
      exact .binary (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evl)
        (evalExpr_lowerKernelPrimExpr_backward hspec y locals _ _ _ evr) ho
  | .letValue pat x b, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evx hm evb =>
      exact .letValue (evalExpr_lowerKernelPrimExpr_backward hspec x locals _ _ _ evx) hm
        (evalExpr_lowerKernelPrimExpr_backward hspec b _ _ _ _ evb)
  | .matchValue s arms, locals, h, h', r, ev => by
    simp only [lowerKernelPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyArmsF] at ev ⊢
    cases ev with
    | matchValue evs hsel evbr =>
      obtain ⟨body, hsel', hbr⟩ :=
        selectArm_lift_backward (evalExpr_lowerKernelPrimArms_forall2 hspec arms) hsel
      exact .matchValue (evalExpr_lowerKernelPrimExpr_backward hspec s locals _ _ _ evs)
        hsel' (hbr _ _ _ _ evbr)
  | .literal _, _, _, _, _, ev => ev
  | .var _, _, _, _, _, ev => ev
  | .global _ _, _, _, _, _, ev => ev
  | .control _ _, _, _, _, _, ev => ev

theorem evalExpr_lowerKernelPrimExprList_forall2 {wOrig : World F}
    {bindings : List KernelPrimBinding} {inlineOps : Bool}
    (hspec : KernelPrimIntrinsicWorld wOrig bindings) :
    ∀ (xs : List Expr) (locals : Environment F Nat),
      List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h')
        xs (lowerKernelPrimExprList bindings inlineOps xs)
  | [], _ => .nil
  | x :: xs, locals =>
    .cons (fun h h' r ev => evalExpr_lowerKernelPrimExpr_backward hspec x locals h h' r ev)
      (evalExpr_lowerKernelPrimExprList_forall2 hspec xs locals)

theorem evalExpr_lowerKernelPrimArms_forall2 {wOrig : World F}
    {bindings : List KernelPrimBinding} {inlineOps : Bool}
    (hspec : KernelPrimIntrinsicWorld wOrig bindings) :
    ∀ (arms : List (Pat × Expr)),
      List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2)
        arms (lowerKernelPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest =>
    .cons ⟨rfl, fun bs h1 h2 r ev => evalExpr_lowerKernelPrimExpr_backward hspec b bs h1 h2 r ev⟩
      (evalExpr_lowerKernelPrimArms_forall2 hspec rest)

end

/-- Function-level backward simulation for `lowerKernelPrimFn` (covering BOTH canonical
`KernelPrim` ABI and scalar `Field` `< 2^56` `Nat` ABI). -/
theorem evalExpr_lowerKernelPrimFn_backward {wOrig : World F}
    {bindings : List KernelPrimBinding} {inlineOps : Bool}
    (hspec : KernelPrimIntrinsicWorld wOrig bindings)
    {f : Fn}
    (hOrigHas : WorldHasFn wOrig (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (hOrigPlain : isPlainExpr f.body = true)
    (hnd : (f.params.map Prod.fst).Nodup)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
      (qualifyExprF F (lowerKernelPrimFn bindings inlineOps f).body) h r h') :
    EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
  have hplainQ : isPlainExpr (qualifyExprF F f.body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact hOrigPlain
  unfold lowerKernelPrimFn at ev
  cases hfind : bindings.find? (·.fnName == f.name) with
  | none =>
    rw [hfind] at ev
    exact evalExpr_lowerKernelPrimExpr_backward hspec f.body _ h h' r ev
  | some b =>
    rw [hfind] at ev
    dsimp only at ev
    by_cases htp : f.typeParams.isEmpty = true
    · simp only [htp, ↓reduceIte] at ev
      cases hbody : kernelPrimOpBody b.op f.params f.result [] with
      | none =>
        rw [hbody] at ev
        exact evalExpr_lowerKernelPrimExpr_backward hspec f.body _ h h' r ev
      | some body' =>
        rw [hbody] at ev
        have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
        have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
        have hbNm : b.fnName = f.name := by
          have := List.find?_some hfind
          simpa [beq_iff_eq] using this
        have hbSpec := hspec.bindings_ok b hbMem
        unfold kernelPrimOpBody at hbody
        split at hbody
        · next hcanon =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcanon
          injection hbody with hEq; subst hEq
          have hlenMap : (f.params.map Prod.fst).length = args.length := by simp [hlen]
          have hlook : ∀ k v, (k, v) ∈ (f.params.map Prod.fst).zip args →
              ((f.params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
            fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
          simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            qualifyName_kernelPrimOp, map_qualifyExprF] at ev
          obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
          have hmapEq : (f.params.map fun p => vE p.1) = (f.params.map Prod.fst).map vE := by
            rw [List.map_map]; rfl
          rw [hmapEq] at eva
          obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
          have har : vals.length = b.op.arity := by
            have hpLen : f.params.length = b.op.arity := by
              have := congrArg List.length hcanon.1
              simp only [List.length_map, KernelPrimOp.canonicalParamTys_length] at this
              exact this
            exact hlen.trans hpLen
          have ⟨_, hopSpec⟩ := evalFn_kernelPrimOp_sound (hspec.contracts hneNil) hcal
          have hfnOrig : EvalFn wOrig (qualified f.name) vals hm r h' := by
            rw [← hbNm]; exact hbSpec.canonical vals hm h' r har hcal hopSpec
          exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
        · split at hbody
          · next hscCond =>
            simp only [Bool.and_eq_true] at hscCond
            have hscOp : b.op.isScalarNatOp = true := hscCond.1.1.1
            obtain ⟨ns, res, hnsLen, hnsLim, hev, hresLim, rfl, rfl, hext⟩ :=
              evalExpr_kernelPrimScalarNatBody_inv (hspec.contracts hneNil) hnd
                (by rw [List.length_map]; exact hlen) hbody ev
            have hfnOrig : EvalFn wOrig (qualified f.name)
                (ns.map fun (n : Nat) => .field (n : F)) h (.field (res : F)) h' := by
              rw [← hbNm]
              exact hbSpec.scalarNat hscOp ns res h h' hnsLen hnsLim hev hresLim hext
            exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
          · simp at hbody
    · simp only [htp, Bool.false_eq_true, ↓reduceIte] at ev
      exact evalExpr_lowerKernelPrimExpr_backward hspec f.body _ h h' r ev

private theorem lowerKernelPrimFn_name_params (bindings : List KernelPrimBinding)
    (inlineOps : Bool) (f : Fn) :
    (lowerKernelPrimFn bindings inlineOps f).name = f.name ∧
    (lowerKernelPrimFn bindings inlineOps f).params = f.params := by
  unfold lowerKernelPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **Program-Level Backward Soundness for `lowerKernelPrimOpsCore`** over arbitrary
`[Field F] [DecidableEq F]`: every `EvalFn` derivation in the primitive-linked world `wOpt`
simulates backward to `EvalFn` in the pre-intrinsic world `wOrig`. -/
theorem lowerKernelPrimOpsCore_backward {wOpt wOrig : World F}
    {cfg : KernelPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (haux : SameAuxWorld wOpt wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hOptHas : WorldHasFns wOpt (lowerKernelPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ lowerKernelPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : KernelPrimIntrinsicWorld wOrig (activeKernelPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  rw [lowerKernelPrimOpsCore_nil_enums hNoEnums] at hOptHas hExt
  dsimp only at hOptHas hExt
  by_cases hempty : (activeKernelPrimBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hOptHas hExt
    have hsub : WorldSub wOpt wOrig := by
      refine ⟨haux, fun nm' args' res hprep => ?_⟩
      by_cases hex : ∃ f ∈ fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨types, locals, body⟩
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f hf args' types locals body hprep
        exact hOrigProv f hf args' hlen
      · exact hExt nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    exact evalFn_of_worldSub hsub ev
  · have he : (activeKernelPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hOptHas hExt
    set active := activeKernelPrimBindings cfg
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params)
        fns (fns.map (lowerKernelPrimFn active cfg.inlineOps)) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerKernelPrimFn_name_params active cfg.inlineOps f
    have hPlainOpt : ∀ f' ∈ fns.map (lowerKernelPrimFn active cfg.inlineOps),
        isPlainExpr f'.body = true := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerKernelPrimFn_plain active cfg.inlineOps [] (hPlain f hf)
    have hUnique : ∀ f g, f ∈ fns → g ∈ fns → f.name = g.name → f = g := by
      clear hrel hPlainOpt hOptHas hOrigHas hOrigProv hExt hspec ev haux hndParams hPlain hempty he hNoEnums
      induction fns with
      | nil => intro _ _ hf; cases hf
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hndNames
        intro f g hf hg hnm
        rcases List.mem_cons.mp hf with rfl | hft <;> rcases List.mem_cons.mp hg with rfl | hgt
        · rfl
        · exfalso; exact hndNames.1 (hnm ▸ List.mem_map.mpr ⟨g, hgt, rfl⟩)
        · exfalso; exact hndNames.1 (hnm.symm ▸ List.mem_map.mpr ⟨f, hft, rfl⟩)
        · exact ih hndNames.2 f g hft hgt hnm
    refine world_transformBodies_backward haux hrel hOptHas hOrigProv hExt hPlainOpt ?_ ev
    intro f f' hf hf' hnm _ args' h1 r1 h2 hlen evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerKernelPrimFn_name_params active cfg.inlineOps g).1.symm.trans hnm
    have hgf : g = f := hUnique g f hg hf hgnm
    subst hgf
    exact evalExpr_lowerKernelPrimFn_backward hspec (hOrigHas g hg) (hPlain g hg)
      (hndParams g hg) hlen evBody

/-- **End-to-End Whole-Program Backward Soundness for `lowerKernelPrimOps` + `pruneUnreachable`**
over arbitrary `[Field F] [DecidableEq F]`: composes `InlineFuseProof.pruneUnreachable_backward`
with `lowerKernelPrimOpsCore_backward`. -/
theorem lowerKernelPrimOps_backward {wPruned wMid wOrig : World F}
    {cfg : KernelPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid)
    (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerKernelPrimOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerKernelPrimOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerKernelPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerKernelPrimOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerKernelPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : KernelPrimIntrinsicWorld wOrig (activeKernelPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evMid : EvalFn wMid nm args h r h' := by
    unfold lowerKernelPrimOps at hPrunedHas hExtPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPrunedHas hExtPM
      have hsub : WorldSub wPruned wMid := by
        refine ⟨hauxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerKernelPrimOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨types, locals, body⟩
          obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
          exact hMidProv f hf args' hlen
        · exact hExtPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPrunedHas hExtPM
      exact pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact lowerKernelPrimOpsCore_backward hNoEnums hauxMO hndNames hndParams hPlain
    hMidHas hOrigHas hOrigProv hExtMO hspec evMid

end WholeProgramBackward

/-! ## Section 6: `KernelPrimLowerBridge`, 3-Field Corollaries & End-to-End `Claim.Accepted` / `KernelPrimCert` -/

section EndToEndKernelPrim

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.CompiledCert (ArtifactKind)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram)
open IxCC.AiurBackend.TypedClaim (typed_entry_source_sound_checked result_fieldNat)
open IxCC.AiurBackend.Claim (Accepted obs_nat)
open IxCC.AiurBackend.Progress (checkShape neverStuck_of_checkShape)

/-- Bundles the structural world correspondence connecting a final pruned `KernelPrim`-linked
world `wPruned` back through its unpruned intermediate world `wMid` to the pre-intrinsic
`TypedLower` world `wOrig`. -/
structure KernelPrimLowerBridge {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : KernelPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  noEnums : cfg.enums = []
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerKernelPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerKernelPrimOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerKernelPrimOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerKernelPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerKernelPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  intrinsicWorld : KernelPrimIntrinsicWorld wOrig (activeKernelPrimBindings cfg)

/-- Lift any `EvalFn` derivation across a `KernelPrimLowerBridge`. -/
theorem KernelPrimLowerBridge.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : KernelPrimConfig} {fns : List Fn}
    (bridge : KernelPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerKernelPrimOps_backward bridge.noEnums bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld ev

/-- Goldilocks (`p_G`) specialization of `lowerKernelPrimOps_backward`. -/
theorem lowerKernelPrimOps_backward_goldilocks
    {wPruned wOrig : World GLF} {cfg : KernelPrimConfig} {fns : List Fn}
    (bridge : KernelPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BN254 `Fr` specialization of `lowerKernelPrimOps_backward`. -/
theorem lowerKernelPrimOps_backward_bn254
    {wPruned wOrig : World Aiur.Library.Field.BN254.F} {cfg : KernelPrimConfig} {fns : List Fn}
    (bridge : KernelPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BN254.F)}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BLS12-381 `Fr` specialization of `lowerKernelPrimOps_backward`. -/
theorem lowerKernelPrimOps_backward_bls12381
    {wPruned wOrig : World Aiur.Library.Field.BLS12381.F} {cfg : KernelPrimConfig} {fns : List Fn}
    (bridge : KernelPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- **Direct `Claim.Accepted` Soundness Bridge (Goldilocks)**:
composes an accepted Goldilocks `Claim.Accepted` proof on a `lowerKernelPrimOps`-linked circuit
directly with `KernelPrimLowerBridge` + `TypedClaim` + `Progress.checkShape` (escape-free). -/
theorem accepted_kernelPrim_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {kpCfg : KernelPrimConfig}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GLF} (prepared : Aiur.Modules.Prepared moduleProg)
    {sOrig : Aiur.Generic.Source GLF}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : KernelPrimLowerBridge prepared.environment.source.world kpCfg
      lp.program.functions sOrig.world)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List GLF} {y : GLF}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected valid signed rooted outside bound checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : GLF → SourceValue GLF)) [] value heap :=
    bridge.backward hevalFn
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : GLF → SourceValue GLF) = ns.map (fun n => .field (n : GLF)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs
      simp only [List.length_map] at this
      exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf hnc hlow fieldCompatible64_goldilocks hwOrig hexp evOrig
      hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod natLimit_le_goldilocks hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt_zmod natLimit_le_goldilocks hn
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩

/-- **Certified `KernelPrim`-Linked Artifact Certificate (`KernelPrimCert`)** over an arbitrary
prime field `F`, mirroring `CompressionIntrinsicsProof.CompressionCert`. -/
structure KernelPrimCert {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {kpCfg : KernelPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : natCoreProgram P shapeCert = true
  linkedEq : lpLinked = lowerKernelPrimProgram kpCfg lp
  aliasSpec : AliasSpec
  targetEntryEq : aliasSpec.targetEntry = qualified (entryName entryIdx)
  identityOk : aliasSpec.hasWrapper = false →
    aliasSpec.entry = aliasSpec.targetEntry ∧ aliasSpec.assertOk = false
  worldOk : checkKernelPrimLinkedWorld prepared.environment.source lpLinked (some aliasSpec) = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = aliasSpec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- **End-to-End Multi-Field `--assert-ok` Theorem for `KernelPrimCert`** over any prime field
`ZMod p` (`[Fact (Nat.Prime p)]`). -/
theorem KernelPrimCert.accepted_assertOk_source {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {kpCfg : KernelPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : KernelPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (kpCfg := kpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : KernelPrimLowerBridge prepared.environment.source.world kpCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, _⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound characteristic
      checked arguments decoded
  obtain ⟨entry', hsel', hevEntry⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevEntry
  have hCompChk : checkCompressionWorld prepared.environment.source lpLinked (some cert.aliasSpec) = true :=
    (checkKernelPrimLinkedWorld_sound cert.worldOk).1
  have hAliasChk : checkAliasEntry prepared.environment.source cert.aliasSpec = true :=
    (checkCompressionWorld_sound hCompChk).1 cert.aliasSpec rfl
  have hTarget : EvalFn prepared.environment.source.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap := by
    cases hWrap : cert.aliasSpec.hasWrapper with
    | true =>
      have hS := aliasEntry_sound_of_check hWrap hAliasChk hevEntry
      simp only [hAssert, ↓reduceIte, cert.targetEntryEq] at hS
      exact hS.2
    | false =>
      have hAF := (cert.identityOk hWrap).2
      rw [hAssert] at hAF; cases hAF
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap :=
    bridge.backward hTarget
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : ZMod p → SourceValue (ZMod p)) =
        ns.map (fun n => .field (n : ZMod p)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs
      simp only [List.length_map] at this
      exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered fc hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod hnat hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : (n : ZMod p) = (1 : ZMod p) := Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rw [val_natCast_lt_zmod hnat hn, ZMod.val_one] at hv
    exact hv
  subst hn1
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, Eq.trans hobs (obs_nat 1)⟩

/-- Goldilocks (`p_G`) concrete end-to-end `KernelPrimCert` theorem. -/
theorem kernelPrimCert_assertOk_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {kpCfg : KernelPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : KernelPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (kpCfg := kpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source GLF} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : KernelPrimLowerBridge prepared.environment.source.world kpCfg
      lp.program.functions sOrig.world)
    {as : List GLF}
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_goldilocks depth_characteristic_goldilocks
    natLimit_le_goldilocks hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- BN254 `Fr` concrete end-to-end `KernelPrimCert` theorem. -/
theorem kernelPrimCert_assertOk_bn254
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {kpCfg : KernelPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : KernelPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (kpCfg := kpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : KernelPrimLowerBridge prepared.environment.source.world kpCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BN254.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bn254 depth_characteristic_bn254
    natLimit_le_bn254 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- BLS12-381 `Fr` concrete end-to-end `KernelPrimCert` theorem. -/
theorem kernelPrimCert_assertOk_bls12381
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {kpCfg : KernelPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : KernelPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (kpCfg := kpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : KernelPrimLowerBridge prepared.environment.source.world kpCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BLS12381.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bls12381 depth_characteristic_bls12381
    natLimit_le_bls12381 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

end EndToEndKernelPrim

/-! ## Section 7: Kernel-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.KernelPrimLink.eval_dataLimbListToKlimbs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_dataLimbListToKlimbs_sound

/-- info: 'IxCC.AiurBackend.KernelPrimLink.eval_klimbsToDataLimbList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_klimbsToDataLimbList_sound

/-- info: 'IxCC.AiurBackend.KernelPrimLink.lowerKernelPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerKernelPrimOps_plain

/-- info: 'IxCC.AiurBackend.KernelPrimLink.evalFn_kernelPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_kernelPrimOp_sound

/-- info: 'IxCC.AiurBackend.KernelPrimLink.evalExpr_kernelPrimScalarNatBody_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_kernelPrimScalarNatBody_inv

/-- info: 'IxCC.AiurBackend.KernelPrimLink.lowerKernelPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerKernelPrimOps_backward

/-- info: 'IxCC.AiurBackend.KernelPrimLink.accepted_kernelPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_kernelPrim_nat

/-- info: 'IxCC.AiurBackend.KernelPrimLink.kernelPrimCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrimCert_assertOk_goldilocks

/-- info: 'IxCC.AiurBackend.KernelPrimLink.kernelPrimCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrimCert_assertOk_bn254

/-- info: 'IxCC.AiurBackend.KernelPrimLink.kernelPrimCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrimCert_assertOk_bls12381

end AxiomFences


end IxCC.AiurBackend.KernelPrimLink

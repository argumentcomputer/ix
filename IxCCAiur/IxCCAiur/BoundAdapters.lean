import IxCCAiur.BoundAdaptersWitnessIO
import IxCCAiur.ParamsEntryDefs
import IxCCAiur.IxVM.Wire
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.BoundAdapters

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId CtorInfo)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (natLimit objQName funName entryName ctorNameOf
   qualified qualifyName qualifyExpr qualifyExprF hasDoubleColon
   isPlainExpr isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (FieldCompatible WorldHasFn evalFn_plain_inv)
open IxCC.AiurBackend.TypedRep
  (Rep dataName dataQName scanFeatures repOf dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedBackward (TVR TVRs natCoreProgram)
open IxCC.AiurBackend.TypedWorld (U32LibraryContracts)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN
   evalExprN_var_inv evalExprN_load_inv
   evalExprN_construct_inv evalExprN_store_inv
   evalFnN_plain_inv)
open IxCC.AiurBackend.BoundLink
  (BoundLoweredWorld checkHelpersNoUserCalls helpersClosed_of_check
   isUserFunQName isUserFunSymbol isEntryQName
   DigestWordsLayout firDigestWords)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (BTVR bigFast paramBigReps retBigRep)
open IxCC.AiurBackend.BigNatChainBridge
  (typed_entry_backward_sound_bound BigBoundSoundRelative)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel DataByteListRel DataByteListDesc DigestWordsDesc IxVMIOWorld
   dataByteListToStreamName dataByteListToStreamBody
   streamToDataByteListName streamToDataByteListBody
   ixvmIo_stream_nil_sound ixvmIo_stream_cons_sound ixvmIo_stream_cons2_sound
   ixvmIo_stream_cons4_sound ixvmIo_stream_step_sound)
open IxCC.AiurBackend.CodecBytesBoundSound
  (DataByteListLayout firByteList FirByteListVal StreamInBridge StreamOutBridge
   ByteStreamBigAdapter BigSlotBridge DataIdsSlotClean CharBigInAdapter
   BigBoundSoundRelativeBelow)
open IxCC.AiurBackend.KernelPrimSpec
  (KernelPrimBaseContracts KernelPrimContracts checkKernelPrimWorld)

private theorem evalExpr_var_eq {F : Type} [Field F] [DecidableEq F]
    {world : World F} {locals : Environment F Nat} {nm : String}
    {v r : SourceValue F} {h h' : Heap F}
    (hlk : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  cases ev with
  | var hl =>
    rw [hlk, Option.some.injEq, Prod.mk.injEq] at hl
    exact ⟨hl.2.symm, rfl⟩

private theorem evalExpr_call1_inv' {F : Type} [Field F] [DecidableEq F]
    {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0]) h r h') :
    ∃ v0 h0, EvalExpr world [] locals e0 h v0 h0 ∧ EvalFn world nm [v0] h0 r h' := by
  cases ev with
  | call ha hfn =>
    cases ha with | cons h0 t0 =>
    cases t0
    exact ⟨_, _, h0, by simpa [instanceName, Instance.symbol] using hfn⟩

private theorem evalExprN_match_inv' {F : Type} [Field F] [DecidableEq F]
    {world : World F} {d : Nat} {locals : Environment F Nat}
    {scrut : Aiur.Generic.Expr F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.matchValue scrut arms) h r h') :
    ∃ v hm bs body, EvalExprN world d [] locals scrut h v hm ∧
      selectArm world [] hm v arms = .ok (bs, body) ∧
      EvalExprN world d [] (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue hs hsel hb => exact ⟨_, _, _, _, hs, hsel, hb⟩

open private qualifyName_of_noDC evalExprN_call0_inv evalExprN_call1_inv' evalExprN_call2_inv' evalExprN_call3_inv' evalExprN_call5_inv' eval_witnessDataByteListToStream_of_TVR_N from IxCCAiur.BoundAdaptersWitnessIO

/-! ## Section 1: `S5-08` Non-Vacuous `BoundLoweredWorld` & Entrypoint Witness -/

section NonVacuousBoundWorld

abbrev DemoF := Aiur.Library.U32.Goldilocks.F

/-- Minimal exported `Fir.Program`: `f0() = 42` with `exports = [0]`. -/
def demoProg : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { key := .const 100 []
             params := []
             body := .ret (.lit (.nat 42))
             vars := 0
             joins := 0 })]
    size := 1
    exports := [0]
    ctors := []
    known := {} }

/-- Matching shape certificate for `demoProg`. -/
def demoCert : ShapeCert :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { params := []
             ret := .nat
             vars := .leaf
             joins := .leaf })]
    datas := []
    enums := [] }

/-- Lowered `TypedLower.LoweredProgram` for `demoProg` (contains `main0` calling `f0`, and `f0`). -/
def demoLp : TypedLower.LoweredProgram :=
  match TypedLower.lowerProgram demoProg demoCert {} with
  | .ok lp => lp
  | .error _ =>
    { program := { functions := [], structs := [], enums := [] }
      tier := .none
      exportReps := []
      demand := {}
      cert := demoCert }

theorem demo_lowered : TypedLower.lowerProgram demoProg demoCert {} = .ok demoLp := rfl

theorem demo_tier : demoLp.tier = .none := rfl

theorem demo_natCore : natCoreProgram demoProg demoCert = true := by decide

/-- Concrete non-user helper function included in `demoSource` alongside `Prog::main0`
and `Prog::f0` so `checkHelpersNoUserCalls` exercises both entry-exemption and helper-checking. -/
def demoHelperFn : Aiur.Generic.Function DemoF :=
  { name := "Prog::helper_zero"
    typeParams := []
    params := []
    result := .field
    body := .literal (0 : DemoF)
    isInline := false }

/-- Concrete `Generic.Source Goldilocks.F` containing `Prog::main0` (calling `Prog::f0`),
`Prog::f0` (returning `42`), and the non-user helper `Prog::helper_zero`. -/
def demoSource : Aiur.Generic.Source DemoF :=
  let qualifiedFns : List (Aiur.Generic.Function DemoF) :=
    demoLp.program.functions.map fun f =>
      { name := qualified f.name
        typeParams := []
        params := f.params
        result := f.result
        body := qualifyExprF DemoF f.body
        isInline := f.isInline }
  { program := { functions := qualifiedFns ++ [demoHelperFn], structs := [], enums := [] }
    tables := { functions := [] }
    tablesChecked := rfl }

private theorem natDigits_zero_eq : Lower.natDigits 0 = ['0'] := by
  unfold Lower.natDigits; simp

private theorem entryName_zero_eq : entryName 0 = "main0" := by
  simp [entryName, natDigits_zero_eq]

private theorem funName_zero_eq : funName 0 = "f0" := by
  simp [funName, natDigits_zero_eq]

private theorem demoLp_functions_eq :
    demoLp.program.functions =
      ([ { name := "main0", typeParams := [], params := [], result := .field,
           body := .call "f0" (some []) [], isInline := false },
         { name := "f0", typeParams := [], params := [], result := .field,
           body := .literal 42, isInline := false } ] : List Lower.Fn) := by
  change ([ { name := entryName 0, typeParams := [], params := [], result := .field,
              body := .call (funName 0) (some []) [], isInline := false },
            { name := funName 0, typeParams := [], params := [], result := .field,
              body := .literal 42, isInline := false } ] : List Lower.Fn) = _
  rw [entryName_zero_eq, funName_zero_eq]

private theorem hasDoubleColon_f0 : hasDoubleColon "f0".toList = false := by decide

private theorem demoSource_functions_eq :
    demoSource.program.functions =
      [{ name := "Prog::main0", typeParams := [], params := [], result := .field,
         body := .call "Prog::f0" (some []) [], isInline := false },
       { name := "Prog::f0", typeParams := [], params := [], result := .field,
         body := .literal (42 : DemoF), isInline := false },
       demoHelperFn] := by
  simp only [demoSource, demoLp_functions_eq, List.map, List.cons_append, List.nil_append,
    qualified, Lower.moduleName, qualifyExprF, qualifyExpr, qualifyName, hasDoubleColon_f0,
    Bool.false_eq_true, ↓reduceIte, Aiur.Generic.Expr.map, Option.map_some, Nat.cast_ofNat]
  rfl

/-- `checkHelpersNoUserCalls demoSource = true` even though `Prog::main0` calls `Prog::f0`! -/
theorem demo_checkHelpersNoUserCalls :
    checkHelpersNoUserCalls demoSource = true := by
  unfold checkHelpersNoUserCalls
  rw [demoSource_functions_eq]
  decide

private theorem demoSource_worldHasFn_of_mem {g : Lower.Fn}
    (hg : g ∈ demoLp.program.functions) :
    WorldHasFn demoSource.world (qualified g.name) (g.params.map Prod.fst)
      (qualifyExprF DemoF g.body) := by
  have hnd : (qualified g.name).toList.head? ≠ some '$' := by
    simp [qualified, Lower.moduleName, String.toList_append]
  apply World.worldHasFn_of_check demoSource hnd
  rw [demoLp_functions_eq] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [Aiur.Generic.Program.findFunction?, demoSource_functions_eq,
      show qualified "main0" = "Prog::main0" from rfl,
      qualifyExprF, qualifyExpr, qualifyName, hasDoubleColon_f0,
      Bool.false_eq_true, ↓reduceIte, show qualified "f0" = "Prog::f0" from rfl,
      Aiur.Generic.Expr.map, Option.map_some, List.map]
    simp
  · simp only [Aiur.Generic.Program.findFunction?, demoSource_functions_eq,
      show qualified "f0" = "Prog::f0" from rfl,
      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, Nat.cast_ofNat]
    simp

/-- **Constructive `S5-08` Non-Vacuity Witness (`boundLoweredWorld_nonvacuous_with_main0`):**
Inhabits `BoundLink.BoundLoweredWorld` on a genuine lowered `Generic.Source Goldilocks.F`
containing `Prog::main0` calling `Prog::f0` (zero `sorry`). -/
theorem boundLoweredWorld_nonvacuous_with_main0 :
    BoundLoweredWorld demoProg demoCert {} demoLp [] demoSource.world where
  lowered := ⟨_, demo_lowered⟩
  byteCheck := fun hne => absurd demo_tier hne
  u64 := fun h => by rw [demo_tier] at h; cases h
  u32Lib := fun h => by rw [demo_tier] at h; cases h
  hasUnboundFn := fun g hg _ => demoSource_worldHasFn_of_mem hg
  helpersClosed := helpersClosed_of_check demo_checkHelpersNoUserCalls

private theorem demoSource_prepare_f0 :
    demoSource.world.prepare (qualified (funName 0)) [] =
      .ok ([], [], .literal (42 : DemoF)) := by
  have hof : Instance.ofSymbol "Prog::f0" = .ok ⟨"Prog::f0", []⟩ := rfl
  have h : demoSource.program.sourceFunction? (qualified (funName 0)) =
      some { types := [], params := [], body := .literal (42 : DemoF) } := by
    rw [funName_zero_eq, show qualified "f0" = "Prog::f0" from rfl]
    simp [Aiur.Generic.Program.sourceFunction?, Aiur.Generic.Program.findFunction?,
      demoSource_functions_eq, hof, Aiur.Generic.arguments, Except.toOption,
      bind, Except.bind, pure, Except.pure]
  simp [Aiur.Generic.Source.world, sourceWorld, h, SourceFunction.prepare]

private theorem demoSource_prepare_main0 :
    demoSource.world.prepare (qualified (entryName 0)) [] =
      .ok ([], [], .call (qualified (funName 0)) (some []) []) := by
  have hof : Instance.ofSymbol "Prog::main0" = .ok ⟨"Prog::main0", []⟩ := rfl
  have h : demoSource.program.sourceFunction? (qualified (entryName 0)) =
      some { types := [], params := [], body := .call "Prog::f0" (some []) [] } := by
    rw [entryName_zero_eq, show qualified "main0" = "Prog::main0" from rfl]
    simp [Aiur.Generic.Program.sourceFunction?, Aiur.Generic.Program.findFunction?,
      demoSource_functions_eq, hof, Aiur.Generic.arguments, Except.toOption,
      bind, Except.bind, pure, Except.pure]
  rw [show qualified (funName 0) = "Prog::f0" by rw [funName_zero_eq]; rfl]
  simp [Aiur.Generic.Source.world, sourceWorld, h, SourceFunction.prepare]

/-- Constructive `EvalFn` execution of `Prog::main0() -> 42` in `demoSource.world`. -/
theorem demo_evalFn_main0 :
    EvalFn demoSource.world (qualified (entryName 0)) [] [] (.field (42 : DemoF)) [] := by
  have evF0 : EvalFn demoSource.world (qualified (funName 0)) [] [] (.field (42 : DemoF)) [] :=
    .intro demoSource_prepare_f0 .literal
  exact .intro demoSource_prepare_main0
    (.call .nil (by simpa [instanceName, Instance.symbol] using evF0))

/-- **`S5-08` Non-Vacuous End-to-End Instantiation of `typed_entry_backward_sound_bound`:**
Runs `BigNatChainBridge.typed_entry_backward_sound_bound` on `boundLoweredWorld_nonvacuous_with_main0`
and `demo_evalFn_main0`, proving the theorem is constructively inhabited on real programs where
`Prog::main0` calls `Prog::f0` and recovers `Fir.run demoProg k 0 [] = .ok (.lit (.nat 42))`. -/
theorem typed_entry_backward_sound_bound_nonvacuous :
    ∃ (k : Nat),
      IxCC.Fir.run demoProg k 0 [] = .ok (.lit (.nat 42)) ∧
      demoLp.exportReps[0]? = some (repOf demoProg demoCert (scanFeatures demoProg) (demoCert.fn 0).ret) ∧
      TVR demoProg demoCert (scanFeatures demoProg) []
        (repOf demoProg demoCert (scanFeatures demoProg) (demoCert.fn 0).ret)
        (.lit (.nat 42)) (.field (42 : DemoF)) := by
  obtain ⟨ns, k, v, _, hargs, hrun, hrep, htvr⟩ :=
    typed_entry_backward_sound_bound TypedGadgets.fieldCompatible64_goldilocks
      boundLoweredWorld_nonvacuous_with_main0
      (fun _ _ hmem => by cases hmem)
      demo_natCore (i := 0) (f := 0) rfl demo_evalFn_main0
  cases ns with
  | cons _ _ => simp at hargs
  | nil =>
    have hret : repOf demoProg demoCert (scanFeatures demoProg) (demoCert.fn 0).ret = .nat natLimit := rfl
    have hv42 : v = .lit (.nat 42) := by
      have htvr' := htvr
      rw [hret] at htvr'
      generalize hw : (.field (42 : DemoF) : SourceValue DemoF) = w at htvr'
      cases htvr' with
      | @nat _ n hlt =>
        have hnLt : n < natLimit := lt_of_lt_of_le hlt (Nat.min_le_right _ _)
        have h42 : 42 < natLimit := by decide
        have hEq := TypedGadgets.fieldCompatible64_goldilocks.natCast_inj56
          hnLt h42 (Value.field.inj hw.symm)
        rw [hEq]
    subst hv42
    exact ⟨k, hrun, hrep, htvr⟩

end NonVacuousBoundWorld

/-! ## Section 2: `S5-09` Part 1 — `IxVM.Wire.ByteList` `StreamInBridge` & BLAKE3 Corollaries -/

section WireByteListBridge

variable {F : Type} [Field F] [DecidableEq F]

/-- Relational correspondence between an `IxCCAiur.IxVM.Wire.ByteList` (with every byte `< 256`)
and a compiled `IxCC.Fir.Val` constructor chain whose heads are `.lit (.nat b)`. -/
inductive WireByteListVal (kNil kCons : CtorKey) :
    IxCCAiur.IxVM.Wire.ByteList → IxCC.Fir.Val → Prop where
  | nil {c : CtorInfo} (hk : c.key = kNil) :
      WireByteListVal kNil kCons .nil (.ctor c [])
  | cons {c : CtorInfo} (hk : c.key = kCons) {b : Nat} (hb : b < 256)
      {rest : IxCCAiur.IxVM.Wire.ByteList} {tl : IxCC.Fir.Val}
      (htl : WireByteListVal kNil kCons rest tl) :
      WireByteListVal kNil kCons (.cons b rest) (.ctor c [.lit (.nat b), tl])

omit [Field F] [DecidableEq F] in
/-- Exact equivalence between `WireByteListVal` on `IxVM.Wire.byteListOfUInt8List bs` and
`FirByteListVal` on `bs`. -/
theorem wireByteListVal_ofUInt8List_iff {kNil kCons : CtorKey} :
    ∀ {bs : List UInt8} {v : IxCC.Fir.Val},
      WireByteListVal kNil kCons (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs) v ↔
      FirByteListVal kNil kCons bs v
  | [], v => by
    constructor <;> intro h <;> cases h with
    | nil hk => exact .nil hk
  | b :: bs, v => by
    constructor
    · intro h
      cases h with
      | cons hk _ htl =>
        exact .cons hk ((wireByteListVal_ofUInt8List_iff).mp htl)
    · intro h
      cases h with
      | cons hk htl =>
        exact .cons hk b.toNat_lt ((wireByteListVal_ofUInt8List_iff).mpr htl)

omit [Field F] [DecidableEq F] in
/-- Any `WireByteListVal` yields `bs = byteListToUInt8List wbl` satisfying `FirByteListVal`. -/
theorem wireByteListVal_to_firByteListVal {kNil kCons : CtorKey}
    {wbl : IxCCAiur.IxVM.Wire.ByteList} {v : IxCC.Fir.Val}
    (h : WireByteListVal kNil kCons wbl v) :
    FirByteListVal kNil kCons (IxCCAiur.IxVM.Wire.byteListToUInt8List wbl) v := by
  induction h with
  | nil hk => exact .nil hk
  | @cons c hk b hb rest tl htl ih =>
    simp only [IxCCAiur.IxVM.Wire.byteListToUInt8List]
    have hto : (UInt8.ofNat b).toNat = b := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
    have hc := FirByteListVal.cons (b := UInt8.ofNat b) hk ih
    simpa [hto] using hc

/-- Certified soundness of `Prog::_ixvm_<D>_to_stream` directly on `TVR` for ANY
`DataByteListLayout` (including `IxVM.Wire.ByteList` where `L.shHead` is `.nat b`,
not `.w8`): runtime `IxVMIO::stream_cons*` checks enforce `< 256` on every byte. -/
theorem eval_witnessDataByteListToStream_of_TVR {P : Program} {cert : ShapeCert}
    {world : World F} (fc : FieldCompatible F) (hix : IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody L.toWitnessDesc)))
    {fv : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv w)
    (ev : EvalFn world (qualified (dataByteListToStreamName L.toWitnessDesc)) [w] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      WireByteListVal cNil.key cCons.key (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs) fv ∧
      ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨ext, bs, hFir, hStr⟩ :=
    eval_witnessDataByteListToStream_of_TVR_N fc hix L hCtorIdxInj hNoColFn hfn depth htvr evN
  exact ⟨ext, bs, wireByteListVal_ofUInt8List_iff.mpr hFir, hStr⟩

/-- **`S5-09` Part 1 Concrete Adapter (`wireByteList_streamInBridge`):**
Constructive `StreamInBridge` for `IxVM.Wire.ByteList` (bytes stored as `.lit (.nat b)` with
`b < 256` inside a `DataByteListLayout` constructor chain, NO `.w8` restriction), bridging
to `ByteStreamRel` (`Blake3Spec.Stream`) via `Prog::_ixvm_<D>_to_stream`. -/
def wireByteList_streamInBridge {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hix : IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody L.toWitnessDesc))) :
    StreamInBridge P cert world (.data dByte) where
  firBytes := fun v bs =>
    WireByteListVal cNil.key cCons.key (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs) v
  unwrapExpr := fun nm =>
    .call (qualified (dataByteListToStreamName L.toWitnessDesc)) (some []) [.var nm]
  isPlain_unwrap := fun _ => by simp [isPlainExpr, Lower.isPlainList]
  eval_unwrap := fun _ _ _ _ _ _ _ hlk htvr ev => by
    obtain ⟨_, _, evA, evCal⟩ := evalExpr_call1_inv' ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evA
    exact eval_witnessDataByteListToStream_of_TVR fc hix L hCtorIdxInj hNoColFn hfn htvr evCal

/-- **`S5-09` Part 1 `BTVR`-level `ByteStreamBigAdapter` (`wireByteList_byteStreamBigAdapter`):**
Lifts `wireByteList_streamInBridge` + `StreamOutBridge.ofWitnessIO` to `BTVR` on any
slot-clean `IxVM.Wire.ByteList` layout (no `.w8` restriction). -/
def wireByteList_byteStreamBigAdapter {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (hix : IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hNoColFrom : hasDoubleColon (streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn world (qualified (dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody L.toWitnessDesc)))
    (hfnFrom : WorldHasFn world (qualified (streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (streamToDataByteListBody L.toWitnessDesc))) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base (.data dByte)) :=
  ByteStreamBigAdapter.ofStreamBridges hclean hdMem
    (wireByteList_streamInBridge fc hix L hCtorIdxInj hNoColTo hfnTo)
    (StreamOutBridge.ofWitnessIO hix L hNoColFrom hfnFrom)

/-- **`S5-09` Part 1 `blake3.hash` Corollary for `IxVM.Wire.ByteList`**:
Directly plugs `wireByteList_streamInBridge` into `blake3_hash_certified_bigBoundSoundRelativeBelow`
(accepting `.nat`-headed `IxVM.Wire.ByteList` inputs with zero `.w8` restriction). -/
theorem wireByteList_blake3_hash_bigBoundSoundRelativeBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat}
    {dIn idxInNil idxInCons dOut idxOutNil idxOutCons : Nat}
    {cInNil cInCons cOutNil cOutCons : CtorInfo}
    {eInNil eInCons eOutNil eOutCons : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hix : IxVMIOWorld s.world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (LIn : DataByteListLayout P cert dIn cInNil cInCons idxInNil idxInCons eInNil eInCons)
    (LOut : DataByteListLayout P cert dOut cOutNil cOutCons idxOutNil idxOutCons eOutNil eOutCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (dataByteListToStreamName LIn.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn s.world (qualified (dataByteListToStreamName LIn.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody LIn.toWitnessDesc)))
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some [])
              [.call (qualified (dataByteListToStreamName LIn.toWitnessDesc)) (some []) [.var argNm]]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → BoundLink.funParamReps P cert g fd = [.data dIn])
    (hRet : BoundLink.funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes,
      WireByteListVal cInNil.key cInCons.key (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes) v0 →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cOutNil cOutCons (Blake3.Pure.digest bytes).toList)) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth :=
  CodecBytesBoundSound.blake3_hash_certified_bigBoundSoundRelativeBelow
    hMax fc hchk hslots
    (wireByteList_streamInBridge fc.toFieldCompatible hix LIn hCtorIdxInj hNoColTo hfnTo)
    LOut hwf hParam hRet hBody

/-- **`S5-09` Part 1 `blake3.hash_words` Corollary for `IxVM.Wire.ByteList`**:
Directly plugs `wireByteList_streamInBridge` into `blake3_hash_words_certified_bigBoundSoundRelativeBelow`. -/
theorem wireByteList_blake3_hash_words_bigBoundSoundRelativeBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat}
    {dIn idxInNil idxInCons dOut idxOut bOut : Nat}
    {cInNil cInCons cOut : CtorInfo}
    {eInNil eInCons eOut : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hix : IxVMIOWorld s.world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (LIn : DataByteListLayout P cert dIn cInNil cInCons idxInNil idxInCons eInNil eInCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (dataByteListToStreamName LIn.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn s.world (qualified (dataByteListToStreamName LIn.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody LIn.toWitnessDesc)))
    (hlay : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some [])
            [.call (qualified (dataByteListToStreamName LIn.toWitnessDesc)) (some []) [.var argNm]]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := ctorNameOf idxOut cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → BoundLink.funParamReps P cert g fd = [.data dIn])
    (hRet : BoundLink.funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes,
      WireByteListVal cInNil.key cInCons.key (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes) v0 →
      bytes.length ≤ 64 * (d' + 1) → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth :=
  CodecBytesBoundSound.blake3_hash_words_certified_bigBoundSoundRelativeBelow
    hMax fc hchk hslots
    (wireByteList_streamInBridge fc.toFieldCompatible hix LIn hCtorIdxInj hNoColTo hfnTo)
    hlay hUnboxed hwf hParam hRet hBody

end WireByteListBridge

/-! ## Section 3: `S5-09` Part 2 — Full-Unicode `CharBigInAdapter` (`0..0x10FFFF` \ Surrogates) -/

section UnicodeCharAdapter

variable {F : Type} [Field F] [DecidableEq F]

/-- Full Unicode scalar value predicate: `0 ≤ n < 0x110000` excluding UTF-16 surrogates
`0xD800..0xDFFF` (covers all 1-, 2-, 3-, and 4-byte UTF-8 encodings including non-BMP
supplementary planes `0x10000..0x10FFFF`). -/
def IsUnicodeScalar (n : Nat) : Prop :=
  n < 0x110000 ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF)

instance instDecidableIsUnicodeScalar (n : Nat) : Decidable (IsUnicodeScalar n) :=
  inferInstanceAs (Decidable (n < 0x110000 ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF)))

/-- Construct a `Char` directly from any `IsUnicodeScalar n` proof. -/
def charOfUnicodeScalar {n : Nat} (h : IsUnicodeScalar n) : Char :=
  let hU32 : n < UInt32.size := lt_trans h.1 (by decide)
  let hMod : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hU32]
  ⟨UInt32.ofNat n, by
    rcases Nat.lt_or_ge n 0xD800 with hlo | hge
    · exact Or.inl (by rw [hMod]; exact hlo)
    · have hhi : 0xDFFF < n := by have hns := h.2; omega
      exact Or.inr ⟨by rw [hMod]; exact hhi, by rw [hMod]; exact h.1⟩⟩

@[simp]
theorem charOfUnicodeScalar_toNat {n : Nat} (h : IsUnicodeScalar n) :
    (charOfUnicodeScalar h).toNat = n := by
  have hU32 : n < UInt32.size := lt_trans h.1 (by decide)
  simp [charOfUnicodeScalar, Char.toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hU32]

theorem isUnicodeScalar_iff_exists_char (n : Nat) :
    IsUnicodeScalar n ↔ ∃ ch : Char, ch.toNat = n := by
  constructor
  · intro h; exact ⟨charOfUnicodeScalar h, charOfUnicodeScalar_toNat h⟩
  · rintro ⟨ch, rfl⟩
    refine ⟨?_, ?_⟩
    · exact KernelPrimSpec.char_toNat_lt ch
    · rcases ch.valid with hlo | ⟨hhi, _⟩
      · show ¬ (0xD800 ≤ ch.val.toNat ∧ ch.val.toNat ≤ 0xDFFF); omega
      · show ¬ (0xD800 ≤ ch.val.toNat ∧ ch.val.toNat ≤ 0xDFFF); omega

/-- Plain in-circuit Unicode scalar guard wrapping any codepoint expression `rawExpr`:
enforces `cp < 0x110000` and `(cp < 0xD800) + (0xDFFF < cp) == 1` using only
`UInt32::less_than_fields` and `assertEq`, passing through `cp` unchanged on all valid
Unicode scalar values (`0..0xD7FF` and `0xE000..0x10FFFF`) and rejecting surrogates and
values `≥ 0x110000`. -/
def unicodeScalarCheckExpr (rawExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.bind "_uc_cp") rawExpr <|
  .letValue .wildcard
    (.builtin (.assertEq (Lower.assertion "unicode scalar < 0x110000"))
      [.call "UInt32::less_than_fields" (some []) [.var "_uc_cp", .literal ((0x110000 : Nat) : F)],
       .literal ((1 : Nat) : F)]) <|
  .letValue (.bind "_uc_lo")
    (.call "UInt32::less_than_fields" (some []) [.var "_uc_cp", .literal ((0xD800 : Nat) : F)]) <|
  .letValue (.bind "_uc_hi")
    (.call "UInt32::less_than_fields" (some []) [.literal ((0xDFFF : Nat) : F), .var "_uc_cp"]) <|
  .letValue .wildcard
    (.builtin (.assertEq (Lower.assertion "unicode scalar non-surrogate"))
      [.binary .add (.var "_uc_lo") (.var "_uc_hi"),
       .literal ((1 : Nat) : F)]) <|
  .var "_uc_cp"

omit [DecidableEq F] in
theorem isPlainExpr_unicodeScalarCheckExpr {e : Aiur.Generic.Expr F}
    (he : isPlainExpr e = true) :
    isPlainExpr (unicodeScalarCheckExpr e) = true := by
  simp [unicodeScalarCheckExpr, isPlainExpr, Lower.isPlainList, he]

private theorem evalExpr_let_bind_inv' {world : World F} {locals : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.bind x) e b) h r h') :
    ∃ v hm, EvalExpr world [] locals e h v hm ∧
      EvalExpr world [] ((x, v) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    simp [World.matchPattern, matchPatternWith] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

private theorem evalExpr_let_wild_inv' {world : World F} {locals : Environment F Nat}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue .wildcard e b) h r h') :
    ∃ v hm, EvalExpr world [] locals e h v hm ∧
      EvalExpr world [] locals b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    simp [World.matchPattern, matchPatternWith] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

private theorem evalExpr_assertEq_inv' {world : World F} {locals : Environment F Nat}
    {a : Aiur.Assertion} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.builtin (.assertEq a) [e0, e1]) h r h') :
    ∃ v h1, EvalExpr world [] locals e0 h v h1 ∧
      EvalExpr world [] locals e1 h1 v h' ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst heq
    exact ⟨_, _, ev0, ev1, rfl⟩

private theorem evalExpr_call2_inv' {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1]) h r h') :
    ∃ v0 v1 h0 h1, EvalExpr world [] locals e0 h v0 h0 ∧
      EvalExpr world [] locals e1 h0 v1 h1 ∧
      EvalFn world nm [v0, v1] h1 r h' := by
  cases ev with
  | call ha hfn =>
    cases ha with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1
    exact ⟨_, _, _, _, h0, h1, by simpa [instanceName, Instance.symbol] using hfn⟩

private theorem evalExpr_lit_inv' {world : World F} {locals : Environment F Nat}
    {c : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.literal c) h r h') :
    r = .field c ∧ h' = h := by
  cases ev; exact ⟨rfl, rfl⟩

private theorem evalExpr_add_inv' {world : World F} {locals : Environment F Nat}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.binary .add e0 e1) h r h') :
    ∃ a b h1, EvalExpr world [] locals e0 h (.field a) h1 ∧
      EvalExpr world [] locals e1 h1 (.field b) h' ∧ r = .field (a + b) := by
  cases ev with
  | binary h0 h1 hop =>
    rename_i v0 _ v1
    cases v0 with
    | field a =>
      cases v1 with
      | field b =>
        simp [evalBinOp] at hop
        exact ⟨a, b, _, h0, h1, hop.symm⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hop
    | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hop

private theorem u32_ltf_exact {world : World F} (fc : FieldCompatible F)
    (kbase : KernelPrimBaseContracts world) {n bound : Nat}
    (hn : n < natLimit) (hb : bound < U32.base)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt32::less_than_fields" [.field (n : F), .field (bound : F)] h r h') :
    n < U32.base ∧ r = .field (if n < bound then (1 : F) else (0 : F)) ∧ h' = h := by
  obtain ⟨a', b', ha', hb', heqa, heqb, rfl, rfl⟩ := kbase.u32_less_than_fields _ _ _ _ _ ev
  have haEq : n = a' := fc.natCast_inj56 hn (lt_trans ha' (by decide)) (Value.field.inj heqa)
  have hbEq : bound = b' := fc.natCast_inj56 (lt_trans hb (by decide)) (lt_trans hb' (by decide)) (Value.field.inj heqb)
  subst haEq; subst hbEq
  exact ⟨ha', rfl, rfl⟩

private theorem u32_ltf_exact_rev {world : World F} (fc : FieldCompatible F)
    (kbase : KernelPrimBaseContracts world) {bound n : Nat}
    (hb : bound < U32.base) (hn : n < natLimit)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt32::less_than_fields" [.field (bound : F), .field (n : F)] h r h') :
    n < U32.base ∧ r = .field (if bound < n then (1 : F) else (0 : F)) ∧ h' = h := by
  obtain ⟨a', b', ha', hb', heqa, heqb, rfl, rfl⟩ := kbase.u32_less_than_fields _ _ _ _ _ ev
  have haEq : bound = a' := fc.natCast_inj56 (lt_trans hb (by decide)) (lt_trans ha' (by decide)) (Value.field.inj heqa)
  have hbEq : n = b' := fc.natCast_inj56 hn (lt_trans hb' (by decide)) (Value.field.inj heqb)
  subst haEq; subst hbEq
  exact ⟨hb', rfl, rfl⟩

/-- Certified soundness of `unicodeScalarCheckExpr`: whenever `rawExpr` evaluates to `.field (n : F)`
with `n < natLimit` and `unicodeScalarCheckExpr rawExpr` succeeds in a `KernelPrimBaseContracts`
world, `n` is a valid Unicode scalar value (`0..0x10FFFF` excluding `0xD800..0xDFFF`) and the
result is `.field (ch.toNat : F)` with `ch.toNat = n`. -/
theorem evalExpr_unicodeScalarCheckExpr {world : World F}
    (fc : FieldCompatible F) (kbase : KernelPrimBaseContracts world)
    {locals : Environment F Nat} {rawExpr : Aiur.Generic.Expr F}
    {n : Nat} {h h' : Heap F} {vCp : SourceValue F}
    (hRaw : ∀ v0 h0, EvalExpr world [] locals rawExpr h v0 h0 →
      Heap.Extends h h0 ∧ n < natLimit ∧ v0 = .field (n : F))
    (ev : EvalExpr world [] locals (unicodeScalarCheckExpr rawExpr) h vCp h') :
    Heap.Extends h h' ∧
    ∃ (ch : Char), ch.toNat = n ∧ vCp = .field (ch.toNat : F) := by
  unfold unicodeScalarCheckExpr at ev
  obtain ⟨v0, h0, evRaw, ev1⟩ := evalExpr_let_bind_inv' ev
  obtain ⟨ext0, hnLt, rfl⟩ := hRaw v0 h0 evRaw
  obtain ⟨_, h1, evA1, ev2⟩ := evalExpr_let_wild_inv' ev1
  obtain ⟨vA1, h1a, evLtMax, evOne1, _⟩ := evalExpr_assertEq_inv' evA1
  obtain ⟨rfl, rfl⟩ := evalExpr_lit_inv' evOne1
  obtain ⟨vcp1, vmax1, _, _, evCp1, evMax1, calMax⟩ := evalExpr_call2_inv' evLtMax
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (n : F)) rfl evCp1
  obtain ⟨rfl, rfl⟩ := evalExpr_lit_inv' evMax1
  obtain ⟨_, hMaxRes, rfl⟩ := u32_ltf_exact fc kbase hnLt (by unfold U32.base; omega) calMax
  have hLt11 : n < 0x110000 := by
    by_contra hge
    rw [ite_eq_right hge] at hMaxRes
    have h01 : (0 : F) = (1 : F) := by simpa using Value.field.inj hMaxRes.symm
    exact zero_ne_one h01
  obtain ⟨vLo, h2, evLo, ev3⟩ := evalExpr_let_bind_inv' ev2
  obtain ⟨vcp2, vd8, _, _, evCp2, evD8, calLo⟩ := evalExpr_call2_inv' evLo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (n : F)) rfl evCp2
  obtain ⟨rfl, rfl⟩ := evalExpr_lit_inv' evD8
  obtain ⟨_, rfl, rfl⟩ := u32_ltf_exact fc kbase hnLt (by unfold U32.base; omega) calLo
  obtain ⟨vHi, h3, evHi, ev4⟩ := evalExpr_let_bind_inv' ev3
  obtain ⟨vdff, vcp3, _, _, evDff, evCp3, calHi⟩ := evalExpr_call2_inv' evHi
  obtain ⟨rfl, rfl⟩ := evalExpr_lit_inv' evDff
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (n : F)) (by simp) evCp3
  obtain ⟨_, rfl, rfl⟩ := u32_ltf_exact_rev fc kbase (by unfold U32.base; omega) hnLt calHi
  obtain ⟨_, h4, evA2, ev5⟩ := evalExpr_let_wild_inv' ev4
  obtain ⟨vA2, h4a, evSum, evOne2, _⟩ := evalExpr_assertEq_inv' evA2
  obtain ⟨rfl, rfl⟩ := evalExpr_lit_inv' evOne2
  obtain ⟨aLo, aHi, _, evVLo, evVHi, hSumEq⟩ := evalExpr_add_inv' evSum
  obtain ⟨hLoEq, rfl⟩ := evalExpr_var_eq (v := .field (if n < 0xD800 then (1 : F) else 0)) (by simp) evVLo
  obtain ⟨hHiEq, rfl⟩ := evalExpr_var_eq (v := .field (if 0xDFFF < n then (1 : F) else 0)) rfl evVHi
  have hLoF := Value.field.inj hLoEq
  have hHiF := Value.field.inj hHiEq
  subst hLoF; subst hHiF
  have hNonSurr : ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF) := by
    intro ⟨hlo, hhi⟩
    have h1 : ¬ (n < 0xD800) := by omega
    have h2 : ¬ (0xDFFF < n) := by omega
    simp only [h1, h2, ↓reduceIte, add_zero] at hSumEq
    have h01 : (0 : F) = (1 : F) := by simpa using Value.field.inj hSumEq.symm
    exact zero_ne_one h01
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .field (n : F)) (by simp) ev5
  have hSc : IsUnicodeScalar n := ⟨hLt11, hNonSurr⟩
  exact ⟨ext0, charOfUnicodeScalar hSc, charOfUnicodeScalar_toNat hSc,
    by rw [charOfUnicodeScalar_toNat]⟩

/-- **`S5-09` Part 2 Concrete Adapter (`unicodeChar_bigInAdapter`):**
Constructive `CharBigInAdapter` for `.base (.nat bCh)` with ANY bound `bCh : Nat` (no BMP
`bCh ≤ 55296` restriction!), covering ALL Unicode scalar values `0..0x10FFFF` excluding
surrogates `0xD800..0xDFFF` (all 1-, 2-, 3-, and 4-byte UTF-8 encodings including non-BMP
codepoints `0x10000..0x10FFFF`). -/
def unicodeChar_bigInAdapter {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bCh : Nat}
    (fc : FieldCompatible F) (kbase : KernelPrimBaseContracts world) :
    CharBigInAdapter (F := F) P cert plan world (.base (.nat bCh)) where
  firChar := fun v ch => v = .lit (.nat ch.toNat)
  unwrapExpr := fun nm => unicodeScalarCheckExpr (.var nm)
  isPlain_unwrap := fun _ => isPlainExpr_unicodeScalarCheckExpr rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    cases hbtvr with | @nat _ n hsmall =>
    have hnLt : n < natLimit := lt_of_lt_of_le hsmall (Nat.min_le_right _ _)
    obtain ⟨ext, ch, hchNat, hvCp⟩ :=
      evalExpr_unicodeScalarCheckExpr fc kbase (n := n)
        (fun v0 h0 evV => by
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
          exact ⟨Heap.Extends.refl _, hnLt, rfl⟩)
        ev
    exact ⟨ext, ch, by rw [hchNat], hvCp⟩

/-- **`S5-09` Part 2 BigNat Adapter (`unicodeChar_bigInAdapter_bigNat`):**
Constructive `CharBigInAdapter` for `.bigNat` (via `KernelPrim::klimbs_to_field` +
`unicodeScalarCheckExpr`), covering ALL Unicode scalar values `0..0x10FFFF \ [0xD800..0xDFFF]`
when a `Char`/`Nat` codepoint is widened to `Limbs`. -/
def unicodeChar_bigInAdapter_bigNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F}
    (fc : FieldCompatible F) (kbase : KernelPrimBaseContracts world)
    (kc : KernelPrimContracts world) :
    CharBigInAdapter (F := F) P cert plan world .bigNat where
  firChar := fun v ch => v = .lit (.nat ch.toNat)
  unwrapExpr := fun nm => unicodeScalarCheckExpr (.call "KernelPrim::klimbs_to_field" (some []) [.var nm])
  isPlain_unwrap := fun _ =>
    isPlainExpr_unicodeScalarCheckExpr (by simp [isPlainExpr, Lower.isPlainList])
  eval_unwrap := fun _ _ _ p _ _ _ hlk hbtvr ev => by
    cases hbtvr with | @bigNat n _ hp =>
    obtain ⟨ext, ch, hchNat, hvCp⟩ :=
      evalExpr_unicodeScalarCheckExpr fc kbase (n := n)
        (fun v0 h0 evCall => by
          obtain ⟨va, _, evV, calKtf⟩ := evalExpr_call1_inv' evCall
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
          obtain ⟨extK, hltK, rfl⟩ := kc.klimbs_to_field n _ _ _ _ hp calKtf
          exact ⟨extK, hltK, rfl⟩)
        ev
    exact ⟨ext, ch, by rw [hchNat], hvCp⟩

/-- **`S5-09` Part 2 `UInt32` Adapter (`unicodeChar_bigInAdapter_u32`):**
Constructive `CharBigInAdapter` for `.base .w32` (Lean's `Char.val : UInt32`, via
`UInt32::compact_field (UInt32::compact ...)` + `unicodeScalarCheckExpr`), covering ALL
Unicode scalar values `0..0x10FFFF \ [0xD800..0xDFFF]`. -/
def unicodeChar_bigInAdapter_u32 {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F}
    (fc : FieldCompatible F) (kbase : KernelPrimBaseContracts world)
    (u32 : U32LibraryContracts world) :
    CharBigInAdapter (F := F) P cert plan world (.base .w32) where
  firChar := fun v ch => v = .lit (.nat ch.toNat)
  unwrapExpr := fun nm =>
    unicodeScalarCheckExpr
      (.call "UInt32::compact_field" (some [])
        [.call "UInt32::compact" (some []) [.var nm]])
  isPlain_unwrap := fun _ =>
    isPlainExpr_unicodeScalarCheckExpr (by simp [isPlainExpr, Lower.isPlainList])
  eval_unwrap := fun _ _ _ w _ _ _ hlk hbtvr ev => by
    cases hbtvr with | @w32 n _ hw =>
    have hnLt : n < natLimit := TypedGadgets.isU32Val_lt_natLimit hw
    obtain ⟨ext, ch, hchNat, hvCp⟩ :=
      evalExpr_unicodeScalarCheckExpr fc kbase (n := n)
        (fun v0 h0 evCF => by
          obtain ⟨vc, _, evC, calCF⟩ := evalExpr_call1_inv' evCF
          obtain ⟨vw, _, evV, calC⟩ := evalExpr_call1_inv' evC
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
          obtain ⟨rfl, rfl⟩ := u32.compact n _ _ _ _ hw calC
          obtain ⟨rfl, rfl⟩ := u32.compact_field _ _ _ _ calCF
          exact ⟨Heap.Extends.refl _, hnLt, rfl⟩)
        ev
    exact ⟨ext, ch, by rw [hchNat], hvCp⟩

/-- **`S5-09` Part 2 `ixvm.prim.str_utf8_encode` Corollary (Full Unicode Scalar `.nat bCh`)**:
Plugs `unicodeChar_bigInAdapter` directly into
`CodecBytesBoundSound.kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative` for ANY
codepoint bound `bCh` (including non-BMP `0x10000..0x10FFFF`). -/
theorem unicodeChar_str_utf8_encode_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {cpNm tlNm : String}
    {slope slack bCh : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some [])
        [unicodeScalarCheckExpr (.var cpNm), sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.base (.nat bCh), rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vTl (ch : Char) bs, sA.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat ch.toNat), vTl] =
          .ok (sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack := by
  have kw := KernelPrimSpec.kernelPrimWorld_of_check fc hchk
  exact CodecBytesBoundSound.kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative
    fc kw (unicodeChar_bigInAdapter fc kw.base) sA hct hwf hParam hRet
    (fun _ vTl ch bs hfc hfb => by subst hfc; exact hBody vTl ch bs hfb)

/-- **`S5-09` Part 2 `ixvm.prim.str_utf8_encode` Corollary (Full Unicode Scalar `.bigNat`)**:
Plugs `unicodeChar_bigInAdapter_bigNat` into `kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative`. -/
theorem unicodeChar_bigNat_str_utf8_encode_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {cpNm tlNm : String}
    {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some [])
        [unicodeScalarCheckExpr (.call "KernelPrim::klimbs_to_field" (some []) [.var cpNm]),
         sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vTl (ch : Char) bs, sA.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat ch.toNat), vTl] =
          .ok (sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack := by
  have kw := KernelPrimSpec.kernelPrimWorld_of_check fc hchk
  have kc := KernelPrimContracts.ofCheck fc hchk
  exact CodecBytesBoundSound.kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative
    fc kw (unicodeChar_bigInAdapter_bigNat fc kw.base kc) sA hct hwf hParam hRet
    (fun _ vTl ch bs hfc hfb => by subst hfc; exact hBody vTl ch bs hfb)

/-- Concrete UTF-8 encoding witnesses across all 4 UTF-8 byte lengths (1-byte ASCII, 2-byte Latin,
3-byte BMP including post-surrogate `U+E000`, and 4-byte non-BMP `U+1F600` & `U+10FFFF`) plus
explicit rejection of UTF-16 surrogates (`0xD800`, `0xDFFF`) and out-of-range (`0x110000`). -/
theorem unicodeScalar_range_and_utf8_witnesses :
    IsUnicodeScalar 0x41 ∧
    IsUnicodeScalar 0xE9 ∧
    IsUnicodeScalar 0x20AC ∧
    IsUnicodeScalar 0xE000 ∧
    IsUnicodeScalar 0x1F600 ∧
    IsUnicodeScalar 0x10FFFF ∧
    ¬ IsUnicodeScalar 0xD800 ∧
    ¬ IsUnicodeScalar 0xDFFF ∧
    ¬ IsUnicodeScalar 0x110000 ∧
    Ix.Kernel.primUtf8EncodePrepend 0x41 [] = [0x41] ∧
    Ix.Kernel.primUtf8EncodePrepend 0xE9 [] = [0xC3, 0xA9] ∧
    Ix.Kernel.primUtf8EncodePrepend 0x20AC [] = [0xE2, 0x82, 0xAC] ∧
    Ix.Kernel.primUtf8EncodePrepend 0x1F600 [] = [0xF0, 0x9F, 0x98, 0x80] ∧
    Ix.Kernel.primUtf8EncodePrepend 0x10FFFF [] = [0xF4, 0x8F, 0xBF, 0xBF] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end UnicodeCharAdapter

/-! ## Section 5: `S5-16` Compile-Time `#guard` Smoke Tests & Mechanical Axiom Fences -/

section CompileTimeGuardsAndAxioms

/-- Real `Aiur.Modules.prepare` smoke check for `S5-08`: runs `BoundLink.checkHelpersNoUserCalls`
on the elaborated `TypedLower.linkedProgram Goldilocks.F demoLp` containing `Prog::main0`
calling `Prog::f0`! -/
def smokeCheckBoundHelpersWithMain0 : String :=
  match Aiur.Modules.prepare (TypedLower.linkedProgram DemoF demoLp) ["Prog::main0"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    if checkHelpersNoUserCalls prep.environment.source then "ok"
    else "fail: checkHelpersNoUserCalls"


/-- Concrete `ParamsEntry.ParamsDesc` used to smoke-check `ParamsEntry.checkParamsReadersWorld`
on a real constructed `Generic.Source Goldilocks.F`. -/
def smokeParamsDesc : ParamsEntry.ParamsDesc :=
  { bytes := { dataId := 0, idxNil := 0, idxCons := 1, nilCtor := "C0_nil", consCtor := "C1_cons" }
    digest := { dataId := 1, idxMk := 2, mkCtor := "C2_mk", isPtr := false }
    bytesPair :=
      { dataId := 2, idxMk := 3, mkCtor := "C3_mk", isPtr := false,
        fstNeedsPtr := false, sndNeedsPtr := false }
    bytesList :=
      { dataId := 3, idxNil := 4, idxCons := 5, nilCtor := "C4_nil", consCtor := "C5_cons",
        isPtr := false, headNeedsPtr := false, tailNeedsPtr := true }
    tagsPair :=
      { dataId := 4, idxMk := 6, mkCtor := "C6_mk", isPtr := false,
        fstNeedsPtr := false, sndNeedsPtr := false }
    tagsList :=
      { dataId := 5, idxNil := 7, idxCons := 8, nilCtor := "C7_nil", consCtor := "C8_cons",
        isPtr := false, headNeedsPtr := false, tailNeedsPtr := true }
    params :=
      { dataId := 6, idxMk := 9, mkCtor := "C9_mk", isPtr := false,
        claimNeedsPtr := false, constsNeedsPtr := false, blobsNeedsPtr := false,
        rolesNeedsPtr := false, treesNeedsPtr := false, hintsNeedsPtr := false,
        adviceNeedsPtr := false } }

/-- Real `Generic.Source Goldilocks.F` containing all 6 generated `ParamsEntry` parameter-reader
helpers (plus `paramsEntryFn` calling `Prog::f0`). -/
def smokeParamsReadersSource : Aiur.Generic.Source DemoF :=
  let fns : List (Aiur.Generic.Function DemoF) :=
    (ParamsEntry.paramsEntryWithReaders smokeParamsDesc "params_main0" 0).map fun f =>
      { name := qualified f.name
        typeParams := []
        params := f.params
        result := f.result
        body := qualifyExprF DemoF f.body
        isInline := f.isInline }
  { program := { functions := fns, structs := [], enums := [] }
    tables := { functions := [] }
    tablesChecked := rfl }

-- Compile-time `#guard`: `ParamsEntry.checkParamsReadersWorld` returns `true` on a real
-- `Generic.Source Goldilocks.F` (and `BoundLink.checkHelpersNoUserCalls` also accepts
-- `Prog::params_main0` calling `Prog::f0`!).

/-- Real `Aiur.Modules.prepare` smoke check for `S5-16`: verifies `WitnessIO.checkStarkIOFunctions`,
`WitnessIO.checkKzgIOFunctions`, `WitnessIO.checkIxvmIOFunctions`, and table-checker structure
checks (`World.checkMap`, `World.checkNoFunction`, `World.checkTable` on `UInt8::sum_inputs` /
`UInt8::sum_bytes` and `UInt8` map wiring) on a full elaborated Goldilocks `Generic.Source`! -/
def smokeCheckWitnessIOAndTableStructure : String :=
  let entryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "Sq5Smoke"
        body := .definitions { program := {
          functions := [{
            name := "entry"
            params := [("ch", .field), ("idx", .field), ("len", .field)]
            result := .array .field 32
            isInline := false
            body := Lower.callE "IxVMIO::stream_to_addr32"
              [Lower.callE "IxVMIO::read_stream" [Lower.vE "ch", Lower.vE "idx", Lower.vE "len"]]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program DemoF :=
    (((((Aiur.Library.U32.source.append Aiur.Library.List.declarations).append
          Aiur.Library.Bytes.declarations).append WitnessIO.witnessIOModules).append
          WitnessIO.ixvmIOModule).append entryMod) |>.toField _
  match Aiur.Modules.prepare prog ["Sq5Smoke::entry"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !WitnessIO.checkStarkIOFunctions s then "fail: checkStarkIOFunctions"
    else if !WitnessIO.checkKzgIOFunctions s then "fail: checkKzgIOFunctions"
    else if !WitnessIO.checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
    else if !World.checkNoFunction s "UInt8::range_pair" then "fail: checkNoFunction range_pair"
    else if !World.checkNoFunction s "UInt8::raw_xor" then "fail: checkNoFunction raw_xor"
    else if !World.checkNoFunction s "UInt8::raw_sum_byte" then "fail: checkNoFunction raw_sum_byte"
    else if !World.checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" then "fail: checkMap range_pair"
    else if !World.checkMap s "UInt8::raw_xor" "UInt8::pair_inputs" "UInt8::pair_xors" then "fail: checkMap raw_xor"
    else if !World.checkMap s "UInt8::raw_sum_byte" "UInt8::sum_inputs" "UInt8::sum_bytes" then "fail: checkMap raw_sum_byte"
    else if !World.checkTable s "UInt8::sum_inputs"
        ((Aiur.Library.Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : DemoF)]) then "fail: checkTable sum_inputs"
    else if !World.checkTable s "UInt8::sum_bytes"
        ((Aiur.Library.Carry.rows 256 768).map fun (_, b) => .field (b : DemoF)) then "fail: checkTable sum_bytes"
    else "ok"


/-! ### Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.AiurBackend.BoundAdapters.boundLoweredWorld_nonvacuous_with_main0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundLoweredWorld_nonvacuous_with_main0

/-- info: 'IxCC.AiurBackend.BoundAdapters.typed_entry_backward_sound_bound_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_bound_nonvacuous

/-- info: 'IxCC.AiurBackend.BoundAdapters.wireByteList_streamInBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireByteList_streamInBridge

/-- info: 'IxCC.AiurBackend.BoundAdapters.wireByteList_blake3_hash_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireByteList_blake3_hash_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.BoundAdapters.wireByteList_blake3_hash_words_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireByteList_blake3_hash_words_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.BoundAdapters.unicodeChar_bigInAdapter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unicodeChar_bigInAdapter

/-- info: 'IxCC.AiurBackend.BoundAdapters.unicodeChar_str_utf8_encode_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unicodeChar_str_utf8_encode_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.BoundAdapters.dataByteListToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dataByteListToAddr32_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.streamToObjByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamToObjByteList_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.objByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objByteListToStream_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.objByteListToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objByteListToAddr32_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.streamToObjSpine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamToObjSpine_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.objSpineToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objSpineToStream_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.tailObjByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tailObjByteListToStream_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.tailObjByteListToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tailObjByteListToAddr32_sound

/-- info: 'IxCC.AiurBackend.BoundAdapters.objSpineToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objSpineToAddr32_sound

end CompileTimeGuardsAndAxioms

end IxCC.AiurBackend.BoundAdapters

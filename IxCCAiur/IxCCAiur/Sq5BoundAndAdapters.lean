import IxCCAiur.BoundSound
import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.WitnessIO
import IxCCAiur.ParamsEntrySound
import IxCCAiur.BigNatChainBridge
import IxCCAiur.IxVM.Wire

/-! # Square 5 Bound-World Non-Vacuity, Wire/Unicode Adapters & WitnessIO Contracts

Closes Square 5 findings `S5-08`, `S5-09`, and `S5-16`:

1. **Section 1 (`S5-08` — Non-Vacuous `BoundLoweredWorld` & Entrypoint Witness)**:
   Constructs a concrete lowered `Fir.Program` (`demoProg`) and `Generic.Source Goldilocks.F`
   (`demoSource`) containing `Prog::main0` calling `Prog::f0` (plus a non-user helper), proves
   `BoundLink.checkHelpersNoUserCalls demoSource = true`, constructively inhabits
   `BoundLink.BoundLoweredWorld`, and instantiates `BigNatChainBridge.typed_entry_backward_sound_bound`
   on an actual `EvalFn` derivation (`typed_entry_backward_sound_bound_nonvacuous`).
2. **Section 2 (`S5-09` Part 1 — `IxVM.Wire.ByteList` `StreamInBridge` & BLAKE3 Corollaries)**:
   Proves `eval_witnessDataByteListToStream_of_TVR` for ANY `DataByteListLayout` (both `.w8`
   and `.nat b` with `256 ≤ b`, matching `IxVM.Wire.ByteList`), constructs
   `wireByteList_streamInBridge` and `wireByteList_byteStreamBigAdapter`, and instantiates
   `blake3.hash` and `blake3.hash_words` without any `.w8`-only restriction.
3. **Section 3 (`S5-09` Part 2 — Full-Unicode `CharBigInAdapter` for `str_utf8_encode`)**:
   Defines `IsUnicodeScalar` (`0..0x10FFFF` excluding surrogates `0xD800..0xDFFF`), proves an
   in-circuit `unicodeScalarCheckExpr` guard using `UInt32::less_than_fields` + `assertEq`,
   and constructs `unicodeChar_bigInAdapter` (arbitrary `.base (.nat b)`),
   `unicodeChar_bigInAdapter_bigNat` (`.bigNat`), and `unicodeChar_bigInAdapter_u32` (`.base .w32`),
   covering all 1-, 2-, 3-, and 4-byte UTF-8 encodings including non-BMP `0x10000..0x10FFFF`.
4. **Section 4 (`S5-16` — Complete `EvalFn` / `EvalFnN` Contracts for `WitnessIO` `Obj`/`addr32`)**:
   Proves operational contracts for all remaining `WitnessIO` `Obj` and `addr32` adapters.
5. **Section 5 (`S5-16` — Compile-Time `#guard` Smoke Tests & Mechanical Axiom Fences)**:
   Runs `BoundLink.checkHelpersNoUserCalls`, `ParamsEntry.checkParamsReadersWorld`,
   `WitnessIO.checkStarkIOFunctions`, `WitnessIO.checkKzgIOFunctions`,
   `WitnessIO.checkIxvmIOFunctions`, and `World.checkTables` at compile time, and pins
   strictly `[propext, Classical.choice, Quot.sound]` on all headline theorems.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Sq5BoundAndAdapters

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
  lowered := demo_lowered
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

private theorem hasDoubleColon_dataName_local (d : Nat) :
    hasDoubleColon (dataName d).toList = false := by
  have hnd : ∀ n c, c ∈ Lower.natDigits n → c ≠ ':' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hc
      have hdig : ∀ k : Fin 10, Nat.digitChar k.1 ≠ ':' := by decide
      unfold Lower.natDigits at hc
      split at hc
      · simp only [List.mem_singleton] at hc; subst hc; exact hdig ⟨n, ‹_›⟩
      · rcases List.mem_append.mp hc with h1 | h2
        · exact ih (n / 10) (by omega) c h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hdig ⟨n % 10, Nat.mod_lt _ (by omega)⟩
  have go : ∀ l : List Char, (∀ c ∈ l, c ≠ ':') → hasDoubleColon l = false := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro h
      cases tl with
      | nil => rfl
      | cons b rest =>
        have ha : a ≠ ':' := h a (by simp)
        unfold hasDoubleColon
        have hba : (a == ':') = false := beq_false_of_ne ha
        simp only [hba, Bool.false_and, Bool.false_or]
        exact ih (fun c hc => h c (by simp [hc]))
  apply go
  simp only [dataName, String.toList_ofList, List.mem_cons]
  rintro c (rfl | hc)
  · decide
  · exact hnd d c hc

omit [Field F] [DecidableEq F] in
private theorem qualifyName_of_noDC {s : String} (h : hasDoubleColon s.toList = false) :
    qualifyName s = qualified s := by
  simp [qualifyName, h]

private theorem evalExprN_call0_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) []) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' nm [] h r h' := by
  cases ev with
  | call hlt ha hfn =>
    cases ha
    exact ⟨_, hlt, by simpa [instanceName, Instance.symbol] using hfn⟩

private theorem evalExprN_call1_inv' {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [e0]) h r h') :
    ∃ d' v0 h0, d' < d ∧ EvalExprN world d [] locals e0 h v0 h0 ∧
      EvalFnN world d' nm [v0] h0 r h' := by
  cases ev with
  | call hlt ha hfn =>
    cases ha with | cons h0 t0 =>
    cases t0
    exact ⟨_, _, _, hlt, h0, by simpa [instanceName, Instance.symbol] using hfn⟩

private theorem evalExprN_call2_inv' {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h0 h1, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h0 ∧
      EvalExprN world d [] locals e1 h0 v1 h1 ∧
      EvalFnN world d' nm [v0, v1] h1 r h' := by
  cases ev with
  | call hlt ha hfn =>
    cases ha with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1
    exact ⟨_, _, _, _, _, hlt, h0, h1, by simpa [instanceName, Instance.symbol] using hfn⟩

private theorem evalExprN_call3_inv' {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h0 h1 h2, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h0 ∧
      EvalExprN world d [] locals e1 h0 v1 h1 ∧
      EvalExprN world d [] locals e2 h1 v2 h2 ∧
      EvalFnN world d' nm [v0, v1, v2] h2 r h' := by
  cases ev with
  | call hlt ha hfn =>
    cases ha with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    exact ⟨_, _, _, _, _, _, _, hlt, h0, h1, h2, by simpa [instanceName, Instance.symbol] using hfn⟩

private theorem evalExprN_call5_inv' {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [e0, e1, e2, e3, e4]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 h0 h1 h2 h3 h4, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h0 ∧
      EvalExprN world d [] locals e1 h0 v1 h1 ∧
      EvalExprN world d [] locals e2 h1 v2 h2 ∧
      EvalExprN world d [] locals e3 h2 v3 h3 ∧
      EvalExprN world d [] locals e4 h3 v4 h4 ∧
      EvalFnN world d' nm [v0, v1, v2, v3, v4] h4 r h' := by
  cases ev with
  | call hlt ha hfn =>
    cases ha with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3 with | cons h4 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, h0, h1, h2, h3, h4,
      by simpa [instanceName, Instance.symbol] using hfn⟩

omit [DecidableEq F] in
private theorem tvr_dataByteList_step_inv {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    {h : Heap F} {fv : IxCC.Fir.Val} {w : SourceValue F}
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv w) :
    (∃ c : CtorInfo, c.key = cNil.key ∧ fv = .ctor c [] ∧
      w = .construct (dataQName dByte) (ctorNameOf idxNil cNil.key) []) ∨
    (∃ (c : CtorInfo) (n : Nat) (tlFv : IxCC.Fir.Val) (addr : Nat) (tlW : SourceValue F),
      c.key = cCons.key ∧ n < natLimit ∧
      fv = .ctor c [.lit (.nat n), tlFv] ∧
      h[addr]? = some tlW ∧
      tlW.type = .enum (dataQName dByte) ∧
      w = .construct (dataQName dByte) (ctorNameOf idxCons cCons.key)
        [.field (n : F), .ptr (.enum (dataQName dByte)) addr] ∧
      TVR P cert (scanFeatures P) h (.data dByte) tlFv tlW) := by
  cases htvr with
  | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
  | @dataVal _ D' c' fl' idx' e' fs ws _ hD' hct' atIdx' keyEq' _ _ hfs =>
    rw [L.hdata, Option.some.injEq] at hD'
    subst hD'
    rcases L.hTwoCtors c'.key fl' hct' with ⟨hkNil, hflNil⟩ | ⟨hkCons, hflCons⟩
    · subst hflNil
      cases hfs
      have hidx : idx' = idxNil :=
        hCtorIdxInj idx' idxNil e' eNil atIdx' L.atNil (keyEq'.trans (hkNil.trans L.keyNil.symm))
      subst hidx
      exact Or.inl ⟨c', hkNil, rfl, by rw [hkNil]⟩
    · subst hflCons
      cases hfs with
      | consPtr hp _ _ _ =>
        rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
        · rw [h8] at hp; cases hp
        · rw [hNat] at hp; cases hp
      | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
        cases hTl with
        | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
        | @consPtr _ _ _ tlFv _ addr tlW _ _ hat hTailTVR hNil =>
          cases hNil
          have hHdNat : ∃ n : Nat, n < natLimit ∧ vHd = .lit (.nat n) ∧ wHd = .field (n : F) := by
            rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
            · rw [h8] at hHd
              cases hHd with | @w8 n hn =>
              exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
            · rw [hNat] at hHd
              cases hHd with | @nat _ n hlt =>
              exact ⟨n, lt_of_lt_of_le hlt (Nat.min_le_right _ _), rfl, rfl⟩
          obtain ⟨n, hnLt, rfl, rfl⟩ := hHdNat
          rw [L.hTailRep] at hTailTVR
          have hidx : idx' = idxCons :=
            hCtorIdxInj idx' idxCons e' eCons atIdx' L.atCons (keyEq'.trans (hkCons.trans L.keyCons.symm))
          have hTlTy : tlW.type = .enum (dataQName dByte) := by
            cases hTailTVR with
            | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
            | dataVal _ _ _ _ _ _ _ _ => simp
          refine Or.inr ⟨c', n, tlFv, addr, tlW, hkCons, hnLt, rfl, hat, hTlTy, ?_, hTailTVR⟩
          rw [hidx, hkCons, hTlTy]

private theorem evalExprN_match_tvr_dataByteList_inv {P : Program} {cert : ShapeCert}
    {world : World F} {d : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    {locals : Environment F Nat} {scrut eNilArm eConsArm : Aiur.Generic.Expr F}
    {bVar rVar : String} {fv : IxCC.Fir.Val} {v r : SourceValue F} {h h' : Heap F}
    (hScrut : ∀ v' h1, EvalExprN world d [] locals scrut h v' h1 → v' = v ∧ h1 = h)
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv v)
    (ev : EvalExprN world d [] locals
      (.matchValue scrut
        [(.construct (.named (dataQName dByte) []) (ctorNameOf idxNil cNil.key) [], eNilArm),
         (.construct (.named (dataQName dByte) []) (ctorNameOf idxCons cCons.key)
            [.bind bVar, .bind rVar], eConsArm)])
      h r h') :
    (∃ c : CtorInfo, c.key = cNil.key ∧ fv = .ctor c [] ∧
      EvalExprN world d [] locals eNilArm h r h') ∨
    (∃ (c : CtorInfo) (n : Nat) (tlFv : IxCC.Fir.Val) (addr : Nat) (tlW : SourceValue F),
      c.key = cCons.key ∧ n < natLimit ∧
      fv = .ctor c [.lit (.nat n), tlFv] ∧
      h[addr]? = some tlW ∧
      tlW.type = .enum (dataQName dByte) ∧
      TVR P cert (scanFeatures P) h (.data dByte) tlFv tlW ∧
      EvalExprN world d []
        ((bVar, .field (n : F)) :: (rVar, .ptr (.enum (dataQName dByte)) addr) :: locals)
        eConsArm h r h') := by
  obtain ⟨vS, h1, _, _, evS, hsel, evArm⟩ := evalExprN_match_inv' ev
  obtain ⟨rfl, rfl⟩ := hScrut vS h1 evS
  have hctor : constructorName [] (.named (dataQName dByte) []) = dataQName dByte := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  rcases tvr_dataByteList_step_inv L hCtorIdxInj htvr with
    ⟨c, hkNil, rfl, rfl⟩ | ⟨c, n, tlFv, addr, tlW, hkCons, hnLt, rfl, hat, hTlTy, rfl, hTlTVR⟩
  · rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
    · simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false,
        List.length_nil, Bool.or_false] at hm
      split at hm
      · simp at hm
      · simp [matchListWith] at hm; subst hm
        exact Or.inl ⟨c, hkNil, rfl, by simpa using evArm⟩
    · exfalso
      rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hm2
      · exact Blake3Spec.selectArm_nil_inv hsel3
  · rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, hctor] at hm1
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
      · simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false,
          List.length_cons, List.length_nil, Bool.or_false] at hm2
        split at hm2
        · simp at hm2
        · simp [matchListWith, matchPatternWith] at hm2
          subst hm2
          exact Or.inr ⟨c, n, tlFv, addr, tlW, hkCons, hnLt, rfl, hat, hTlTy, hTlTVR, by simpa using evArm⟩
      · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3

private theorem evalExprN_load_tvr_dataByteList_inv {P : Program} {cert : ShapeCert}
    {world : World F} {d : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    {locals : Environment F Nat} {eNilArm eConsArm : Aiur.Generic.Expr F}
    {rName bVar rVar : String} {addr : Nat} {tlFv : IxCC.Fir.Val} {tlW r : SourceValue F}
    {h h' : Heap F}
    (hlk : locals.find? (·.1 == rName) = some (rName, .ptr (.enum (dataQName dByte)) addr))
    (hat : h[addr]? = some tlW) (hTlTy : tlW.type = .enum (dataQName dByte))
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) tlFv tlW)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load (.var rName))
        [(.construct (.named (dataQName dByte) []) (ctorNameOf idxNil cNil.key) [], eNilArm),
         (.construct (.named (dataQName dByte) []) (ctorNameOf idxCons cCons.key)
            [.bind bVar, .bind rVar], eConsArm)])
      h r h') :
    (∃ c : CtorInfo, c.key = cNil.key ∧ tlFv = .ctor c [] ∧
      EvalExprN world d [] locals eNilArm h r h') ∨
    (∃ (c : CtorInfo) (n : Nat) (tlFv' : IxCC.Fir.Val) (addr' : Nat) (tlW' : SourceValue F),
      c.key = cCons.key ∧ n < natLimit ∧
      tlFv = .ctor c [.lit (.nat n), tlFv'] ∧
      h[addr']? = some tlW' ∧
      tlW'.type = .enum (dataQName dByte) ∧
      TVR P cert (scanFeatures P) h (.data dByte) tlFv' tlW' ∧
      EvalExprN world d []
        ((bVar, .field (n : F)) :: (rVar, .ptr (.enum (dataQName dByte)) addr') :: locals)
        eConsArm h r h') := by
  refine evalExprN_match_tvr_dataByteList_inv L hCtorIdxInj (fun v' h1 evL => ?_) htvr ev
  obtain ⟨vPtr, evV, hload⟩ := evalExprN_load_inv evL
  obtain ⟨hfl, rfl⟩ := evalExprN_var_inv evV
  rw [hlk, Option.some.injEq, Prod.mk.injEq] at hfl
  obtain ⟨_, rfl⟩ := hfl
  simp [loadValue, hat, hTlTy] at hload
  exact ⟨hload.symm, rfl⟩

private theorem eval_witnessDataByteListToStream_of_TVR_N {P : Program} {cert : ShapeCert}
    {world : World F} (fc : FieldCompatible F) (hix : IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody L.toWitnessDesc))) :
    ∀ (depth : Nat) {fv : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F},
      TVR P cert (scanFeatures P) h (.data dByte) fv w →
      EvalFnN world depth (qualified (dataByteListToStreamName L.toWitnessDesc)) [w] h r h' →
      Heap.Extends h h' ∧
      ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧ ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro fv w r h h' htvr evN
    have hplain : isPlainExpr (qualifyExprF F (dataByteListToStreamBody L.toWitnessDesc)) = true := by
      rw [isPlainExpr_qualifyExprF]
      exact WitnessIO.isPlainExpr_dataByteListToStreamBody L.toWitnessDesc
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hno : hasDoubleColon (dataName dByte).toList = false := hasDoubleColon_dataName_local dByte
    have hqD : qualifyName L.toWitnessDesc.enumName = dataQName dByte := by
      simp [DataByteListLayout.toWitnessDesc, dataQName, qualifyName, hno]
    have hqSelf : qualifyName (dataByteListToStreamName L.toWitnessDesc) =
        qualified (dataByteListToStreamName L.toWitnessDesc) :=
      qualifyName_of_noDC hNoColFn
    have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
    have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
    have hqCons2 : qualifyName "IxVMIO::stream_cons2" = "IxVMIO::stream_cons2" := rfl
    have hqCons4 : qualifyName "IxVMIO::stream_cons4" = "IxVMIO::stream_cons4" := rfl
    simp only [dataByteListToStreamBody, Lower.matchE, Lower.callE, Lower.vE,
      qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, Option.map_some, hqD, hqSelf,
      hqNil, hqCons, hqCons2, hqCons4] at body
    have hEqByte : ∀ (n : Nat) (b' : UInt8), n < natLimit → (n : F) = (b'.toNat : F) → n = b'.toNat :=
      fun n b' hn hEq => fc.natCast_inj56 hn (lt_trans b'.toNat_lt (by decide)) hEq
    -- Match level 0 (`xs`)
    rcases evalExprN_match_tvr_dataByteList_inv L hCtorIdxInj
      (fun v' h1 evV => by
        obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV; simp at hl; exact ⟨hl.symm, rfl⟩)
      htvr body with
      ⟨c0, hk0, rfl, ev0⟩ | ⟨c0, n0, tl1, a1, w1, hk0, hn0, rfl, hat1, hty1, htvr1, ev1⟩
    · obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv ev0
      obtain ⟨ext, hs⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
      exact ⟨ext, [], .nil hk0, hs⟩
    · -- Match level 1 (`*r1`)
      rcases evalExprN_load_tvr_dataByteList_inv L hCtorIdxInj (by simp) hat1 hty1 htvr1 ev1 with
        ⟨c1, hk1, rfl, ev1Nil⟩ | ⟨c1, n1, tl2, a2, w2, hk1, hn1, rfl, hat2, hty2, htvr2, ev2⟩
      · obtain ⟨_, _, _, _, _, _, evB0, evNilC, evCons⟩ := evalExprN_call2_inv' ev1Nil
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
        obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv evNilC
        obtain ⟨ext0, hNilS⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
        obtain ⟨ext1, b0, hb0, hStr⟩ := ixvmIo_stream_cons_sound hix hNilS evCons.toEvalFn
        have hn0Eq := hEqByte n0 b0 hn0 (Value.field.inj hb0)
        exact ⟨ext0.trans ext1, [b0], by rw [hn0Eq]; exact .cons hk0 (.nil hk1), hStr⟩
      · -- Match level 2 (`*r2`)
        rcases evalExprN_load_tvr_dataByteList_inv L hCtorIdxInj (by simp) hat2 hty2 htvr2 ev2 with
          ⟨c2, hk2, rfl, ev2Nil⟩ | ⟨c2, n2, tl3, a3, w3, hk2, hn2, rfl, hat3, hty3, htvr3, ev3⟩
        · obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evNilC, evC2⟩ := evalExprN_call3_inv' ev2Nil
          obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evB1; simp at hl1; subst hl1
          obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv evNilC
          obtain ⟨ext0, hNilS⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
          obtain ⟨ext1, b0, b1, hb0, hb1, hStr⟩ := ixvmIo_stream_cons2_sound hix hNilS evC2.toEvalFn
          have hn0Eq := hEqByte n0 b0 hn0 (Value.field.inj hb0)
          have hn1Eq := hEqByte n1 b1 hn1 (Value.field.inj hb1)
          exact ⟨ext0.trans ext1, [b0, b1],
            by rw [hn0Eq, hn1Eq]; exact .cons hk0 (.cons hk1 (.nil hk2)), hStr⟩
        · -- Match level 3 (`*r3`)
          rcases evalExprN_load_tvr_dataByteList_inv L hCtorIdxInj (by simp) hat3 hty3 htvr3 ev3 with
            ⟨c3, hk3, rfl, ev3Nil⟩ | ⟨c3, n3, tl4, a4, w4, hk3, hn3, rfl, hat4, hty4, htvr4, ev4⟩
          · obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evC1C, evC2⟩ := evalExprN_call3_inv' ev3Nil
            obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evB1; simp at hl1; subst hl1
            obtain ⟨_, _, _, _, _, _, evB2, evNilC, evC1⟩ := evalExprN_call2_inv' evC1C
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evB2; simp at hl2; subst hl2
            obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv evNilC
            obtain ⟨ext0, hNilS⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
            obtain ⟨ext1, b2, hb2, hStr1⟩ := ixvmIo_stream_cons_sound hix hNilS evC1.toEvalFn
            obtain ⟨ext2, b0, b1, hb0, hb1, hStr2⟩ := ixvmIo_stream_cons2_sound hix hStr1 evC2.toEvalFn
            have hn0Eq := hEqByte n0 b0 hn0 (Value.field.inj hb0)
            have hn1Eq := hEqByte n1 b1 hn1 (Value.field.inj hb1)
            have hn2Eq := hEqByte n2 b2 hn2 (Value.field.inj hb2)
            exact ⟨(ext0.trans ext1).trans ext2, [b0, b1, b2],
              by rw [hn0Eq, hn1Eq, hn2Eq]; exact .cons hk0 (.cons hk1 (.cons hk2 (.nil hk3))), hStr2⟩
          · -- 4 bytes + recursive tail (`*r4`)
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
              evB0, evB1, evB2, evB3, evRecC, evC4⟩ := evalExprN_call5_inv' ev4
            obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evB1; simp at hl1; subst hl1
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evB2; simp at hl2; subst hl2
            obtain ⟨hl3, rfl⟩ := evalExprN_var_inv evB3; simp at hl3; subst hl3
            obtain ⟨d', v4, _, hlt, evLoad4, evRecFn⟩ := evalExprN_call1_inv' evRecC
            obtain ⟨vPtr4, evR4, hload4⟩ := evalExprN_load_inv evLoad4
            obtain ⟨hl4, rfl⟩ := evalExprN_var_inv evR4; simp at hl4; subst hl4
            simp [loadValue, hat4, hty4] at hload4; subst hload4
            obtain ⟨extTl, restBs, hFirTl, hStrTl⟩ := ih d' hlt htvr4 evRecFn
            obtain ⟨extC4, b0, b1, b2, b3, hb0, hb1, hb2, hb3, hStr⟩ :=
              ixvmIo_stream_cons4_sound hix hStrTl evC4.toEvalFn
            have hn0Eq := hEqByte n0 b0 hn0 (Value.field.inj hb0)
            have hn1Eq := hEqByte n1 b1 hn1 (Value.field.inj hb1)
            have hn2Eq := hEqByte n2 b2 hn2 (Value.field.inj hb2)
            have hn3Eq := hEqByte n3 b3 hn3 (Value.field.inj hb3)
            refine ⟨extTl.trans extC4, b0 :: b1 :: b2 :: b3 :: restBs, ?_, hStr⟩
            rw [hn0Eq, hn1Eq, hn2Eq, hn3Eq]
            exact .cons hk0 (.cons hk1 (.cons hk2 (.cons hk3 hFirTl)))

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
    fc hchk (unicodeChar_bigInAdapter fc kw.base) sA hct hwf hParam hRet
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
    fc hchk (unicodeChar_bigInAdapter_bigNat fc kw.base kc) sA hct hwf hParam hRet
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

/-! ## Section 4: `S5-16` Complete `EvalFn` / `EvalFnN` Contracts for `WitnessIO` `Obj` & `addr32` Adapters -/

section WitnessIOObjAndAddr32

variable {F : Type} [Field F] [DecidableEq F]

/-- Canonical `Obj::N(b)` boxed byte value for `b : UInt8`. -/
abbrev objByteVal (b : UInt8) : SourceValue F :=
  .construct objQName "N" [.field (b.toNat : F)]

/-- `Obj`-headed monomorphic byte list (`D<id>::nil () | D<id>::cons (Obj::N(b), &D<id>)`). -/
inductive ObjByteListRel (enumName nilCtor consCtor : String) (h : Heap F) :
    List UInt8 → SourceValue F → Prop where
  | nil : ObjByteListRel enumName nilCtor consCtor h [] (.construct enumName nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {addr : Nat} {tailVal : SourceValue F}
      (atAddr : h[addr]? = some tailVal)
      (tail : ObjByteListRel enumName nilCtor consCtor h bs tailVal) :
      ObjByteListRel enumName nilCtor consCtor h (b :: bs)
        (.construct enumName consCtor [objByteVal b, .ptr (.enum enumName) addr])

omit [DecidableEq F] in
theorem ObjByteListRel.mono {enumName nilCtor consCtor : String}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {bs : List UInt8} {w : SourceValue F},
      ObjByteListRel enumName nilCtor consCtor h₁ bs w →
      ObjByteListRel enumName nilCtor consCtor h₂ bs w
  | _, _, .nil => .nil
  | _, _, .cons hat htl => .cons (ext.getElem?_eq hat) (ObjByteListRel.mono ext htl)

omit [DecidableEq F] in
theorem ObjByteListRel.type_eq {enumName nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {w : SourceValue F}
    (hr : ObjByteListRel enumName nilCtor consCtor h bs w) :
    w.type = .enum enumName := by
  cases hr <;> simp

/-- Full `Obj`-spine byte list (`Obj::nil () | Obj::cons (&Obj::N(b), &Obj)`). -/
inductive ObjSpineRel (nilCtor consCtor : String) (h : Heap F) :
    List UInt8 → SourceValue F → Prop where
  | nil : ObjSpineRel nilCtor consCtor h [] (.construct objQName nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {pB pR : Nat} {tailVal : SourceValue F}
      (atB : h[pB]? = some (objByteVal b))
      (atR : h[pR]? = some tailVal)
      (tail : ObjSpineRel nilCtor consCtor h bs tailVal) :
      ObjSpineRel nilCtor consCtor h (b :: bs)
        (.construct objQName consCtor [.ptr (.enum objQName) pB, .ptr (.enum objQName) pR])

omit [DecidableEq F] in
theorem ObjSpineRel.mono {nilCtor consCtor : String}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {bs : List UInt8} {w : SourceValue F},
      ObjSpineRel nilCtor consCtor h₁ bs w →
      ObjSpineRel nilCtor consCtor h₂ bs w
  | _, _, .nil => .nil
  | _, _, .cons atB atR htl =>
    .cons (ext.getElem?_eq atB) (ext.getElem?_eq atR) (ObjSpineRel.mono ext htl)

omit [DecidableEq F] in
theorem ObjSpineRel.type_eq {nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {w : SourceValue F}
    (hr : ObjSpineRel nilCtor consCtor h bs w) :
    w.type = .enum objQName := by
  cases hr <;> simp

/-- Outer `D<id>` byte list with `Obj`-spine tail (`headIsObj` selects `Obj::N(b)` vs `Field`). -/
inductive TailObjByteListRel (enumName nilCtor consCtor : String) (headIsObj : Bool)
    (h : Heap F) : List UInt8 → SourceValue F → Prop where
  | nil : TailObjByteListRel enumName nilCtor consCtor headIsObj h []
      (.construct enumName nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {tailVal : SourceValue F}
      (tail : ObjSpineRel nilCtor consCtor h bs tailVal) :
      TailObjByteListRel enumName nilCtor consCtor headIsObj h (b :: bs)
        (.construct enumName consCtor
          [if headIsObj then objByteVal b else .field (b.toNat : F), tailVal])

/-! ### Shared Local Inversion Helpers for `WitnessIO` `Obj` & `addr32` Adapters -/

private def addrByteVarLocal (i : Nat) : String :=
  String.ofList ('_' :: 'b' :: Lower.natDigits i)

private def addrRestVarLocal (i : Nat) : String :=
  String.ofList ('_' :: 'r' :: Lower.natDigits i)

private def addrPtrByteVarLocal (i : Nat) : String :=
  String.ofList ('_' :: 'p' :: 'b' :: Lower.natDigits i)

private def addrPtrRestVarLocal (i : Nat) : String :=
  String.ofList ('_' :: 'p' :: 'r' :: Lower.natDigits i)

omit [Field F] [DecidableEq F] in
private theorem natDigits_inj_local {i j : Nat} (h : Lower.natDigits i = Lower.natDigits j) :
    i = j :=
  Lower.localName_inj (by unfold Lower.localName; rw [h])

omit [Field F] [DecidableEq F] in
private theorem addrByteVarLocal_inj {i j : Nat}
    (h : addrByteVarLocal i = addrByteVarLocal j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [addrByteVarLocal, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj_local h1

omit [Field F] [DecidableEq F] in
private theorem addrByteVarLocal_ne_rest (i j : Nat) :
    addrByteVarLocal i ≠ addrRestVarLocal j := by
  intro h
  have h1 := congrArg String.toList h
  simp [addrByteVarLocal, addrRestVarLocal, String.toList_ofList] at h1

omit [Field F] [DecidableEq F] in
private theorem addrByteVarLocal_ne_ptrByte (i j : Nat) :
    addrByteVarLocal i ≠ addrPtrByteVarLocal j := by
  intro h
  have h1 := congrArg String.toList h
  simp [addrByteVarLocal, addrPtrByteVarLocal, String.toList_ofList] at h1

omit [Field F] [DecidableEq F] in
private theorem addrByteVarLocal_ne_ptrRest (i j : Nat) :
    addrByteVarLocal i ≠ addrPtrRestVarLocal j := by
  intro h
  have h1 := congrArg String.toList h
  simp [addrByteVarLocal, addrPtrRestVarLocal, String.toList_ofList] at h1

omit [Field F] [DecidableEq F] in
private theorem addrPtrByteVarLocal_ne_ptrRest (i j : Nat) :
    addrPtrByteVarLocal i ≠ addrPtrRestVarLocal j := by
  intro h
  have h1 := congrArg String.toList h
  simp [addrPtrByteVarLocal, addrPtrRestVarLocal, String.toList_ofList] at h1

private theorem evalExpr_array_addrByteVars_inv {world : World F}
    {locals : Environment F Nat} {bs : List UInt8} (hlen : bs.length = 32)
    (hbind : ∀ i (hi : i < 32),
      locals.find? (·.1 == addrByteVarLocal i) =
        some (addrByteVarLocal i, .field ((bs[i]'(by omega)).toNat : F)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.array ((List.range 32).map fun i => .var (addrByteVarLocal i))) h r h') :
    r = .tuple (bs.map fun b => .field (b.toNat : F)) ∧ h' = h := by
  cases ev with
  | array hargs =>
    have go : ∀ (k : Nat), k ≤ 32 → ∀ (vs : List (SourceValue F)) (h0 h1 : Heap F),
        EvalArgs world [] locals
          (((List.range 32).drop k).map fun i => .var (addrByteVarLocal i)) h0 vs h1 →
        vs = (bs.drop k).map (fun b => .field (b.toNat : F)) ∧ h1 = h0 := by
      intro k hk
      induction hk_rem : 32 - k generalizing k with
      | zero =>
        intro vs h0 h1 ha
        have hk32 : k = 32 := by omega
        subst hk32
        have hdropR : (List.range 32).drop 32 = [] := by simp
        have hdropB : bs.drop 32 = [] := by rw [List.drop_eq_nil_iff, hlen]
        rw [hdropR, List.map_nil] at ha
        rw [hdropB, List.map_nil]
        cases ha; exact ⟨rfl, rfl⟩
      | succ rem ih =>
        intro vs h0 h1 ha
        have hkLt : k < 32 := by omega
        have hdropR : (List.range 32).drop k = k :: (List.range 32).drop (k + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp
        rw [hdropR, List.map_cons] at ha
        cases ha with | cons evK haRest =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hbind k hkLt) evK
        obtain ⟨rfl, rfl⟩ := ih (k + 1) (by omega) (by omega) _ _ _ haRest
        have hdropB : bs.drop k = (bs[k]'(by omega)) :: bs.drop (k + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hdropB, List.map_cons]
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := go 0 (Nat.zero_le _) _ _ _ (by simpa using hargs)
    exact ⟨by simp, rfl⟩

private theorem evalExpr_let_objNat_inv {world : World F} {locals : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.construct (.named objQName []) "N" [.bind x]) e b) h r h') :
    ∃ v hm, EvalExpr world [] locals e h (.construct objQName "N" [v]) hm ∧
      EvalExpr world [] ((x, v) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | construct en cn fs =>
      have hctor : constructorName [] (.named objQName []) = objQName := by
        simp [constructorName, Generic.Ty.toCore, Instance.symbol]
      simp only [World.matchPattern, matchPatternWith, hctor] at hm
      split at hm
      · simp at hm
      · rename_i hneg
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hneg
        obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hneg
        rcases fs with _ | ⟨v0, _ | _⟩
        · simp at hlen
        · simp [matchListWith, matchPatternWith] at hm
          subst hm; exact ⟨v0, _, hv, hb⟩
        · simp at hlen
    | field _ | tuple _ | ptr _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_objNat_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.letValue (.construct (.named objQName []) "N" [.bind x]) e b) h r h') :
    ∃ v hm, EvalExprN world d [] locals e h (.construct objQName "N" [v]) hm ∧
      EvalExprN world d [] ((x, v) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | construct en cn fs =>
      have hctor : constructorName [] (.named objQName []) = objQName := by
        simp [constructorName, Generic.Ty.toCore, Instance.symbol]
      simp only [World.matchPattern, matchPatternWith, hctor] at hm
      split at hm
      · simp at hm
      · rename_i hneg
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hneg
        obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hneg
        rcases fs with _ | ⟨v0, _ | _⟩
        · simp at hlen
        · simp [matchListWith, matchPatternWith] at hm
          subst hm; exact ⟨v0, _, hv, hb⟩
        · simp at hlen
    | field _ | tuple _ | ptr _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple3_inv' {world : World F} {d : Nat}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExprN world d [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExprN world d [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_step_branch_inv' {world : World F} {d : Nat}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {sVar hVar bVar rVar : String}
    {eNil eCons : Aiur.Generic.Expr F} {bs : List UInt8} {sPtr r : SourceValue F}
    {h h' : Heap F}
    (hlk : locals.find? (·.1 == sVar) = some (sVar, sPtr))
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalExprN world d [] locals
      (.letValue (.tuple [.bind hVar, .bind bVar, .bind rVar])
        (.call "IxVMIO::stream_step" (some []) [.var sVar])
        (.matchValue (.var hVar) [(.literal (0 : F), eNil), (.wildcard, eCons)]))
      h r h') :
    match bs with
    | [] => EvalExprN world d [] ((hVar, .field (0 : F)) :: (bVar, .field (0 : F)) :: (rVar, sPtr) :: locals) eNil h r h'
    | b :: rest =>
      ∃ tailPtr, ByteStreamRel h rest tailPtr ∧
        EvalExprN world d [] ((hVar, .field (1 : F)) :: (bVar, .field (b.toNat : F)) :: (rVar, tailPtr) :: locals) eCons h r h' := by
  obtain ⟨vh, vb, vr, hm, evStep, evMatch⟩ := evalExprN_let_tuple3_inv' ev
  obtain ⟨_, vs, _, _, evSV, calStep⟩ := evalExprN_call1_inv' evStep
  obtain ⟨hls, rfl⟩ := evalExprN_var_inv evSV
  rw [hlk, Option.some.injEq, Prod.mk.injEq] at hls
  obtain ⟨_, rfl⟩ := hls
  have hstep := ixvmIo_stream_step_sound hix hbs calStep.toEvalFn
  obtain ⟨vscr, _, _, _, evH, hsel, evArm⟩ := evalExprN_match_inv' evMatch
  obtain ⟨hlh, rfl⟩ := evalExprN_var_inv evH
  simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlh
  obtain ⟨_, rfl⟩ := hlh
  cases bs with
  | nil =>
    obtain ⟨rfl, hrEq⟩ := hstep
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrEq
    obtain ⟨rfl, rfl, rfl⟩ := hrEq
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hneq, _⟩
    · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm0
      subst hm0
      simpa using evArm
    · exfalso
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hneq
  | cons b rest =>
    obtain ⟨rfl, tailPtr, hrEq, hTail⟩ := hstep
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrEq
    obtain ⟨rfl, rfl, rfl⟩ := hrEq
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, _⟩ | ⟨_, hsel2⟩
    · exfalso
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm1, rfl⟩ | ⟨_, hsel3⟩
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hm1
        subst hm1
        exact ⟨vr, hTail, by simpa using evArm⟩
      · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3

omit [DecidableEq F] in
private theorem u8_eq_of_field_eq' (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {b b' : UInt8} (h : Value.field (b.toNat : F) = (Value.field (b'.toNat : F) : SourceValue F)) :
    b = b' := by
  have hnat := hInj b.toNat b'.toNat b.toNat_lt b'.toNat_lt (Value.field.inj h)
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

private theorem hasDoubleColon_objName : hasDoubleColon Lower.objName.toList = false := by decide

private theorem qualifyName_objName : qualifyName Lower.objName = objQName := by
  decide

omit [Field F] in
private theorem matchPattern_ctor0_inv {world : World F} {h : Heap F}
    {en cn : String} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (.construct (.named en []) cn []) (.construct en cn []) = .ok (some bs)) :
    bs = [] := by
  have hctor : constructorName [] (.named en []) = en := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false,
    List.length_nil, Bool.or_false] at hm
  split at hm
  · simp at hm
  · simp [matchListWith, bind, Except.bind, pure, Except.pure] at hm
    exact hm

omit [Field F] in
private theorem matchPattern_ctor2_inv {world : World F} {h : Heap F}
    {en cn x y : String} {vx vy : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (.construct (.named en []) cn [.bind x, .bind y])
      (.construct en cn [vx, vy]) = .ok (some bs)) :
    bs = [(x, vx), (y, vy)] := by
  have hctor : constructorName [] (.named en []) = en := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false,
    List.length_cons, List.length_nil, Bool.or_false] at hm
  split at hm
  · simp at hm
  · simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
    exact hm.symm

omit [Field F] in
private theorem matchPattern_ctor2_objNat_inv {world : World F} {h : Heap F}
    {en cn x y : String} {vb vy : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h
      (.construct (.named en []) cn [.construct (.named objQName []) "N" [.bind x], .bind y])
      (.construct en cn [.construct objQName "N" [vb], vy]) = .ok (some bs)) :
    bs = [(x, vb), (y, vy)] := by
  have hctorE : constructorName [] (.named en []) = en := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hctorO : constructorName [] (.named objQName []) = objQName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  simp only [World.matchPattern, matchPatternWith, hctorE, bne_self_eq_false,
    List.length_cons, List.length_nil, Bool.or_false] at hm
  split at hm
  · simp at hm
  · simp [matchListWith, matchPatternWith, hctorO, bind, Except.bind, pure, Except.pure] at hm
    exact hm.symm

omit [Field F] in
private theorem matchPattern_ctor_mismatch {world : World F} {h : Heap F}
    {en cn₁ cn₂ : String} {ps : List (Aiur.Generic.Pattern F)} {vs : List (SourceValue F)}
    {bs : Environment F Nat} (hne : cn₁ ≠ cn₂)
    (hm : world.matchPattern [] h (.construct (.named en []) cn₁ ps) (.construct en cn₂ vs) = .ok (some bs)) :
    False := by
  have hctor : constructorName [] (.named en []) = en := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hneB : (cn₂ != cn₁) = true := bne_iff_ne.mpr hne.symm
  simp [World.matchPattern, matchPatternWith, hctor, hneB] at hm

/-! ### 4.1 `dataByteListToAddr32_sound` (`WitnessIO.dataByteListToAddr32Body`) -/

private def dataByteListToAddr32AuxLocal (d : DataByteListDesc) : Nat → Lower.Expr → Lower.Expr
  | 0, cur =>
    .letValue (.construct (.named d.enumName []) d.nilCtor []) cur <|
    .array ((List.range 32).map fun i => Lower.vE (addrByteVarLocal i))
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (.construct (.named d.enumName []) d.consCtor
        [.bind (addrByteVarLocal idx), .bind (addrRestVarLocal idx)]) cur <|
    dataByteListToAddr32AuxLocal d k (.load (Lower.vE (addrRestVarLocal idx)))

private theorem evalExpr_dataByteListToAddr32Aux_sound {world : World F}
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNe : d.nilCtor ≠ d.consCtor) :
    ∀ (k : Nat), k ≤ 32 → ∀ (acc : List UInt8) (rest : List UInt8)
      (_ : acc.length = 32 - k) (locals : Environment F Nat) (cur : Lower.Expr)
      (vCur r : SourceValue F) (h h' : Heap F),
      (∀ v1 h1, EvalExpr world [] locals (qualifyExprF F cur) h v1 h1 → v1 = vCur ∧ h1 = h) →
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h rest vCur →
      (∀ i (hi : i < 32 - k),
        locals.find? (·.1 == addrByteVarLocal i) =
          some (addrByteVarLocal i, .field ((acc[i]'(by omega)).toNat : F))) →
      EvalExpr world [] locals (qualifyExprF F (dataByteListToAddr32AuxLocal d k cur)) h r h' →
      h' = h ∧ rest.length = k ∧
        r = .tuple ((acc ++ rest).map fun b => .field (b.toNat : F))
  | 0, _, acc, rest, hacc, locals, cur, vCur, r, h, h', hcur, hrel, hbind, ev => by
    simp only [dataByteListToAddr32AuxLocal, qualifyExprF, qualifyExpr, Lower.qualifyPat,
      Lower.qualifyTy, qualifyName_of_noDC hNoCol, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map_map] at ev
    cases ev with
    | letValue hv hm hb =>
      obtain ⟨rfl, rfl⟩ := hcur _ _ hv
      cases hrel with
      | nil =>
        have hbs := matchPattern_ctor0_inv hm
        subst hbs
        have hbind' : ∀ i (hi : i < 32),
            locals.find? (·.1 == addrByteVarLocal i) =
              some (addrByteVarLocal i, .field ((acc[i]'(by omega)).toNat : F)) :=
          fun i hi => hbind i (by omega)
        obtain ⟨rfl, rfl⟩ := evalExpr_array_addrByteVars_inv (by omega) hbind'
          (by simpa [Function.comp_def, Lower.vE, qualifyExpr, Aiur.Generic.Expr.map] using hb)
        exact ⟨rfl, rfl, by simp⟩
      | cons _ _ => exact absurd hm (matchPattern_ctor_mismatch hNe)
  | k + 1, hk, acc, rest, hacc, locals, cur, vCur, r, h, h', hcur, hrel, hbind, ev => by
    simp only [dataByteListToAddr32AuxLocal, qualifyExprF, qualifyExpr, Lower.qualifyPat,
      Lower.qualifyTy, qualifyName_of_noDC hNoCol, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at ev
    cases ev with
    | letValue hv hm hb =>
      rename_i vInp hMid bsPat
      obtain ⟨rfl, rfl⟩ := hcur _ _ hv
      cases hrel with
      | nil => exact absurd hm (matchPattern_ctor_mismatch hNe.symm)
      | @cons b tl addr tailVal hat htl =>
        have hbs := matchPattern_ctor2_inv hm
        subst hbs
        have hTlTy : tailVal.type = .enum (qualified d.enumName) := by cases htl <;> simp
        have hcurNext : ∀ v1 h1,
            EvalExpr world []
              ((addrByteVarLocal (31 - k), .field (b.toNat : F)) ::
               (addrRestVarLocal (31 - k), .ptr (.enum (qualified d.enumName)) addr) :: locals)
              (qualifyExprF F (.load (Lower.vE (addrRestVarLocal (31 - k))))) hMid v1 h1 →
            v1 = tailVal ∧ h1 = hMid := by
          intro v1 h1 evL
          simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evL
          cases evL with
          | load evV hload =>
            have hneBR : (addrByteVarLocal (31 - k) == addrRestVarLocal (31 - k)) = false :=
              beq_false_of_ne (addrByteVarLocal_ne_rest _ _)
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
              (v := .ptr (.enum (qualified d.enumName)) addr) (by simp [hneBR]) evV
            simp [loadValue, hat, hTlTy] at hload
            exact ⟨hload.symm, rfl⟩
        have hbindNext : ∀ i (hi : i < 32 - k),
            ((addrByteVarLocal (31 - k), .field (b.toNat : F)) ::
             (addrRestVarLocal (31 - k), .ptr (.enum (qualified d.enumName)) addr) :: locals).find?
              (·.1 == addrByteVarLocal i) =
              some (addrByteVarLocal i, .field (((acc ++ [b])[i]'(by simp [hacc]; omega)).toNat : F)) := by
          intro i hi
          by_cases heq : i = 31 - k
          · subst heq
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
            have hidx : 31 - k = acc.length := by omega
            simp [List.getElem_append_right (Nat.le_of_eq hidx.symm)]
          · have hneB : (addrByteVarLocal (31 - k) == addrByteVarLocal i) = false :=
              beq_false_of_ne (fun h => heq (addrByteVarLocal_inj h).symm)
            have hneR : (addrRestVarLocal (31 - k) == addrByteVarLocal i) = false :=
              beq_false_of_ne (fun h => addrByteVarLocal_ne_rest i (31 - k) h.symm)
            simp only [List.find?_cons, hneB, hneR]
            have hiLt : i < 32 - (k + 1) := by omega
            rw [hbind i hiLt]
            simp [List.getElem_append_left (by omega : i < acc.length)]
        have hrec := evalExpr_dataByteListToAddr32Aux_sound hNoCol hNe k (by omega)
          (acc ++ [b]) tl (by simp [hacc]; omega) _ _ tailVal r _ h' hcurNext htl hbindNext
          (by simpa [List.cons_append, qualifyExprF] using hb)
        obtain ⟨rfl, hlenTl, rfl⟩ := hrec
        exact ⟨rfl, by simp [hlenTl], by simp [List.append_assoc]⟩

/-- **`S5-16` Operational Contract (`dataByteListToAddr32_sound`):**
`Prog::_ixvm_<D>_to_addr32` unpacks any `DataByteListRel` into `[Field; 32]`, checking
exact length `32` with zero heap mutation. -/
theorem dataByteListToAddr32_sound {world : World F}
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.dataByteListToAddr32Name d)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToAddr32Body d)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (qualified (WitnessIO.dataByteListToAddr32Name d)) [v] h r h') :
    h' = h ∧ bs.length = 32 ∧ r = .tuple (bs.map fun b => .field (b.toNat : F)) := by
  have hplain : isPlainExpr (qualifyExprF F (WitnessIO.dataByteListToAddr32Body d)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_dataByteListToAddr32Body d
  obtain ⟨_, body⟩ := evalFn_plain_inv hFn hplain ev
  have heq : WitnessIO.dataByteListToAddr32Body d = dataByteListToAddr32AuxLocal d 32 (Lower.vE "xs") := rfl
  rw [heq] at body
  have hcur : ∀ v1 h1, EvalExpr world [] [("xs", v)] (qualifyExprF F (Lower.vE "xs")) h v1 h1 →
      v1 = v ∧ h1 = h := fun _ _ evV => by
    simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evV
    exact evalExpr_var_eq (v := v) rfl evV
  simpa using evalExpr_dataByteListToAddr32Aux_sound hNoCol hNe 32 (Nat.le_refl _) [] bs rfl
    [("xs", v)] (Lower.vE "xs") v r h h' hcur hbs (fun _ hi => absurd hi (Nat.not_lt_zero _)) body

/-! ### 4.2 `streamToObjByteList_sound` & `objByteListToStream_sound` -/

private theorem evalExprN_mkObjNil_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {enumName nilCtor : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.construct enumName (some []) nilCtor []) h r h') :
    r = .construct enumName nilCtor [] ∧ h' = h := by
  obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv ev
  cases ha; exact ⟨rfl, rfl⟩

private theorem evalExprN_mkObjCons_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {enumName nilCtor consCtor : String} {bVar : String} {eTail : Aiur.Generic.Expr F}
    {b : UInt8} {tlBs : List UInt8} {h h' : Heap F} {r : SourceValue F}
    (hlk : locals.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)))
    (hTail : ∀ v h1, EvalExprN world d [] locals eTail h v h1 →
      Heap.Extends h h1 ∧ ObjByteListRel enumName nilCtor consCtor h1 tlBs v)
    (ev : EvalExprN world d [] locals
      (.construct enumName (some []) consCtor
        [.construct objQName (some []) "N" [.var bVar], .store eTail]) h r h') :
    Heap.Extends h h' ∧ ObjByteListRel enumName nilCtor consCtor h' (b :: tlBs) r := by
  obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv ev
  cases ha with | cons evHd t1 =>
  cases t1 with | cons evSt t2 =>
  cases t2
  obtain ⟨vsN, haN, rfl⟩ := evalExprN_construct_inv evHd
  cases haN with | cons evB tN =>
  cases tN
  obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evB
  rw [hlk, Option.some.injEq, Prod.mk.injEq] at hlB; obtain ⟨_, rfl⟩ := hlB
  obtain ⟨vTl, h1, evTl, rfl, rfl⟩ := evalExprN_store_inv evSt
  obtain ⟨ext1, hRel1⟩ := hTail vTl h1 evTl
  have hTy : vTl.type = .enum enumName := hRel1.type_eq
  refine ⟨ext1.trans (Heap.Extends.snoc h1 vTl), ?_⟩
  simp only [hTy]
  exact ObjByteListRel.cons (by simp) (ObjByteListRel.mono (Heap.Extends.snoc h1 vTl) hRel1)

/-- **`S5-16` Depth-Indexed Operational Contract (`streamToObjByteList_sound_N`):**
`Prog::_ixvm_stream_to_<D>_obj` converts any `ByteStreamRel h bs sPtr` into an `ObjByteListRel`
representing the exact same `bs`, extending the heap monotonically. -/
theorem streamToObjByteList_sound_N {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (WitnessIO.streamToObjByteListName d).toList = false)
    (hFn : WorldHasFn world (qualified (WitnessIO.streamToObjByteListName d)) ["s"]
      (qualifyExprF F (WitnessIO.streamToObjByteListBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (sPtr r : SourceValue F) (h h' : Heap F),
      ByteStreamRel h bs sPtr →
      EvalFnN world depth (qualified (WitnessIO.streamToObjByteListName d)) [sPtr] h r h' →
      Heap.Extends h h' ∧ ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs sPtr r h h' hbs ev
    have hplain : isPlainExpr (qualifyExprF F (WitnessIO.streamToObjByteListBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_streamToObjByteListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
    simp only [WitnessIO.streamToObjByteListBody, Lower.matchE, Lower.callE, Lower.vE,
      Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      qualifyName_of_noDC hNoCol, qualifyName_of_noDC hNoColFn, qualifyName_objName, hqStep,
      Nat.cast_zero] at body
    have h0 := evalExprN_step_branch_inv' hix (by simp) hbs body
    cases bs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := evalExprN_mkObjNil_inv h0
      exact ⟨Heap.Extends.refl _, .nil⟩
    | cons b0 rest1 =>
      obtain ⟨r1, hr1, ev1⟩ := h0
      have h1 := evalExprN_step_branch_inv' hix (by simp) hr1 ev1
      cases rest1 with
      | nil =>
        exact evalExprN_mkObjCons_inv (by simp) (fun _ _ evN => by
          obtain ⟨rfl, rfl⟩ := evalExprN_mkObjNil_inv evN; exact ⟨Heap.Extends.refl _, .nil⟩) h1
      | cons b1 rest2 =>
        obtain ⟨r2, hr2, ev2⟩ := h1
        have h2 := evalExprN_step_branch_inv' hix (by simp) hr2 ev2
        cases rest2 with
        | nil =>
          exact evalExprN_mkObjCons_inv (by simp) (fun _ _ evC1 =>
            evalExprN_mkObjCons_inv (by simp) (fun _ _ evN => by
              obtain ⟨rfl, rfl⟩ := evalExprN_mkObjNil_inv evN; exact ⟨Heap.Extends.refl _, .nil⟩) evC1) h2
        | cons b2 rest3 =>
          obtain ⟨r3, hr3, ev3⟩ := h2
          have h3 := evalExprN_step_branch_inv' hix (by simp) hr3 ev3
          cases rest3 with
          | nil =>
            exact evalExprN_mkObjCons_inv (by simp) (fun _ _ evC1 =>
              evalExprN_mkObjCons_inv (by simp) (fun _ _ evC2 =>
                evalExprN_mkObjCons_inv (by simp) (fun _ _ evN => by
                  obtain ⟨rfl, rfl⟩ := evalExprN_mkObjNil_inv evN; exact ⟨Heap.Extends.refl _, .nil⟩) evC2) evC1) h3
          | cons b3 rest4 =>
            obtain ⟨r4, hr4, ev4⟩ := h3
            exact evalExprN_mkObjCons_inv (by simp) (fun _ _ evC1 =>
              evalExprN_mkObjCons_inv (by simp) (fun _ _ evC2 =>
                evalExprN_mkObjCons_inv (by simp) (fun _ _ evC3 =>
                  evalExprN_mkObjCons_inv (by simp) (fun _ _ evRec => by
                    obtain ⟨d', vr4, _, hlt, evR4, evFnRec⟩ := evalExprN_call1_inv' evRec
                    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv evR4; simp at hl4; subst hl4
                    exact ih d' hlt rest4 r4 _ _ _ hr4 evFnRec) evC3) evC2) evC1) ev4

/-- **`S5-16` Operational Contract (`streamToObjByteList_sound`).** -/
theorem streamToObjByteList_sound {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (WitnessIO.streamToObjByteListName d).toList = false)
    (hFn : WorldHasFn world (qualified (WitnessIO.streamToObjByteListName d)) ["s"]
      (qualifyExprF F (WitnessIO.streamToObjByteListBody d)))
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world (qualified (WitnessIO.streamToObjByteListName d)) [sPtr] h r h') :
    Heap.Extends h h' ∧ ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact streamToObjByteList_sound_N hix hNoCol hNoColFn hFn depth bs sPtr r h h' hbs evN

private theorem evalExprN_match_objByteList_inv {world : World F} {d : Nat}
    {desc : DataByteListDesc} (hNe : desc.nilCtor ≠ desc.consCtor)
    {locals : Environment F Nat} {scrut eNil eCons : Aiur.Generic.Expr F}
    {bVar rVar : String} {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hScrut : ∀ v' h1, EvalExprN world d [] locals scrut h v' h1 → v' = v ∧ h1 = h)
    (hbs : ObjByteListRel (qualified desc.enumName) desc.nilCtor desc.consCtor h bs v)
    (ev : EvalExprN world d [] locals
      (.matchValue scrut
        [(.construct (.named (qualified desc.enumName) []) desc.nilCtor [], eNil),
         (.construct (.named (qualified desc.enumName) []) desc.consCtor
            [.construct (.named objQName []) "N" [.bind bVar], .bind rVar], eCons)])
      h r h') :
    match bs with
    | [] => EvalExprN world d [] locals eNil h r h'
    | b :: rest =>
      ∃ addr tailVal, h[addr]? = some tailVal ∧
        ObjByteListRel (qualified desc.enumName) desc.nilCtor desc.consCtor h rest tailVal ∧
        EvalExprN world d []
          ((bVar, .field (b.toNat : F)) :: (rVar, .ptr (.enum (qualified desc.enumName)) addr) :: locals)
          eCons h r h' := by
  obtain ⟨vS, h1, _, _, evS, hsel, evArm⟩ := evalExprN_match_inv' ev
  obtain ⟨rfl, rfl⟩ := hScrut vS h1 evS
  have hctorD : constructorName [] (.named (qualified desc.enumName) []) = qualified desc.enumName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hctorO : constructorName [] (.named objQName []) = objQName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  cases hbs with
  | nil =>
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
    · have hbs := matchPattern_ctor0_inv hm; subst hbs; simpa using evArm
    · exfalso
      rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
      · exact matchPattern_ctor_mismatch hNe.symm hm2
      · exact Blake3Spec.selectArm_nil_inv hsel3
  | @cons b rest addr tailVal hat htl =>
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
    · exact absurd hm1 (matchPattern_ctor_mismatch hNe)
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
      · have hbs := matchPattern_ctor2_objNat_inv hm2; subst hbs
        exact ⟨addr, tailVal, hat, htl, by simpa using evArm⟩
      · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3

private theorem evalExprN_load_objByteList_inv {world : World F} {d : Nat}
    {desc : DataByteListDesc} (hNe : desc.nilCtor ≠ desc.consCtor)
    {locals : Environment F Nat} {eNil eCons : Aiur.Generic.Expr F}
    {rName bVar rVar : String} {addr : Nat} {tailVal r : SourceValue F}
    {bs : List UInt8} {h h' : Heap F}
    (hlk : locals.find? (·.1 == rName) = some (rName, .ptr (.enum (qualified desc.enumName)) addr))
    (hat : h[addr]? = some tailVal)
    (hbs : ObjByteListRel (qualified desc.enumName) desc.nilCtor desc.consCtor h bs tailVal)
    (ev : EvalExprN world d [] locals
      (.matchValue (.load (.var rName))
        [(.construct (.named (qualified desc.enumName) []) desc.nilCtor [], eNil),
         (.construct (.named (qualified desc.enumName) []) desc.consCtor
            [.construct (.named objQName []) "N" [.bind bVar], .bind rVar], eCons)])
      h r h') :
    match bs with
    | [] => EvalExprN world d [] locals eNil h r h'
    | b :: rest =>
      ∃ addr' tailVal', h[addr']? = some tailVal' ∧
        ObjByteListRel (qualified desc.enumName) desc.nilCtor desc.consCtor h rest tailVal' ∧
        EvalExprN world d []
          ((bVar, .field (b.toNat : F)) :: (rVar, .ptr (.enum (qualified desc.enumName)) addr') :: locals)
          eCons h r h' := by
  refine evalExprN_match_objByteList_inv hNe (fun v' h1 evL => ?_) hbs ev
  obtain ⟨vPtr, evV, hload⟩ := evalExprN_load_inv evL
  obtain ⟨hfl, rfl⟩ := evalExprN_var_inv evV
  rw [hlk, Option.some.injEq, Prod.mk.injEq] at hfl; obtain ⟨_, rfl⟩ := hfl
  have hty := hbs.type_eq
  simp [loadValue, hat, hty] at hload
  exact ⟨hload.symm, rfl⟩

/-- **`S5-16` Depth-Indexed Operational Contract (`objByteListToStream_sound_N`):**
`Prog::_ixvm_<D>_obj_to_stream` faithfully converts any `ObjByteListRel` into a checked
`ByteStreamRel` for the exact same `bs`. -/
theorem objByteListToStream_sound_N {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (WitnessIO.objByteListToStreamName d).toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.objByteListToStreamName d)) ["xs"]
      (qualifyExprF F (WitnessIO.objByteListToStreamBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (v r : SourceValue F) (h h' : Heap F),
      ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v →
      EvalFnN world depth (qualified (WitnessIO.objByteListToStreamName d)) [v] h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs v r h h' hbs ev
    have hplain : isPlainExpr (qualifyExprF F (WitnessIO.objByteListToStreamBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_objByteListToStreamBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
    have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
    have hqCons2 : qualifyName "IxVMIO::stream_cons2" = "IxVMIO::stream_cons2" := rfl
    have hqCons4 : qualifyName "IxVMIO::stream_cons4" = "IxVMIO::stream_cons4" := rfl
    simp only [WitnessIO.objByteListToStreamBody, Lower.matchE, Lower.callE, Lower.vE,
      Lower.pN, Lower.objTy, qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      qualifyName_of_noDC hNoCol, qualifyName_of_noDC hNoColFn, qualifyName_objName,
      hqNil, hqCons, hqCons2, hqCons4] at body
    have h0 := evalExprN_match_objByteList_inv hNe
      (fun v' h1 evV => by obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV; simp at hl; exact ⟨hl.symm, rfl⟩)
      hbs body
    cases bs with
    | nil =>
      obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv h0
      exact ixvmIo_stream_nil_sound hix evNil.toEvalFn
    | cons b0 rest1 =>
      obtain ⟨a1, tv1, at1, hr1, ev1⟩ := h0
      have h1 := evalExprN_load_objByteList_inv hNe (by simp) at1 hr1 ev1
      cases rest1 with
      | nil =>
        obtain ⟨_, _, _, _, _, _, evB0, evNilC, evC1⟩ := evalExprN_call2_inv' h1
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
        obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv evNilC
        obtain ⟨ext0, hNilS⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
        obtain ⟨ext1, b0', hb0, hStr⟩ := ixvmIo_stream_cons_sound hix hNilS evC1.toEvalFn
        have := u8_eq_of_field_eq' hInj hb0; subst this
        exact ⟨ext0.trans ext1, hStr⟩
      | cons b1 rest2 =>
        obtain ⟨a2, tv2, at2, hr2, ev2⟩ := h1
        have h2 := evalExprN_load_objByteList_inv hNe (by simp) at2 hr2 ev2
        cases rest2 with
        | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evNilC, evC2⟩ := evalExprN_call3_inv' h2
          obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evB1; simp at hl1; subst hl1
          obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv evNilC
          obtain ⟨ext0, hNilS⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
          obtain ⟨ext1, b0', b1', hb0, hb1, hStr⟩ := ixvmIo_stream_cons2_sound hix hNilS evC2.toEvalFn
          have := u8_eq_of_field_eq' hInj hb0; subst this
          have := u8_eq_of_field_eq' hInj hb1; subst this
          exact ⟨ext0.trans ext1, hStr⟩
        | cons b2 rest3 =>
          obtain ⟨a3, tv3, at3, hr3, ev3⟩ := h2
          have h3 := evalExprN_load_objByteList_inv hNe (by simp) at3 hr3 ev3
          cases rest3 with
          | nil =>
            obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evC1C, evC2⟩ := evalExprN_call3_inv' h3
            obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evB1; simp at hl1; subst hl1
            obtain ⟨_, _, _, _, _, _, evB2, evNilC, evC1⟩ := evalExprN_call2_inv' evC1C
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evB2; simp at hl2; subst hl2
            obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv evNilC
            obtain ⟨ext0, hNilS⟩ := ixvmIo_stream_nil_sound hix evNil.toEvalFn
            obtain ⟨ext1, b2', hb2, hStr1⟩ := ixvmIo_stream_cons_sound hix hNilS evC1.toEvalFn
            obtain ⟨ext2, b0', b1', hb0, hb1, hStr2⟩ := ixvmIo_stream_cons2_sound hix hStr1 evC2.toEvalFn
            have := u8_eq_of_field_eq' hInj hb0; subst this
            have := u8_eq_of_field_eq' hInj hb1; subst this
            have := u8_eq_of_field_eq' hInj hb2; subst this
            exact ⟨(ext0.trans ext1).trans ext2, hStr2⟩
          | cons b3 rest4 =>
            obtain ⟨a4, tv4, at4, hr4, ev4⟩ := h3
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
              evB0, evB1, evB2, evB3, evRecC, evC4⟩ := evalExprN_call5_inv' ev4
            obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evB0; simp at hl0; subst hl0
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evB1; simp at hl1; subst hl1
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evB2; simp at hl2; subst hl2
            obtain ⟨hl3, rfl⟩ := evalExprN_var_inv evB3; simp at hl3; subst hl3
            obtain ⟨d', _, _, hlt, evLoad4, evRecFn⟩ := evalExprN_call1_inv' evRecC
            obtain ⟨_, evR4, hload4⟩ := evalExprN_load_inv evLoad4
            obtain ⟨hl4, rfl⟩ := evalExprN_var_inv evR4; simp at hl4; subst hl4
            have hty4 := hr4.type_eq
            simp [loadValue, at4, hty4] at hload4; subst hload4
            obtain ⟨extTl, hRestS⟩ := ih d' hlt rest4 tv4 _ _ _ hr4 evRecFn
            obtain ⟨extC4, b0', b1', b2', b3', hb0, hb1, hb2, hb3, hStr⟩ :=
              ixvmIo_stream_cons4_sound hix hRestS evC4.toEvalFn
            have := u8_eq_of_field_eq' hInj hb0; subst this
            have := u8_eq_of_field_eq' hInj hb1; subst this
            have := u8_eq_of_field_eq' hInj hb2; subst this
            have := u8_eq_of_field_eq' hInj hb3; subst this
            exact ⟨extTl.trans extC4, hStr⟩

/-- **`S5-16` Operational Contract (`objByteListToStream_sound`).** -/
theorem objByteListToStream_sound {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (WitnessIO.objByteListToStreamName d).toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.objByteListToStreamName d)) ["xs"]
      (qualifyExprF F (WitnessIO.objByteListToStreamBody d)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (qualified (WitnessIO.objByteListToStreamName d)) [v] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact objByteListToStream_sound_N hix hInj hNoCol hNoColFn hNe hFn depth bs v r h h' hbs evN

/-! ### 4.3 `objByteListToAddr32_sound`, `fields32ToObjByteListExpr_sound`, `fields8ToDigestWordsMixedExpr_sound` -/

private def objByteListToAddr32AuxLocal (d : DataByteListDesc) : Nat → Lower.Expr → Lower.Expr
  | 0, cur =>
    .letValue (.construct (.named d.enumName []) d.nilCtor []) cur <|
    .array ((List.range 32).map fun i => Lower.vE (addrByteVarLocal i))
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (.construct (.named d.enumName []) d.consCtor
        [Lower.pN (.bind (addrByteVarLocal idx)), .bind (addrRestVarLocal idx)]) cur <|
    objByteListToAddr32AuxLocal d k (.load (Lower.vE (addrRestVarLocal idx)))

private theorem evalExpr_objByteListToAddr32Aux_sound {world : World F}
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNe : d.nilCtor ≠ d.consCtor) :
    ∀ (k : Nat), k ≤ 32 → ∀ (acc : List UInt8) (rest : List UInt8)
      (_ : acc.length = 32 - k) (locals : Environment F Nat) (cur : Lower.Expr)
      (vCur r : SourceValue F) (h h' : Heap F),
      (∀ v1 h1, EvalExpr world [] locals (qualifyExprF F cur) h v1 h1 → v1 = vCur ∧ h1 = h) →
      ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h rest vCur →
      (∀ i (hi : i < 32 - k),
        locals.find? (·.1 == addrByteVarLocal i) =
          some (addrByteVarLocal i, .field ((acc[i]'(by omega)).toNat : F))) →
      EvalExpr world [] locals (qualifyExprF F (objByteListToAddr32AuxLocal d k cur)) h r h' →
      h' = h ∧ rest.length = k ∧
        r = .tuple ((acc ++ rest).map fun b => .field (b.toNat : F))
  | 0, _, acc, rest, hacc, locals, cur, vCur, r, h, h', hcur, hrel, hbind, ev => by
    simp only [objByteListToAddr32AuxLocal, qualifyExprF, qualifyExpr, Lower.qualifyPat,
      Lower.qualifyTy, qualifyName_of_noDC hNoCol, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map_map] at ev
    cases ev with
    | letValue hv hm hb =>
      obtain ⟨rfl, rfl⟩ := hcur _ _ hv
      cases hrel with
      | nil =>
        have hbs := matchPattern_ctor0_inv hm; subst hbs
        have hbind' : ∀ i (hi : i < 32),
            locals.find? (·.1 == addrByteVarLocal i) =
              some (addrByteVarLocal i, .field ((acc[i]'(by omega)).toNat : F)) :=
          fun i hi => hbind i (by omega)
        obtain ⟨rfl, rfl⟩ := evalExpr_array_addrByteVars_inv (by omega) hbind'
          (by simpa [Function.comp_def, Lower.vE, qualifyExpr, Aiur.Generic.Expr.map] using hb)
        exact ⟨rfl, rfl, by simp⟩
      | cons _ _ => exact absurd hm (matchPattern_ctor_mismatch hNe)
  | k + 1, hk, acc, rest, hacc, locals, cur, vCur, r, h, h', hcur, hrel, hbind, ev => by
    simp only [objByteListToAddr32AuxLocal, Lower.pN, Lower.objTy, qualifyExprF, qualifyExpr,
      Lower.qualifyPat, Lower.qualifyTy, qualifyName_of_noDC hNoCol, qualifyName_objName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    cases ev with
    | letValue hv hm hb =>
      rename_i vInp hMid bsPat
      obtain ⟨rfl, rfl⟩ := hcur _ _ hv
      cases hrel with
      | nil => exact absurd hm (matchPattern_ctor_mismatch hNe.symm)
      | @cons b tl addr tailVal hat htl =>
        have hbs := matchPattern_ctor2_objNat_inv hm; subst hbs
        have hTlTy := htl.type_eq
        have hcurNext : ∀ v1 h1,
            EvalExpr world []
              ((addrByteVarLocal (31 - k), .field (b.toNat : F)) ::
               (addrRestVarLocal (31 - k), .ptr (.enum (qualified d.enumName)) addr) :: locals)
              (qualifyExprF F (.load (Lower.vE (addrRestVarLocal (31 - k))))) hMid v1 h1 →
            v1 = tailVal ∧ h1 = hMid := by
          intro v1 h1 evL
          simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evL
          cases evL with
          | load evV hload =>
            have hneBR : (addrByteVarLocal (31 - k) == addrRestVarLocal (31 - k)) = false :=
              beq_false_of_ne (addrByteVarLocal_ne_rest _ _)
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
              (v := .ptr (.enum (qualified d.enumName)) addr) (by simp [hneBR]) evV
            simp [loadValue, hat, hTlTy] at hload
            exact ⟨hload.symm, rfl⟩
        have hbindNext : ∀ i (hi : i < 32 - k),
            ((addrByteVarLocal (31 - k), .field (b.toNat : F)) ::
             (addrRestVarLocal (31 - k), .ptr (.enum (qualified d.enumName)) addr) :: locals).find?
              (·.1 == addrByteVarLocal i) =
              some (addrByteVarLocal i, .field (((acc ++ [b])[i]'(by simp [hacc]; omega)).toNat : F)) := by
          intro i hi
          by_cases heq : i = 31 - k
          · subst heq
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
            have hidx : 31 - k = acc.length := by omega
            simp [List.getElem_append_right (Nat.le_of_eq hidx.symm)]
          · have hneB : (addrByteVarLocal (31 - k) == addrByteVarLocal i) = false :=
              beq_false_of_ne (fun h => heq (addrByteVarLocal_inj h).symm)
            have hneR : (addrRestVarLocal (31 - k) == addrByteVarLocal i) = false :=
              beq_false_of_ne (fun h => addrByteVarLocal_ne_rest i (31 - k) h.symm)
            simp only [List.find?_cons, hneB, hneR]
            have hiLt : i < 32 - (k + 1) := by omega
            rw [hbind i hiLt]
            simp [List.getElem_append_left (by omega : i < acc.length)]
        have hrec := evalExpr_objByteListToAddr32Aux_sound hNoCol hNe k (by omega)
          (acc ++ [b]) tl (by simp [hacc]; omega) _ _ tailVal r _ h' hcurNext htl hbindNext
          (by simpa [List.cons_append, qualifyExprF] using hb)
        obtain ⟨rfl, hlenTl, rfl⟩ := hrec
        exact ⟨rfl, by simp [hlenTl], by simp [List.append_assoc]⟩

/-- **`S5-16` Operational Contract (`objByteListToAddr32_sound`):**
`Prog::_ixvm_<D>_obj_to_addr32` unpacks any `ObjByteListRel` into `[Field; 32]`, checking
exact length `32` with zero heap mutation. -/
theorem objByteListToAddr32_sound {world : World F}
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.objByteListToAddr32Name d)) ["xs"]
      (qualifyExprF F (WitnessIO.objByteListToAddr32Body d)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (qualified (WitnessIO.objByteListToAddr32Name d)) [v] h r h') :
    h' = h ∧ bs.length = 32 ∧ r = .tuple (bs.map fun b => .field (b.toNat : F)) := by
  have hplain : isPlainExpr (qualifyExprF F (WitnessIO.objByteListToAddr32Body d)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_objByteListToAddr32Body d
  obtain ⟨_, body⟩ := evalFn_plain_inv hFn hplain ev
  have heq : WitnessIO.objByteListToAddr32Body d = objByteListToAddr32AuxLocal d 32 (Lower.vE "xs") := rfl
  rw [heq] at body
  have hcur : ∀ v1 h1, EvalExpr world [] [("xs", v)] (qualifyExprF F (Lower.vE "xs")) h v1 h1 →
      v1 = v ∧ h1 = h := fun _ _ evV => by
    simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evV
    exact evalExpr_var_eq (v := v) rfl evV
  simpa using evalExpr_objByteListToAddr32Aux_sound hNoCol hNe 32 (Nat.le_refl _) [] bs rfl
    [("xs", v)] (Lower.vE "xs") v r h h' hcur hbs (fun _ hi => absurd hi (Nat.not_lt_zero _)) body

private def fields32ToObjByteListAuxLocal (d : DataByteListDesc) (fsVar : String) : Nat → Lower.Expr
  | 0 => .construct d.enumName (some []) d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    .construct d.enumName (some []) d.consCtor
      [Lower.natE (.index (Lower.vE fsVar) idx), .store (fields32ToObjByteListAuxLocal d fsVar k)]

private theorem evalExpr_fields32ToObjByteListAux_sound {world : World F}
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field))) :
    ∀ (k : Nat), k ≤ 32 → ∀ {h h' : Heap F} {r : SourceValue F},
      EvalExpr world [] locals (qualifyExprF F (fields32ToObjByteListAuxLocal d fsVar k)) h r h' →
      Heap.Extends h h' ∧
      ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' (addr.toList.drop (32 - k)) r
  | 0, _, h, h', r, ev => by
    simp only [fields32ToObjByteListAuxLocal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map, qualifyName_of_noDC hNoCol] at ev
    cases ev with
    | construct ha =>
      cases ha
      have hdrop : addr.toList.drop 32 = [] := by simp [List.drop_eq_nil_iff]
      simp only [instanceName, Instance.symbol, hdrop]
      exact ⟨Heap.Extends.refl _, .nil⟩
  | k + 1, hk, h, h', r, ev => by
    simp only [fields32ToObjByteListAuxLocal, Lower.natE, Lower.mk, Lower.vE, qualifyExprF,
      qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_of_noDC hNoCol,
      qualifyName_objName] at ev
    cases ev with
    | construct ha =>
      cases ha with | cons evHd t1 =>
      cases t1 with | cons evSt t2 =>
      cases t2
      cases evHd with
      | construct haN =>
        cases haN with | cons evIdx tN =>
        cases tN
        cases evIdx with
        | index evV hproj =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
          have hidxLt : 31 - k < 32 := by omega
          simp only [projectValue, Aiur.Library.Blake3.addressToFields] at hproj
          rw [List.getElem?_eq_getElem (by simp; omega)] at hproj
          simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map,
            pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          cases evSt with
          | store evSub =>
            rename_i vTail h1
            obtain ⟨extSub, hRelSub⟩ := evalExpr_fields32ToObjByteListAux_sound hNoCol hlk k (by omega) evSub
            have hTy := hRelSub.type_eq
            have hDropEq : addr.toList.drop (32 - (k + 1)) = (addr[31 - k]'hidxLt) :: addr.toList.drop (32 - k) := by
              rw [show 32 - (k + 1) = 31 - k by omega, show 32 - k = (31 - k) + 1 by omega,
                List.drop_eq_getElem_cons (by simp; omega)]
              simp
            refine ⟨extSub.trans (Heap.Extends.snoc h1 vTail), ?_⟩
            simp only [instanceName, Instance.symbol, hDropEq, hTy]
            exact ObjByteListRel.cons (by simp) (ObjByteListRel.mono (Heap.Extends.snoc h1 vTail) hRelSub)

/-- **`S5-16` Operational Contract (`fields32ToObjByteListExpr_sound`):**
`WitnessIO.fields32ToObjByteListExpr` builds a 32-byte `ObjByteListRel` from `[Field; 32]`. -/
theorem fields32ToObjByteListExpr_sound {world : World F}
    {d : DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (WitnessIO.fields32ToObjByteListExpr d fsVar)) h r h') :
    Heap.Extends h h' ∧ ObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' addr.toList r := by
  have heq : WitnessIO.fields32ToObjByteListExpr d fsVar = fields32ToObjByteListAuxLocal d fsVar 32 := rfl
  rw [heq] at ev
  simpa using evalExpr_fields32ToObjByteListAux_sound hNoCol hlk 32 (Nat.le_refl _) ev

/-- **`S5-16` Operational Contract (`fields8ToDigestWordsMixedExpr_sound`):**
`WitnessIO.fields8ToDigestWordsMixedExpr` builds a mixed `Field`/`Obj::N` 8-word digest struct
from `[Field; 8]` with zero heap mutation. -/
theorem fields8ToDigestWordsMixedExpr_sound {world : World F}
    {d : DigestWordsDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    (fieldIsObj : List Bool) {wsVar : String} {locals : Environment F Nat}
    {ws : List F} (hlen : ws.length = 8)
    (hlk : locals.find? (·.1 == wsVar) = some (wsVar, .tuple (ws.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsMixedExpr d fieldIsObj wsVar)) h r h') :
    h' = h ∧
    r = .construct (qualified d.enumName) d.mkCtor
      ((List.range 8).map fun i =>
        let raw : SourceValue F := .field (ws.getD i 0)
        if fieldIsObj[i]?.getD false then .construct objQName "N" [raw] else raw) := by
  have hitem : ∀ (i : Nat) (hi : i < 8) (v : SourceValue F) (h0 h1 : Heap F),
      EvalExpr world [] locals
        (qualifyExprF F (if fieldIsObj[i]?.getD false then Lower.natE (.index (Lower.vE wsVar) i)
          else .index (Lower.vE wsVar) i)) h0 v h1 →
      v = (if fieldIsObj[i]?.getD false then .construct objQName "N" [.field (ws.getD i 0)]
           else .field (ws.getD i 0)) ∧ h1 = h0 := by
    intro i hi v h0 h1 evI
    have hget : ws[i]? = some (ws[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hgetD : ws.getD i 0 = ws[i]'(by omega) := by simp [List.getD, hget]
    cases hb : fieldIsObj[i]?.getD false
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, Lower.vE,
        Aiur.Generic.Expr.map] at evI ⊢
      cases evI with
      | index evV hproj =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
        simp [projectValue, List.getElem?_map, hget, pure, Except.pure] at hproj
        exact ⟨by rw [← hproj, hgetD], rfl⟩
    · simp only [hb, ↓reduceIte, Lower.natE, Lower.mk, Lower.vE, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, List.map, qualifyName_objName] at evI ⊢
      cases evI with
      | construct haN =>
        cases haN with | cons evIdx tN =>
        cases tN
        cases evIdx with
        | index evV hproj =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
          simp [projectValue, List.getElem?_map, hget, pure, Except.pure] at hproj
          rw [← hproj, hgetD]
          exact ⟨by simp [instanceName, Instance.symbol], rfl⟩
  simp only [WitnessIO.fields8ToDigestWordsMixedExpr, qualifyExprF, qualifyExpr,
    Aiur.Generic.Expr.map, qualifyName_of_noDC hNoCol, List.map_map] at ev
  cases ev with
  | construct ha =>
    simp only [List.range, List.range.loop, List.map] at ha ⊢
    cases ha with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2 with | cons e3 t3 =>
    cases t3 with | cons e4 t4 =>
    cases t4 with | cons e5 t5 =>
    cases t5 with | cons e6 t6 =>
    cases t6 with | cons e7 t7 =>
    cases t7
    obtain ⟨rfl, rfl⟩ := hitem 0 (by omega) _ _ _ e0
    obtain ⟨rfl, rfl⟩ := hitem 1 (by omega) _ _ _ e1
    obtain ⟨rfl, rfl⟩ := hitem 2 (by omega) _ _ _ e2
    obtain ⟨rfl, rfl⟩ := hitem 3 (by omega) _ _ _ e3
    obtain ⟨rfl, rfl⟩ := hitem 4 (by omega) _ _ _ e4
    obtain ⟨rfl, rfl⟩ := hitem 5 (by omega) _ _ _ e5
    obtain ⟨rfl, rfl⟩ := hitem 6 (by omega) _ _ _ e6
    obtain ⟨rfl, rfl⟩ := hitem 7 (by omega) _ _ _ e7
    exact ⟨rfl, by simp [instanceName, Instance.symbol]⟩

/-! ### 4.4 `Obj`-Spine & `tailIsObj` Stream & `addr32` Adapters -/

/-- **`S5-16` Depth-Indexed Operational Contract (`streamToObjSpine_sound_N`):**
`Prog::_ixvm_stream_to_obj_<D>` converts `ByteStreamRel` into `ObjSpineRel`. -/
theorem streamToObjSpine_sound_N {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hNoColFn : hasDoubleColon (WitnessIO.streamToObjSpineName d).toList = false)
    (hFn : WorldHasFn world (qualified (WitnessIO.streamToObjSpineName d)) ["s"]
      (qualifyExprF F (WitnessIO.streamToObjSpineBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (sPtr r : SourceValue F) (h h' : Heap F),
      ByteStreamRel h bs sPtr →
      EvalFnN world depth (qualified (WitnessIO.streamToObjSpineName d)) [sPtr] h r h' →
      Heap.Extends h h' ∧ ObjSpineRel d.nilCtor d.consCtor h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs sPtr r h h' hbs ev
    have hplain : isPlainExpr (qualifyExprF F (WitnessIO.streamToObjSpineBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_streamToObjSpineBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
    simp only [WitnessIO.streamToObjSpineBody, Lower.matchE, Lower.callE, Lower.vE,
      Lower.natE, Lower.mk, qualifyExprF, qualifyExpr, Lower.qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      qualifyName_of_noDC hNoColFn, qualifyName_objName, hqStep, Nat.cast_zero] at body
    have h0 := evalExprN_step_branch_inv' hix (by simp) hbs body
    cases bs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := evalExprN_mkObjNil_inv h0
      exact ⟨Heap.Extends.refl _, .nil⟩
    | cons b rest =>
      obtain ⟨tailPtr, hTail, evCons⟩ := h0
      obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv evCons
      cases ha with | cons evStB t1 =>
      cases t1 with | cons evStR t2 =>
      cases t2
      obtain ⟨vB, h1, evBNode, rfl, rfl⟩ := evalExprN_store_inv evStB
      obtain ⟨vsN, haN, rfl⟩ := evalExprN_construct_inv evBNode
      cases haN with | cons evBV tN =>
      cases tN
      obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evBV; simp at hlB; subst hlB
      have hExt1 : Heap.Extends h1 (h1 ++ [objByteVal b]) := Heap.Extends.snoc h1 _
      have hTail1 : ByteStreamRel (h1 ++ [objByteVal b]) rest tailPtr := hTail.mono hExt1
      obtain ⟨vR, h2, evRec, rfl, rfl⟩ := evalExprN_store_inv evStR
      obtain ⟨d', vr, _, hlt, evRV, evFnRec⟩ := evalExprN_call1_inv' evRec
      obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evRV; simp at hlR; subst hlR
      obtain ⟨ext2, hSpine2⟩ := ih d' hlt rest tailPtr vR _ _ hTail1 evFnRec
      have hExtAll := (hExt1.trans ext2).trans (Heap.Extends.snoc h2 vR)
      have hatB : (h2 ++ [vR])[h1.length]? = some (objByteVal b) :=
        (ext2.trans (Heap.Extends.snoc h2 vR)).getElem?_eq (by simp)
      have hTyB : (objByteVal (F := F) b).type = .enum objQName := by simp
      have hTyR : vR.type = .enum objQName := hSpine2.type_eq
      refine ⟨hExtAll, ?_⟩
      simp only [hTyB, hTyR]
      exact ObjSpineRel.cons hatB (by simp) (ObjSpineRel.mono (Heap.Extends.snoc h2 vR) hSpine2)

/-- **`S5-16` Operational Contract (`streamToObjSpine_sound`).** -/
theorem streamToObjSpine_sound {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hNoColFn : hasDoubleColon (WitnessIO.streamToObjSpineName d).toList = false)
    (hFn : WorldHasFn world (qualified (WitnessIO.streamToObjSpineName d)) ["s"]
      (qualifyExprF F (WitnessIO.streamToObjSpineBody d)))
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world (qualified (WitnessIO.streamToObjSpineName d)) [sPtr] h r h') :
    Heap.Extends h h' ∧ ObjSpineRel d.nilCtor d.consCtor h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact streamToObjSpine_sound_N hix hNoColFn hFn depth bs sPtr r h h' hbs evN

/-- **`S5-16` Depth-Indexed Operational Contract (`objSpineToStream_sound_N`):**
`Prog::_ixvm_obj_<D>_to_stream` converts `ObjSpineRel` into `ByteStreamRel`. -/
theorem objSpineToStream_sound_N {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {d : DataByteListDesc}
    (hNoColFn : hasDoubleColon (WitnessIO.objSpineToStreamName d).toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.objSpineToStreamName d)) ["xs"]
      (qualifyExprF F (WitnessIO.objSpineToStreamBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (v r : SourceValue F) (h h' : Heap F),
      ObjSpineRel d.nilCtor d.consCtor h bs v →
      EvalFnN world depth (qualified (WitnessIO.objSpineToStreamName d)) [v] h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs v r h h' hbs ev
    have hplain : isPlainExpr (qualifyExprF F (WitnessIO.objSpineToStreamBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_objSpineToStreamBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
    have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
    simp only [WitnessIO.objSpineToStreamBody, Lower.matchE, Lower.callE, Lower.vE,
      Lower.pC, Lower.pN, Lower.objTy, qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      qualifyName_of_noDC hNoColFn, qualifyName_objName, hqNil, hqCons] at body
    obtain ⟨vS, _, _, _, evS, hsel, evArm⟩ := evalExprN_match_inv' body
    obtain ⟨hlX, rfl⟩ := evalExprN_var_inv evS; simp at hlX; subst hlX
    have hctorO : constructorName [] (.named objQName []) = objQName := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    cases hbs with
    | nil =>
      rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
      · have hbs := matchPattern_ctor0_inv hm; subst hbs
        obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv (by simpa using evArm)
        exact ixvmIo_stream_nil_sound hix evNil.toEvalFn
      · exfalso
        rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
        · exact matchPattern_ctor_mismatch hNe.symm hm2
        · exact Blake3Spec.selectArm_nil_inv hsel3
    | @cons b rest pB pR tailVal atB atR htl =>
      rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exact absurd hm1 (matchPattern_ctor_mismatch hNe)
      · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
        · simp only [World.matchPattern, matchPatternWith, hctorO, bne_self_eq_false,
            List.length_cons, List.length_nil, Bool.or_false] at hm2
          split at hm2
          · simp at hm2
          · simp [matchListWith, matchPatternWith] at hm2; subst hm2
            obtain ⟨vb, _, evLoadB, evBody⟩ := evalExprN_let_objNat_inv (by simpa using evArm)
            obtain ⟨_, evPB, hloadB⟩ := evalExprN_load_inv evLoadB
            obtain ⟨hlPB, rfl⟩ := evalExprN_var_inv evPB; simp at hlPB; subst hlPB
            simp [loadValue, atB] at hloadB
            obtain rfl := hloadB.symm
            obtain ⟨_, _, _, _, _, _, evB, evRecC, evConsFn⟩ := evalExprN_call2_inv' evBody
            obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evB; simp at hlB; subst hlB
            obtain ⟨d', _, _, hlt, evLoadR, evRecFn⟩ := evalExprN_call1_inv' evRecC
            obtain ⟨_, evPR, hloadR⟩ := evalExprN_load_inv evLoadR
            obtain ⟨hlPR, rfl⟩ := evalExprN_var_inv evPR; simp at hlPR; subst hlPR
            have htyR := htl.type_eq
            simp [loadValue, atR, htyR] at hloadR; subst hloadR
            obtain ⟨extTl, hRestS⟩ := ih d' hlt rest tailVal _ _ _ htl evRecFn
            obtain ⟨extC, b', hbEq, hStr⟩ := ixvmIo_stream_cons_sound hix hRestS evConsFn.toEvalFn
            have := u8_eq_of_field_eq' hInj hbEq; subst this
            exact ⟨extTl.trans extC, hStr⟩
        · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3

/-- **`S5-16` Operational Contract (`objSpineToStream_sound`).** -/
theorem objSpineToStream_sound {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {d : DataByteListDesc}
    (hNoColFn : hasDoubleColon (WitnessIO.objSpineToStreamName d).toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.objSpineToStreamName d)) ["xs"]
      (qualifyExprF F (WitnessIO.objSpineToStreamBody d)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : ObjSpineRel d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (qualified (WitnessIO.objSpineToStreamName d)) [v] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact objSpineToStream_sound_N hix hInj hNoColFn hNe hFn depth bs v r h h' hbs evN

/-- **`S5-16` Operational Contract (`streamToTailObjByteList_sound`):**
`Prog::_ixvm_stream_to_<D>_{fo,oo}` converts `ByteStreamRel` into `TailObjByteListRel`. -/
theorem streamToTailObjByteList_sound {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc} (headIsObj : Bool)
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColSpine : hasDoubleColon (WitnessIO.streamToObjSpineName d).toList = false)
    (hFnSpine : WorldHasFn world (qualified (WitnessIO.streamToObjSpineName d)) ["s"]
      (qualifyExprF F (WitnessIO.streamToObjSpineBody d)))
    (hFn : WorldHasFn world (qualified (WitnessIO.streamToTailObjByteListName d headIsObj)) ["s"]
      (qualifyExprF F (WitnessIO.streamToTailObjByteListBody d headIsObj)))
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world (qualified (WitnessIO.streamToTailObjByteListName d headIsObj)) [sPtr] h r h') :
    Heap.Extends h h' ∧
      TailObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor headIsObj h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have hplain : isPlainExpr (qualifyExprF F (WitnessIO.streamToTailObjByteListBody d headIsObj)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_streamToTailObjByteListBody d headIsObj
  obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain evN
  have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
  simp only [WitnessIO.streamToTailObjByteListBody, Lower.matchE, Lower.callE, Lower.vE,
    qualifyExprF, qualifyExpr, Lower.qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Option.map_some, qualifyName_of_noDC hNoCol,
    qualifyName_of_noDC hNoColSpine, hqStep, Nat.cast_zero] at body
  have h0 := evalExprN_step_branch_inv' hix (by simp) hbs body
  cases bs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := evalExprN_mkObjNil_inv h0
    exact ⟨Heap.Extends.refl _, .nil⟩
  | cons b rest =>
    obtain ⟨tailPtr, hTail, evCons⟩ := h0
    obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv evCons
    cases ha with | cons evHd t1 =>
    cases t1 with | cons evTl t2 =>
    cases t2
    cases headIsObj with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map] at evHd
      obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evHd; simp at hlB; subst hlB
      obtain ⟨_, vr, _, _, evRV, evFnS⟩ := evalExprN_call1_inv' evTl
      obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evRV; simp at hlR; subst hlR
      obtain ⟨extS, hSpine⟩ := streamToObjSpine_sound hix hNoColSpine hFnSpine hTail evFnS.toEvalFn
      exact ⟨extS, by simpa [instanceName, Instance.symbol] using TailObjByteListRel.cons (headIsObj := false) hSpine⟩
    | true =>
      simp only [↓reduceIte, Lower.natE, Lower.mk, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, qualifyName_objName] at evHd
      obtain ⟨vsN, haN, rfl⟩ := evalExprN_construct_inv evHd
      cases haN with | cons evB tN =>
      cases tN
      obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evB; simp at hlB; subst hlB
      obtain ⟨_, vr, _, _, evRV, evFnS⟩ := evalExprN_call1_inv' evTl
      obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evRV; simp at hlR; subst hlR
      obtain ⟨extS, hSpine⟩ := streamToObjSpine_sound hix hNoColSpine hFnSpine hTail evFnS.toEvalFn
      exact ⟨extS, by simpa [instanceName, Instance.symbol] using TailObjByteListRel.cons (headIsObj := true) hSpine⟩

/-- **`S5-16` Operational Contract (`tailObjByteListToStream_sound`):**
`Prog::_ixvm_<D>_{fo,oo}_to_stream` converts `TailObjByteListRel` into `ByteStreamRel`. -/
theorem tailObjByteListToStream_sound {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {d : DataByteListDesc} (headIsObj : Bool)
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColSpine : hasDoubleColon (WitnessIO.objSpineToStreamName d).toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFnSpine : WorldHasFn world (qualified (WitnessIO.objSpineToStreamName d)) ["xs"]
      (qualifyExprF F (WitnessIO.objSpineToStreamBody d)))
    (hFn : WorldHasFn world (qualified (WitnessIO.tailObjByteListToStreamName d headIsObj)) ["xs"]
      (qualifyExprF F (WitnessIO.tailObjByteListToStreamBody d headIsObj)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : TailObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor headIsObj h bs v)
    (ev : EvalFn world (qualified (WitnessIO.tailObjByteListToStreamName d headIsObj)) [v] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have hplain : isPlainExpr (qualifyExprF F (WitnessIO.tailObjByteListToStreamBody d headIsObj)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_tailObjByteListToStreamBody d headIsObj
  obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain evN
  have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
  have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
  simp only [WitnessIO.tailObjByteListToStreamBody, Lower.matchE, Lower.callE, Lower.vE,
    qualifyExprF, qualifyExpr, Lower.qualifyPat, Lower.qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Option.map_some, qualifyName_of_noDC hNoCol,
    qualifyName_of_noDC hNoColSpine, hqNil, hqCons] at body
  obtain ⟨vS, hMid, _, _, evS, hsel, evArm⟩ := evalExprN_match_inv' body
  obtain ⟨hlX, rfl⟩ := evalExprN_var_inv evS; simp at hlX; subst hlX
  have hctorD : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  have hctorO : constructorName [] (.named objQName []) = objQName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  cases hbs with
  | nil =>
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
    · have hbs := matchPattern_ctor0_inv hm; subst hbs
      obtain ⟨_, _, evNil⟩ := evalExprN_call0_inv (by simpa using evArm)
      exact ixvmIo_stream_nil_sound hix evNil.toEvalFn
    · exfalso
      rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
      · exact matchPattern_ctor_mismatch hNe.symm hm2
      · exact Blake3Spec.selectArm_nil_inv hsel3
  | @cons b rest tailVal hSpine =>
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
    · exact absurd hm1 (matchPattern_ctor_mismatch hNe)
    · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
      · have hMatchArm :
            EvalExprN world depth []
              [("b", .field (b.toNat : F)), ("rest", tailVal), ("xs",
                .construct (qualified d.enumName) d.consCtor
                  [if headIsObj then objByteVal b else .field (b.toNat : F), tailVal])]
              (.call "IxVMIO::stream_cons" (some [])
                [.var "b", .call (qualified (WitnessIO.objSpineToStreamName d)) (some []) [.var "rest"]])
              hMid r h' := by
          cases headIsObj with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Lower.qualifyPat, Aiur.Generic.Pattern.map] at hm2
            have hbs := matchPattern_ctor2_inv hm2; subst hbs; simpa using evArm
          | true =>
            simp only [↓reduceIte, Lower.pN, Lower.objTy, Lower.qualifyPat, Lower.qualifyTy,
              qualifyName_objName, Aiur.Generic.Pattern.map, List.map] at hm2
            have hbs := matchPattern_ctor2_objNat_inv hm2; subst hbs; simpa using evArm
        obtain ⟨_, _, _, _, _, _, evB, evSpC, evConsFn⟩ := evalExprN_call2_inv' hMatchArm
        obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evB; simp at hlB; subst hlB
        obtain ⟨_, _, _, _, evR, evSpFn⟩ := evalExprN_call1_inv' evSpC
        obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evR; simp at hlR; subst hlR
        obtain ⟨extS, hRestS⟩ := objSpineToStream_sound hix hInj hNoColSpine hNe hFnSpine hSpine evSpFn.toEvalFn
        obtain ⟨extC, b', hbEq, hStr⟩ := ixvmIo_stream_cons_sound hix hRestS evConsFn.toEvalFn
        have := u8_eq_of_field_eq' hInj hbEq; subst this
        exact ⟨extS.trans extC, hStr⟩
      · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3

private def objSpineToAddr32AuxLocal (d : DataByteListDesc) : Nat → Lower.Expr → Lower.Expr
  | 0, cur =>
    .letValue (Lower.pC d.nilCtor []) cur <|
    .array ((List.range 32).map fun i => Lower.vE (addrByteVarLocal i))
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (Lower.pC d.consCtor [.bind (addrPtrByteVarLocal idx), .bind (addrPtrRestVarLocal idx)]) cur <|
    .letValue (Lower.pN (.bind (addrByteVarLocal idx))) (.load (Lower.vE (addrPtrByteVarLocal idx))) <|
    objSpineToAddr32AuxLocal d k (.load (Lower.vE (addrPtrRestVarLocal idx)))

private theorem evalExpr_objSpineToAddr32Aux_sound {world : World F}
    {d : DataByteListDesc} (hNe : d.nilCtor ≠ d.consCtor) :
    ∀ (k : Nat), k ≤ 32 → ∀ (acc : List UInt8) (rest : List UInt8)
      (_ : acc.length = 32 - k) (locals : Environment F Nat) (cur : Lower.Expr)
      (vCur r : SourceValue F) (h h' : Heap F),
      (∀ v1 h1, EvalExpr world [] locals (qualifyExprF F cur) h v1 h1 → v1 = vCur ∧ h1 = h) →
      ObjSpineRel d.nilCtor d.consCtor h rest vCur →
      (∀ i (hi : i < 32 - k),
        locals.find? (·.1 == addrByteVarLocal i) =
          some (addrByteVarLocal i, .field ((acc[i]'(by omega)).toNat : F))) →
      EvalExpr world [] locals (qualifyExprF F (objSpineToAddr32AuxLocal d k cur)) h r h' →
      h' = h ∧ rest.length = k ∧
        r = .tuple ((acc ++ rest).map fun b => .field (b.toNat : F))
  | 0, _, acc, rest, hacc, locals, cur, vCur, r, h, h', hcur, hrel, hbind, ev => by
    simp only [objSpineToAddr32AuxLocal, Lower.pC, Lower.objTy, qualifyExprF, qualifyExpr,
      Lower.qualifyPat, Lower.qualifyTy, qualifyName_objName, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map_map] at ev
    cases ev with
    | letValue hv hm hb =>
      obtain ⟨rfl, rfl⟩ := hcur _ _ hv
      cases hrel with
      | nil =>
        have hbs := matchPattern_ctor0_inv hm; subst hbs
        have hbind' : ∀ i (hi : i < 32),
            locals.find? (·.1 == addrByteVarLocal i) =
              some (addrByteVarLocal i, .field ((acc[i]'(by omega)).toNat : F)) :=
          fun i hi => hbind i (by omega)
        obtain ⟨rfl, rfl⟩ := evalExpr_array_addrByteVars_inv (by omega) hbind'
          (by simpa [Function.comp_def, Lower.vE, qualifyExpr, Aiur.Generic.Expr.map] using hb)
        exact ⟨rfl, rfl, by simp⟩
      | cons _ _ _ => exact absurd hm (matchPattern_ctor_mismatch hNe)
  | k + 1, hk, acc, rest, hacc, locals, cur, vCur, r, h, h', hcur, hrel, hbind, ev => by
    simp only [objSpineToAddr32AuxLocal, Lower.pC, Lower.pN, Lower.objTy, Lower.vE, qualifyExprF,
      qualifyExpr, Lower.qualifyPat, Lower.qualifyTy, qualifyName_objName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    cases ev with
    | letValue hv hm hb =>
      rename_i vInp hMid bsPat
      obtain ⟨rfl, rfl⟩ := hcur _ _ hv
      cases hrel with
      | nil => exact absurd hm (matchPattern_ctor_mismatch hNe.symm)
      | @cons b tl pB pR tailVal atB atR htl =>
        have hbs := matchPattern_ctor2_inv hm; subst hbs
        obtain ⟨vb, hMid2, evLoadB, hb2⟩ := evalExpr_let_objNat_inv (by simpa using hb)
        cases evLoadB with
        | load evPB hloadB =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := .ptr (.enum objQName) pB) (by simp) evPB
          simp [loadValue, atB] at hloadB
          obtain rfl := hloadB.symm
          have hTlTy := htl.type_eq
          have hcurNext : ∀ v1 h1,
              EvalExpr world []
                ((addrByteVarLocal (31 - k), .field (b.toNat : F)) ::
                 (addrPtrByteVarLocal (31 - k), .ptr (.enum objQName) pB) ::
                 (addrPtrRestVarLocal (31 - k), .ptr (.enum objQName) pR) :: locals)
                (qualifyExprF F (.load (Lower.vE (addrPtrRestVarLocal (31 - k))))) hMid2 v1 h1 →
              v1 = tailVal ∧ h1 = hMid2 := by
            intro v1 h1 evL
            simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evL
            cases evL with
            | load evV hload =>
              have hne1 : (addrByteVarLocal (31 - k) == addrPtrRestVarLocal (31 - k)) = false :=
                beq_false_of_ne (addrByteVarLocal_ne_ptrRest _ _)
              have hne2 : (addrPtrByteVarLocal (31 - k) == addrPtrRestVarLocal (31 - k)) = false :=
                beq_false_of_ne (addrPtrByteVarLocal_ne_ptrRest _ _)
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq
                (v := .ptr (.enum objQName) pR) (by simp [hne1, hne2]) evV
              simp [loadValue, atR, hTlTy] at hload
              exact ⟨hload.symm, rfl⟩
          have hbindNext : ∀ i (hi : i < 32 - k),
              ((addrByteVarLocal (31 - k), .field (b.toNat : F)) ::
               (addrPtrByteVarLocal (31 - k), .ptr (.enum objQName) pB) ::
               (addrPtrRestVarLocal (31 - k), .ptr (.enum objQName) pR) :: locals).find?
                (·.1 == addrByteVarLocal i) =
                some (addrByteVarLocal i, .field (((acc ++ [b])[i]'(by simp [hacc]; omega)).toNat : F)) := by
            intro i hi
            by_cases heq : i = 31 - k
            · subst heq
              simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
              have hidx : 31 - k = acc.length := by omega
              simp [List.getElem_append_right (Nat.le_of_eq hidx.symm)]
            · have hneB : (addrByteVarLocal (31 - k) == addrByteVarLocal i) = false :=
                beq_false_of_ne (fun h => heq (addrByteVarLocal_inj h).symm)
              have hnePB : (addrPtrByteVarLocal (31 - k) == addrByteVarLocal i) = false :=
                beq_false_of_ne (fun h => addrByteVarLocal_ne_ptrByte i (31 - k) h.symm)
              have hnePR : (addrPtrRestVarLocal (31 - k) == addrByteVarLocal i) = false :=
                beq_false_of_ne (fun h => addrByteVarLocal_ne_ptrRest i (31 - k) h.symm)
              simp only [List.find?_cons, hneB, hnePB, hnePR]
              have hiLt : i < 32 - (k + 1) := by omega
              rw [hbind i hiLt]
              simp [List.getElem_append_left (by omega : i < acc.length)]
          have hrec := evalExpr_objSpineToAddr32Aux_sound hNe k (by omega)
            (acc ++ [b]) tl (by simp [hacc]; omega) _ _ tailVal r _ h' hcurNext htl hbindNext hb2
          obtain ⟨rfl, hlenTl, rfl⟩ := hrec
          exact ⟨rfl, by simp [hlenTl], by simp [List.append_assoc]⟩

/-- **`S5-16` Operational Contract (`objSpineToAddr32_sound`):**
`Prog::_ixvm_obj_<D>_to_addr32` unpacks any `ObjSpineRel` into `[Field; 32]`, checking
exact length `32` with zero heap mutation. -/
theorem objSpineToAddr32_sound {world : World F}
    {d : DataByteListDesc} (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.objSpineToAddr32Name d)) ["xs"]
      (qualifyExprF F (WitnessIO.objSpineToAddr32Body d)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : ObjSpineRel d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (qualified (WitnessIO.objSpineToAddr32Name d)) [v] h r h') :
    h' = h ∧ bs.length = 32 ∧ r = .tuple (bs.map fun b => .field (b.toNat : F)) := by
  have hplain : isPlainExpr (qualifyExprF F (WitnessIO.objSpineToAddr32Body d)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_objSpineToAddr32Body d
  obtain ⟨_, body⟩ := evalFn_plain_inv hFn hplain ev
  have heq : WitnessIO.objSpineToAddr32Body d = objSpineToAddr32AuxLocal d 32 (Lower.vE "xs") := rfl
  rw [heq] at body
  have hcur : ∀ v1 h1, EvalExpr world [] [("xs", v)] (qualifyExprF F (Lower.vE "xs")) h v1 h1 →
      v1 = v ∧ h1 = h := fun _ _ evV => by
    simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evV
    exact evalExpr_var_eq (v := v) rfl evV
  simpa using evalExpr_objSpineToAddr32Aux_sound hNe 32 (Nat.le_refl _) [] bs rfl
    [("xs", v)] (Lower.vE "xs") v r h h' hcur hbs (fun _ hi => absurd hi (Nat.not_lt_zero _)) body

/-- **`S5-16` Operational Contract (`tailObjByteListToAddr32_sound`):**
`Prog::_ixvm_<D>_{fo,oo}_to_addr32` unpacks any `TailObjByteListRel` into `[Field; 32]`,
checking exact length `32` with zero heap mutation. -/
theorem tailObjByteListToAddr32_sound {world : World F}
    {d : DataByteListDesc} (headIsObj : Bool)
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNe : d.nilCtor ≠ d.consCtor)
    (hFn : WorldHasFn world (qualified (WitnessIO.tailObjByteListToAddr32Name d headIsObj)) ["xs"]
      (qualifyExprF F (WitnessIO.tailObjByteListToAddr32Body d headIsObj)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : TailObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor headIsObj h bs v)
    (ev : EvalFn world (qualified (WitnessIO.tailObjByteListToAddr32Name d headIsObj)) [v] h r h') :
    h' = h ∧ bs.length = 32 ∧ r = .tuple (bs.map fun b => .field (b.toNat : F)) := by
  have hplain : isPlainExpr (qualifyExprF F (WitnessIO.tailObjByteListToAddr32Body d headIsObj)) = true := by
    rw [isPlainExpr_qualifyExprF]; exact WitnessIO.isPlainExpr_tailObjByteListToAddr32Body d headIsObj
  obtain ⟨_, body⟩ := evalFn_plain_inv hFn hplain ev
  have heq : WitnessIO.tailObjByteListToAddr32Body d headIsObj =
      .letValue (.construct (.named d.enumName []) d.consCtor
        [if headIsObj then Lower.pN (.bind (addrByteVarLocal 0)) else .bind (addrByteVarLocal 0),
         .bind (addrRestVarLocal 0)]) (Lower.vE "xs")
      (objSpineToAddr32AuxLocal d 31 (Lower.vE (addrRestVarLocal 0))) := rfl
  rw [heq] at body
  simp only [qualifyExprF, qualifyExpr, Lower.vE, Lower.qualifyPat, Lower.qualifyTy,
    qualifyName_of_noDC hNoCol, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  cases body with
  | letValue hv hm hb =>
    rename_i vInp hMid bsPat
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (v := v) rfl hv
    cases hbs with
    | nil => exact absurd hm (matchPattern_ctor_mismatch hNe.symm)
    | @cons b tl tailVal hSpine =>
      have hbNext :
          EvalExpr world []
            [(addrByteVarLocal 0, .field (b.toNat : F)),
             (addrRestVarLocal 0, tailVal),
             ("xs", .construct (qualified d.enumName) d.consCtor
                [if headIsObj then objByteVal b else .field (b.toNat : F), tailVal])]
            (qualifyExprF F (objSpineToAddr32AuxLocal d 31 (Lower.vE (addrRestVarLocal 0))))
            hMid r h' := by
        cases headIsObj with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Lower.qualifyPat, Aiur.Generic.Pattern.map] at hm
          have hbs := matchPattern_ctor2_inv hm; subst hbs
          simpa [qualifyExprF, Lower.vE] using hb
        | true =>
          simp only [↓reduceIte, Lower.pN, Lower.objTy, Lower.qualifyPat, Lower.qualifyTy,
            qualifyName_objName, Aiur.Generic.Pattern.map, List.map] at hm
          have hbs := matchPattern_ctor2_objNat_inv hm; subst hbs
          simpa [qualifyExprF, Lower.vE] using hb
      have hcur : ∀ v1 h1,
          EvalExpr world []
            [(addrByteVarLocal 0, .field (b.toNat : F)),
             (addrRestVarLocal 0, tailVal),
             ("xs", .construct (qualified d.enumName) d.consCtor
                [if headIsObj then objByteVal b else .field (b.toNat : F), tailVal])]
            (qualifyExprF F (Lower.vE (addrRestVarLocal 0))) hMid v1 h1 →
          v1 = tailVal ∧ h1 = hMid := by
        intro v1 h1 evV
        simp only [qualifyExprF, qualifyExpr, Lower.vE, Aiur.Generic.Expr.map] at evV
        have hneBR : (addrByteVarLocal 0 == addrRestVarLocal 0) = false :=
          beq_false_of_ne (addrByteVarLocal_ne_rest 0 0)
        exact evalExpr_var_eq (v := tailVal) (by simp [hneBR]) evV
      have hbind : ∀ i (hi : i < 32 - 31),
          ([(addrByteVarLocal 0, .field (b.toNat : F)),
            (addrRestVarLocal 0, tailVal),
            ("xs", .construct (qualified d.enumName) d.consCtor
               [if headIsObj then objByteVal b else .field (b.toNat : F), tailVal])] : Environment F Nat).find?
            (·.1 == addrByteVarLocal i) =
            some (addrByteVarLocal i, .field (([b][i]'(by omega)).toNat : F)) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; simp
      obtain ⟨rfl, hlenTl, rfl⟩ := evalExpr_objSpineToAddr32Aux_sound hNe 31 (by omega) [b] tl rfl
        _ _ tailVal r hMid h' hcur hSpine hbind hbNext
      exact ⟨rfl, by simp [hlenTl], by simp⟩

private def fields32ToObjSpineAuxLocal (d : DataByteListDesc) (fsVar : String) : Nat → Lower.Expr
  | 0 => Lower.mk d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    Lower.mk d.consCtor
      [.store (Lower.natE (.index (Lower.vE fsVar) idx)),
       .store (fields32ToObjSpineAuxLocal d fsVar k)]

private theorem evalExpr_fields32ToObjSpineAux_sound {world : World F}
    {d : DataByteListDesc} {fsVar : String} {locals : Environment F Nat}
    {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field))) :
    ∀ (k : Nat), k ≤ 32 → ∀ {h h' : Heap F} {r : SourceValue F},
      EvalExpr world [] locals (qualifyExprF F (fields32ToObjSpineAuxLocal d fsVar k)) h r h' →
      Heap.Extends h h' ∧ ObjSpineRel d.nilCtor d.consCtor h' (addr.toList.drop (32 - k)) r
  | 0, _, h, h', r, ev => by
    simp only [fields32ToObjSpineAuxLocal, Lower.mk, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map, List.map, qualifyName_objName] at ev
    cases ev with
    | construct ha =>
      cases ha
      have hdrop : addr.toList.drop 32 = [] := by simp [List.drop_eq_nil_iff]
      simp only [instanceName, Instance.symbol, hdrop]
      exact ⟨Heap.Extends.refl _, .nil⟩
  | k + 1, hk, h, h', r, ev => by
    simp only [fields32ToObjSpineAuxLocal, Lower.mk, Lower.natE, Lower.vE, qualifyExprF,
      qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_objName] at ev
    cases ev with
    | construct ha =>
      cases ha with | cons evStB t1 =>
      cases t1 with | cons evStR t2 =>
      cases t2
      cases evStB with
      | store evBNode =>
        cases evBNode with
        | construct haN =>
          cases haN with | cons evIdx tN =>
          cases tN
          cases evIdx with
          | index evV hproj =>
            have ⟨hvArr, hEqH⟩ := evalExpr_var_eq hlk evV
            rw [hvArr] at hproj
            rw [hEqH] at evStR ⊢
            have hidxLt : 31 - k < 32 := by omega
            simp only [projectValue, Aiur.Library.Blake3.addressToFields] at hproj
            rw [List.getElem?_eq_getElem (by simp; omega)] at hproj
            simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map,
              pure, Except.pure, Except.ok.injEq] at hproj
            subst hproj
            set b := addr[31 - k]'hidxLt
            have hBN : (Value.construct (instanceName [] objQName (some [])) "N"
                [.field (b.toNat : F)] : SourceValue F) = objByteVal b := by
              simp [instanceName, Instance.symbol]
            cases evStR with
            | store evSub =>
              rename_i vTail h1
              obtain ⟨extSub, hRelSub⟩ := evalExpr_fields32ToObjSpineAux_sound hlk k (by omega) evSub
              have hExtAll := ((Heap.Extends.snoc h _).trans extSub).trans (Heap.Extends.snoc h1 vTail)
              have hatB : (h1 ++ [vTail])[h.length]? = some (objByteVal b) := by
                have h0' : (h ++ [Value.construct (instanceName [] objQName (some [])) "N"
                    [.field (b.toNat : F)]])[h.length]? =
                    some (Value.construct (instanceName [] objQName (some [])) "N"
                      [.field (b.toNat : F)]) := by simp
                have h0'' := (extSub.trans (Heap.Extends.snoc h1 vTail)).getElem?_eq h0'
                simpa [hBN] using h0''
              have hatR : (h1 ++ [vTail])[h1.length]? = some vTail := by simp
              have hTyR := hRelSub.type_eq
              have hDropEq : addr.toList.drop (32 - (k + 1)) = b :: addr.toList.drop (32 - k) := by
                rw [show 32 - (k + 1) = 31 - k by omega, show 32 - k = (31 - k) + 1 by omega,
                  List.drop_eq_getElem_cons (by simp; omega)]
                simp [b]
              refine ⟨hExtAll, ?_⟩
              simp only [instanceName, Instance.symbol, hDropEq, Value.type, hTyR]
              exact ObjSpineRel.cons hatB hatR (ObjSpineRel.mono (Heap.Extends.snoc h1 vTail) hRelSub)

/-- **`S5-16` Operational Contract (`fields32ToObjSpineExpr_sound`):**
`WitnessIO.fields32ToObjSpineExpr` builds a 32-byte `ObjSpineRel` from `[Field; 32]`. -/
theorem fields32ToObjSpineExpr_sound {world : World F}
    {d : DataByteListDesc} {fsVar : String} {locals : Environment F Nat}
    {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (WitnessIO.fields32ToObjSpineExpr d fsVar)) h r h') :
    Heap.Extends h h' ∧ ObjSpineRel d.nilCtor d.consCtor h' addr.toList r := by
  have heq : WitnessIO.fields32ToObjSpineExpr d fsVar = fields32ToObjSpineAuxLocal d fsVar 32 := rfl
  rw [heq] at ev
  simpa using evalExpr_fields32ToObjSpineAux_sound hlk 32 (Nat.le_refl _) ev

/-- **`S5-16` Operational Contract (`fields32ToTailObjByteListExpr_sound`):**
`WitnessIO.fields32ToTailObjByteListExpr` builds a 32-byte `TailObjByteListRel` from `[Field; 32]`. -/
theorem fields32ToTailObjByteListExpr_sound {world : World F}
    {d : DataByteListDesc} (headIsObj : Bool) (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (WitnessIO.fields32ToTailObjByteListExpr d headIsObj fsVar)) h r h') :
    Heap.Extends h h' ∧
      TailObjByteListRel (qualified d.enumName) d.nilCtor d.consCtor headIsObj h' addr.toList r := by
  have heq : WitnessIO.fields32ToTailObjByteListExpr d headIsObj fsVar =
      .construct d.enumName (some []) d.consCtor
        [if headIsObj then Lower.natE (.index (Lower.vE fsVar) 0) else .index (Lower.vE fsVar) 0,
         fields32ToObjSpineAuxLocal d fsVar 31] := rfl
  rw [heq] at ev
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
    qualifyName_of_noDC hNoCol] at ev
  cases ev with
  | construct ha =>
    cases ha with | cons evHd t1 =>
    cases t1 with | cons evTl t2 =>
    cases t2
    have h0 : addr.toList = addr[0] :: addr.toList.drop (32 - 31) := by
      have := List.drop_eq_getElem_cons (l := addr.toList) (i := 0) (by simp)
      simpa using this
    cases headIsObj with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Lower.vE, qualifyExpr, Aiur.Generic.Expr.map] at evHd
      cases evHd with
      | index evV hproj =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
        simp only [projectValue, Aiur.Library.Blake3.addressToFields] at hproj
        rw [List.getElem?_eq_getElem (by simp)] at hproj
        simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map,
          pure, Except.pure, Except.ok.injEq] at hproj
        subst hproj
        obtain ⟨extTl, hRelTl⟩ := evalExpr_fields32ToObjSpineAux_sound hlk 31 (by omega) evTl
        refine ⟨extTl, ?_⟩
        rw [h0]
        simpa [instanceName, Instance.symbol] using TailObjByteListRel.cons (headIsObj := false) hRelTl
    | true =>
      simp only [↓reduceIte, Lower.natE, Lower.mk, Lower.vE, qualifyExpr, Aiur.Generic.Expr.map,
        List.map, qualifyName_objName] at evHd
      cases evHd with
      | construct haN =>
        cases haN with | cons evIdx tN =>
        cases tN
        cases evIdx with
        | index evV hproj =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
          simp only [projectValue, Aiur.Library.Blake3.addressToFields] at hproj
          rw [List.getElem?_eq_getElem (by simp)] at hproj
          simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map,
            pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          obtain ⟨extTl, hRelTl⟩ := evalExpr_fields32ToObjSpineAux_sound hlk 31 (by omega) evTl
          refine ⟨extTl, ?_⟩
          rw [h0]
          simpa [instanceName, Instance.symbol] using TailObjByteListRel.cons (headIsObj := true) hRelTl

end WitnessIOObjAndAddr32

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

#guard smokeCheckBoundHelpersWithMain0 == "ok"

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
#guard ParamsEntry.checkParamsReadersWorld smokeParamsReadersSource smokeParamsDesc == true
#guard checkHelpersNoUserCalls smokeParamsReadersSource == true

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

#guard smokeCheckWitnessIOAndTableStructure == "ok"

/-! ### Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.boundLoweredWorld_nonvacuous_with_main0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundLoweredWorld_nonvacuous_with_main0

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.typed_entry_backward_sound_bound_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_bound_nonvacuous

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.wireByteList_streamInBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireByteList_streamInBridge

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.wireByteList_blake3_hash_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireByteList_blake3_hash_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.wireByteList_blake3_hash_words_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireByteList_blake3_hash_words_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.unicodeChar_bigInAdapter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unicodeChar_bigInAdapter

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.unicodeChar_str_utf8_encode_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unicodeChar_str_utf8_encode_bigBoundSoundRelative

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.dataByteListToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dataByteListToAddr32_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.streamToObjByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamToObjByteList_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.objByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objByteListToStream_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.objByteListToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objByteListToAddr32_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.streamToObjSpine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamToObjSpine_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.objSpineToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objSpineToStream_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.tailObjByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tailObjByteListToStream_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.tailObjByteListToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tailObjByteListToAddr32_sound

/-- info: 'IxCC.AiurBackend.Sq5BoundAndAdapters.objSpineToAddr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objSpineToAddr32_sound

end CompileTimeGuardsAndAxioms

end IxCC.AiurBackend.Sq5BoundAndAdapters

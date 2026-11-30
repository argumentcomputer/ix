import IxCCAiur.ContainerPrimSpec
import IxCCAiur.KernelPrimLink

/-! # Certified Dynamic Container-Primitive Linking for `IxCCAiur` (`IxCCAiur.ContainerPrimLink`)

Provides certified demand-driven monomorphic-per-value-rep `@[circuit_intrinsic "ixvm.{table,map}.*"]`
lowering, `TypedRep` adapter synthesis, deduplicated multi-field linking, and end-to-end backward
simulation soundness bridging `IxCCAiur`-compiled programs to the verified pure immutable container
chips proved in `IxCCAiur.ContainerPrimSpec` — with zero TCB expansion and zero `IxCK` logic:

1. **Verified Container Primitive Taxonomy (`ContainerPrimOp`, 12 ops across 3 families)**:
   - Memoized `IdxTable` (`Lists::List<V>`):
     `"ixvm.table.{idx_nil,idx_cons,idx_drop,idx_lookup,idx_lookup_or_default}"`
     → `ContainerPrim::idx_*<V>`.
   - 16-way static radix `Idx16Table` (`&ContainerPrim::Idx16Node<V>`):
     `"ixvm.table.{idx16_empty,idx16_set,idx16_get}"`
     → `ContainerPrim::idx16_*<V>`.
   - 16-way `FlatRadixMap` (`&ContainerPrim::RadixNode<V>`):
     `"ixvm.map.{addr_empty,addr_insert,addr_find,addr_find_or_default}"`
     → `ContainerPrim::addr_*<V>`.
2. **Fail-Closed Monomorphic Value-Rep Guard (`isMonoValTy`) & Proved Adapters**:
   - Strictly permits only 1-column concrete monomorphic value types (`Field`, `&D<id>` pointer
     to a non-`Obj` nominal enum, or `Bytes::AddressRef` / `&[Field; 32]` / `&[UInt8::U8; 32]`);
     rejects `Obj`, `Prog::Obj`, `&Obj`, `&Prog::Obj`, and unbound type parameters fail-closed.
   - Synthesizes plain monomorphic adapters for `Prog::D<id>` option enums (`OptionEnumDesc`),
     `Prog::D<id>` value lists (`DataValListDesc` → `dataValListToListFn` / `listToDataValListFn`),
     and 8-word `DigestWords` keys (via `CompressionIntrinsics.findDigestWordsSpec` +
     `ContainerPrim::addr_of_words8`).
   - Proves operational `EvalFn` soundness for both generated list adapters
     (`eval_dataValListToList_sound`, `eval_listToDataValList_sound`).
3. **Lowering Pass (`lowerContainerPrimOps`, `lowerContainerPrimProgram`), Resolver & Validator**:
   - `resolveContainerPrimBindings` & fail-closed `validateContainerPrimBindings`,
   - Strictly plain (`Lower.isPlainExpr = true`) proofs (`containerPrimOpExpr_plain`,
     `containerPrimOpBody_plain`, `lowerContainerPrimExpr_plain`, `lowerContainerPrimFn_plain`,
     `lowerContainerPrimOps_plain`).
4. **Deduplicated Demand-Driven Multi-Field Linker & World Check**:
   - `usesContainerPrimLibrary`, `linkedProgramWithContainerPrimNat`,
     `linkedProgramWithContainerPrim`, `checkContainerPrimLinkedWorld`, and
     `checkContainerPrimLinkedWorld_sound`.
5. **Certified Per-Op & Whole-Program Backward Simulation Soundness**:
   - `ContainerPrimOpSpec` & `evalFn_containerPrimOp_sound` discharging all 12 ops directly from
     `ContainerPrimSpec.ContainerPrimContracts` for any concrete monomorphic value rep `valTy`,
   - Whole-program backward simulation (`lowerContainerPrimOpsCore_backward`,
     `lowerContainerPrimOps_backward`, `ContainerPrimLowerBridge`, concrete 3-field corollaries
     for Goldilocks / BN254 `Fr` / BLS12-381 `Fr`), and end-to-end `Claim.Accepted` /
     `ContainerPrimCert` composition.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ContainerPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_store_inv evalExprN_load_inv)
open IxCC.AiurBackend.Blake3Spec
  (evalExpr_var_eq selectArm_cons_inv)
open IxCC.AiurBackend.CompressionIntrinsics
  (findDigestWordsSpec AliasSpec checkAliasEntry LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld aliasEntry_sound_of_check)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF depth_characteristic_goldilocks depth_characteristic_bn254 depth_characteristic_bls12381
   natLimit_le_goldilocks natLimit_le_bn254 natLimit_le_bls12381
   val_natCast_lt_zmod vals_of_fields_zmod checkCompressionWorld_sound)
open IxCC.AiurBackend.FieldLowerProof
  (fieldCompatible64_bn254 fieldCompatible64_bls12381)
open IxCC.AiurBackend.KernelPrimSpec
  (evalExprN_var_eq evalExprN_call1_inv)
open IxCC.AiurBackend.KernelPrimLink
  (usesKernelPrimLibrary checkKernelPrimLinkedWorld checkKernelPrimLinkedWorld_sound)
open IxCC.AiurBackend.ContainerPrimSpec
  (addrRefTy idx16NodeEnum addrBucketEnum radixNodeEnum genericFnSym
   Idx16Tree RadixMap AddrRefRel RepIdx16Tree RepRadixMap loadValue_ptr_eq
   containerPrimModule checkContainerPrimWorld ContainerPrimContracts)

/-! ## Section 1: Verified Container Primitive Taxonomy & Monomorphic Value-Rep Guard -/

/-- Fail-closed 1-column monomorphic value-representation guard.
Accepts `Field`, any pointer `&D<id>` to a concrete non-`Obj` nominal enum (with zero type
parameters), and canonical 32-byte address pointers (`Bytes::AddressRef` / `&[Field; 32]` /
`&[UInt8::U8; 32]`). Strictly rejects `Obj`, `Prog::Obj`, `&Obj`, `&Prog::Obj`, unbound type
parameters, and multi-column aggregates. -/
def isMonoValTy : Lower.Ty → Bool
  | .field => true
  | .ptr (.named nm []) => nm != "Obj" && nm != "Prog::Obj"
  | .ptr (.array .field 32) => true
  | .ptr (.array (.named "UInt8::U8" []) 32) => true
  | .named "Bytes::AddressRef" [] => true
  | .named "Bytes::Stream" [] => true
  | _ => false

theorem isMonoValTy_qualifyTy {ty : Lower.Ty} (h : isMonoValTy ty = true) :
    isMonoValTy (qualifyTy ty) = true := by
  unfold isMonoValTy at h
  split at h
  · simp [qualifyTy, isMonoValTy]
  · next nm =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [qualifyTy, List.map_nil, isMonoValTy, Bool.and_eq_true, bne_iff_ne, ne_eq]
    unfold qualifyName
    split
    · exact h
    · refine ⟨?_, ?_⟩
      · intro heq
        simp only [qualified, moduleName] at heq
        have hch := congrArg (fun s => s.toList.head?) heq
        simp [String.toList_append] at hch
      · intro heq
        simp only [qualified, moduleName] at heq
        have hnm : nm = "Obj" := by
          have hlist := congrArg String.toList heq
          simp only [String.toList_append] at hlist
          exact String.toList_inj.mp (List.append_cancel_left hlist)
        exact h.1 hnm
  · simp [qualifyTy, isMonoValTy]
  · have hq : qualifyName "UInt8::U8" = "UInt8::U8" := by decide
    simp [qualifyTy, hq, isMonoValTy]
  · have hq : qualifyName "Bytes::AddressRef" = "Bytes::AddressRef" := by decide
    simp [qualifyTy, hq, isMonoValTy]
  · have hq : qualifyName "Bytes::Stream" = "Bytes::Stream" := by decide
    simp [qualifyTy, hq, isMonoValTy]
  · cases h

/-- Family classification for demand-gating `ContainerPrim` intrinsic lowering. -/
inductive ContainerPrimFamily where
  | idxTable
  | idx16Table
  | addrMap
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified pure immutable container operations backed by `ContainerPrimSpec.containerPrimModule`. -/
inductive ContainerPrimOp where
  -- Memoized IdxTable (`Lists::List<V>`, 5 ops)
  | idxNil
  | idxCons
  | idxDrop
  | idxLookup
  | idxLookupOrDefault
  -- 16-way static radix Idx16Table (`&ContainerPrim::Idx16Node<V>`, 3 ops)
  | idx16Empty
  | idx16Set
  | idx16Get
  -- 16-way FlatRadixMap (`&ContainerPrim::RadixNode<V>`, 4 ops)
  | addrEmpty
  | addrInsert
  | addrFind
  | addrFindOrDefault
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "ixvm.{table,map}.*"]` into a `ContainerPrimOp`. -/
def ContainerPrimOp.ofIntrinsicName? : String → Option ContainerPrimOp
  | "ixvm.table.idx_nil" => some .idxNil
  | "ixvm.table.idx_cons" => some .idxCons
  | "ixvm.table.idx_drop" => some .idxDrop
  | "ixvm.table.idx_lookup" => some .idxLookup
  | "ixvm.table.idx_lookup_or_default" => some .idxLookupOrDefault
  | "ixvm.table.idx16_empty" => some .idx16Empty
  | "ixvm.table.idx16_set" => some .idx16Set
  | "ixvm.table.idx16_get" => some .idx16Get
  | "ixvm.map.addr_empty" => some .addrEmpty
  | "ixvm.map.addr_insert" => some .addrInsert
  | "ixvm.map.addr_find" => some .addrFind
  | "ixvm.map.addr_find_or_default" => some .addrFindOrDefault
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `ContainerPrimOp`. -/
def ContainerPrimOp.intrinsicName : ContainerPrimOp → String
  | .idxNil => "ixvm.table.idx_nil"
  | .idxCons => "ixvm.table.idx_cons"
  | .idxDrop => "ixvm.table.idx_drop"
  | .idxLookup => "ixvm.table.idx_lookup"
  | .idxLookupOrDefault => "ixvm.table.idx_lookup_or_default"
  | .idx16Empty => "ixvm.table.idx16_empty"
  | .idx16Set => "ixvm.table.idx16_set"
  | .idx16Get => "ixvm.table.idx16_get"
  | .addrEmpty => "ixvm.map.addr_empty"
  | .addrInsert => "ixvm.map.addr_insert"
  | .addrFind => "ixvm.map.addr_find"
  | .addrFindOrDefault => "ixvm.map.addr_find_or_default"

/-- Target qualified generic function name in `ContainerPrimSpec.containerPrimModule`. -/
def ContainerPrimOp.qualifiedCall : ContainerPrimOp → String
  | .idxNil => "ContainerPrim::idx_nil"
  | .idxCons => "ContainerPrim::idx_cons"
  | .idxDrop => "ContainerPrim::idx_drop"
  | .idxLookup => "ContainerPrim::idx_lookup"
  | .idxLookupOrDefault => "ContainerPrim::idx_lookup_or_default"
  | .idx16Empty => "ContainerPrim::idx16_empty"
  | .idx16Set => "ContainerPrim::idx16_set"
  | .idx16Get => "ContainerPrim::idx16_get"
  | .addrEmpty => "ContainerPrim::addr_empty"
  | .addrInsert => "ContainerPrim::addr_insert"
  | .addrFind => "ContainerPrim::addr_find"
  | .addrFindOrDefault => "ContainerPrim::addr_find_or_default"

/-- Monomorphized Formal Aiur call symbol of `op` instantiated at `Lower.qualifyTy valTy`. -/
def ContainerPrimOp.instanceSymbol (op : ContainerPrimOp) (valTy : Lower.Ty) : String :=
  genericFnSym op.qualifiedCall (qualifyTy valTy)

/-- Container family of `op`. -/
def ContainerPrimOp.family : ContainerPrimOp → ContainerPrimFamily
  | .idxNil | .idxCons | .idxDrop | .idxLookup | .idxLookupOrDefault => .idxTable
  | .idx16Empty | .idx16Set | .idx16Get => .idx16Table
  | .addrEmpty | .addrInsert | .addrFind | .addrFindOrDefault => .addrMap

/-- Operand arity of `op`. -/
def ContainerPrimOp.arity : ContainerPrimOp → Nat
  | .idxNil | .idx16Empty | .addrEmpty => 0
  | .idxCons | .idxDrop | .idxLookup | .idx16Get | .addrFind => 2
  | .idxLookupOrDefault | .idx16Set | .addrInsert | .addrFindOrDefault => 3

/-- Canonical `Lists::List<valTy>` type. -/
def idxListTy (valTy : Lower.Ty) : Lower.Ty := .named "Lists::List" [valTy]

/-- Canonical `Options::Option<valTy>` type. -/
def optValTy (valTy : Lower.Ty) : Lower.Ty := .named "Options::Option" [valTy]

/-- Canonical `&ContainerPrim::Idx16Node<valTy>` pointer type. -/
def idx16PtrValTy (valTy : Lower.Ty) : Lower.Ty :=
  .ptr (.named "ContainerPrim::Idx16Node" [valTy])

/-- Canonical `&ContainerPrim::RadixNode<valTy>` pointer type. -/
def radixPtrValTy (valTy : Lower.Ty) : Lower.Ty :=
  .ptr (.named "ContainerPrim::RadixNode" [valTy])

/-- Canonical Formal Aiur parameter types of `op.qualifiedCall<valTy>`. -/
def ContainerPrimOp.canonicalParamTys (op : ContainerPrimOp) (valTy : Lower.Ty) : List Lower.Ty :=
  match op with
  | .idxNil => []
  | .idxCons => [valTy, idxListTy valTy]
  | .idxDrop => [idxListTy valTy, .field]
  | .idxLookup => [idxListTy valTy, .field]
  | .idxLookupOrDefault => [idxListTy valTy, .field, valTy]
  | .idx16Empty => []
  | .idx16Set => [idx16PtrValTy valTy, .field, valTy]
  | .idx16Get => [idx16PtrValTy valTy, .field]
  | .addrEmpty => []
  | .addrInsert => [radixPtrValTy valTy, addrRefTy, valTy]
  | .addrFind => [radixPtrValTy valTy, addrRefTy]
  | .addrFindOrDefault => [radixPtrValTy valTy, addrRefTy, valTy]

/-- Canonical Formal Aiur return type of `op.qualifiedCall<valTy>`. -/
def ContainerPrimOp.canonicalResultTy (op : ContainerPrimOp) (valTy : Lower.Ty) : Lower.Ty :=
  match op with
  | .idxNil | .idxCons | .idxDrop => idxListTy valTy
  | .idxLookup | .idx16Get | .addrFind => optValTy valTy
  | .idxLookupOrDefault | .addrFindOrDefault => valTy
  | .idx16Empty | .idx16Set => idx16PtrValTy valTy
  | .addrEmpty | .addrInsert => radixPtrValTy valTy

theorem ContainerPrimOp.ofIntrinsicName_intrinsicName (op : ContainerPrimOp) :
    ContainerPrimOp.ofIntrinsicName? op.intrinsicName = some op := by
  cases op <;> rfl

theorem ContainerPrimOp.canonicalParamTys_length (op : ContainerPrimOp) (valTy : Lower.Ty) :
    (op.canonicalParamTys valTy).length = op.arity := by
  cases op <;> rfl

theorem ContainerPrimOp.hasDoubleColon_qualifiedCall (op : ContainerPrimOp) :
    hasDoubleColon op.qualifiedCall.toList = true := by
  cases op <;> decide

theorem qualifyName_containerPrimOp (op : ContainerPrimOp) :
    qualifyName op.qualifiedCall = op.qualifiedCall := by
  simp [qualifyName, op.hasDoubleColon_qualifiedCall]

/-! ## Section 2: Monomorphic `TypedRep` Adapter Descriptors, Generators & Proved Soundness -/

/-- Descriptor of a 2-constructor monomorphic `Option`-like enum `Prog::D<id>` carrying a
monomorphic value type `valTy` (`isMonoValTy valTy = true`). -/
structure OptionEnumDesc where
  enumName : String
  noneCtor : String
  someCtor : String
  valTy : Lower.Ty
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a monomorphic `Option`-like `Prog::D<id>` enum matching `ty`. -/
def findOptionEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option OptionEnumDesc :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty && ed.constructors.length == 2 then
        match ed.constructors.find? (·.fields.isEmpty),
              ed.constructors.find? (fun c => c.fields.length == 1) with
        | some cNone, some cSome =>
          match cSome.fields with
          | [vt] =>
            if isMonoValTy vt then
              some { enumName := nm, noneCtor := cNone.name, someCtor := cSome.name, valTy := vt }
            else none
          | _ => none
        | _, _ => none
      else none
    | none => none
  | _ => none

/-- Descriptor of a 2-constructor 0-field monomorphic `Bool` enum `Prog::E<id>`. -/
structure BoolEnumDesc where
  enumName : String
  falseCtor : String
  trueCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a 2-constructor 0-field `Bool` enum matching `ty`. -/
def findBoolEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option BoolEnumDesc :=
  match ty with
  | .named nm [] =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty then
          match ed.constructors with
          | [c0, c1] =>
            if c0.fields.isEmpty && c1.fields.isEmpty then
              some { enumName := nm, falseCtor := c0.name, trueCtor := c1.name }
            else none
          | _ => none
        else none
      | none => none
  | _ => none

/-- Descriptor of a monomorphic `Prog::D<id>` value-list enum (2 constructors: nullary `nilCtor`
and binary `consCtor` carrying a monomorphic 1-column `elemTy` plus recursive `&D<id>` tail),
either unboxed (`boxed = false`, `.named nm []`) or pointer-boxed (`boxed = true`,
`.ptr (.named nm [])`, as emitted by `TypedRep.dataIsPtr` for cyclic lists). -/
structure DataValListDesc where
  enumName : String
  nilCtor : String
  consCtor : String
  elemTy : Lower.Ty
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Formal Aiur type of the list described by `d` (unboxed `D<id>` or boxed `&D<id>`). -/
def DataValListDesc.aiurTy (d : DataValListDesc) : Lower.Ty :=
  if d.boxed then .ptr (.named d.enumName []) else .named d.enumName []

/-- Inspect `enums` for a monomorphic `Prog::D<id>` value-list enum matching `ty`
(either unboxed `.named nm []` or boxed `.ptr (.named nm [])`). -/
def findDataValListDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DataValListDesc :=
  let (nm?, boxed) := match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | none => none
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty && ed.constructors.length == 2 then
          match ed.constructors.find? (·.fields.isEmpty) with
          | some cNil =>
            match ed.constructors.find? (fun c =>
                match c.fields with
                | [vt, .ptr (.named nm' [])] => nm' == nm && isMonoValTy vt
                | _ => false) with
            | some cCons =>
              match cCons.fields with
              | [vt, _] =>
                some { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name,
                       elemTy := vt, boxed := boxed }
              | _ => none
            | none => none
          | none => none
        else none
      | none => none

/-- Helper name for converting a `Prog::D<id>` value list to `Lists::List<d.elemTy>`. -/
def dataValListToListName (d : DataValListDesc) : String :=
  (if d.boxed then "_cp_pdlist_to_list_" else "_cp_dlist_to_list_") ++ d.enumName

/-- Helper name for converting `Lists::List<d.elemTy>` back to a `Prog::D<id>` value list. -/
def listToDataValListName (d : DataValListDesc) : String :=
  (if d.boxed then "_cp_list_to_pdlist_" else "_cp_list_to_dlist_") ++ d.enumName

/-- Body of the recursive `Prog::D<id> | &Prog::D<id> → Lists::List<d.elemTy>` adapter chip. -/
def dataValListToListBody (d : DataValListDesc) : Expr :=
  let scrut := if d.boxed then .load (vE "xs") else vE "xs"
  let tlArg := if d.boxed then vE "tl" else .load (vE "tl")
  matchE scrut
    [ (.construct (.named d.enumName []) d.nilCtor [],
       .call "ContainerPrim::idx_nil" (some [d.elemTy]) [])
    , (.construct (.named d.enumName []) d.consCtor [.bind "hd", .bind "tl"],
       .call "ContainerPrim::idx_cons" (some [d.elemTy])
         [vE "hd", callE (dataValListToListName d) [tlArg]]) ]

/-- Body of the recursive `Lists::List<d.elemTy> → Prog::D<id> | &Prog::D<id>` adapter chip. -/
def listToDataValListBody (d : DataValListDesc) : Expr :=
  let nilBody := .construct d.enumName (some []) d.nilCtor []
  let recCall := callE (listToDataValListName d) [vE "tl"]
  let consBody := .construct d.enumName (some []) d.consCtor
    [vE "hd", if d.boxed then recCall else .store recCall]
  matchE (.load (vE "xs"))
    [ (.construct (.named "Lists::Node" [d.elemTy]) "Nil" [],
       if d.boxed then .store nilBody else nilBody)
    , (.construct (.named "Lists::Node" [d.elemTy]) "Cons" [.bind "hd", .bind "tl"],
       if d.boxed then .store consBody else consBody) ]

/-- Generated `Lower.Fn` converting `Prog::D<id>` (unboxed or boxed) value lists to
`Lists::List<d.elemTy>`. -/
def dataValListToListFn (d : DataValListDesc) : Fn :=
  { name := dataValListToListName d
    typeParams := []
    params := [("xs", d.aiurTy)]
    result := idxListTy d.elemTy
    body := dataValListToListBody d
    isInline := false }

/-- Generated `Lower.Fn` converting `Lists::List<d.elemTy>` back to `Prog::D<id>`
(unboxed or boxed) value lists. -/
def listToDataValListFn (d : DataValListDesc) : Fn :=
  { name := listToDataValListName d
    typeParams := []
    params := [("xs", idxListTy d.elemTy)]
    result := d.aiurTy
    body := listToDataValListBody d
    isInline := false }

theorem isPlainExpr_dataValListToListBody (d : DataValListDesc) :
    isPlainExpr (dataValListToListBody d) = true := by
  unfold dataValListToListBody; cases d.boxed <;> rfl

theorem isPlainExpr_listToDataValListBody (d : DataValListDesc) :
    isPlainExpr (listToDataValListBody d) = true := by
  unfold listToDataValListBody; cases d.boxed <;> rfl

/-! ### Proved `EvalFn` Soundness of Monomorphic Value-List Adapters (`DataValListRel`) -/

section ValListAdapterSoundness

variable {F : Type}

/-- Representation relation for a monomorphic `Prog::D<id>` value list on heap `h`,
parametric over any heap-monotone element representation `R : Heap F → α → SourceValue F → Prop`. -/
inductive DataValListRel {α : Type*} (en nilCtor consCtor : String)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) :
    List α → SourceValue F → Prop where
  | nil : DataValListRel en nilCtor consCtor R h [] (.construct en nilCtor [])
  | cons {x : α} {xs : List α} {vh : SourceValue F} {addr : Nat} {vt : SourceValue F}
      (hhead : R h x vh)
      (atAddr : h[addr]? = some vt)
      (tail : DataValListRel en nilCtor consCtor R h xs vt) :
      DataValListRel en nilCtor consCtor R h (x :: xs)
        (.construct en consCtor [vh, .ptr (.enum en) addr])

theorem DataValListRel.mono {α : Type*} {en nilCtor consCtor : String}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {xs : List α} {v : SourceValue F},
      DataValListRel en nilCtor consCtor R h₁ xs v →
      DataValListRel en nilCtor consCtor R h₂ xs v
  | _, _, .nil => .nil
  | _, _, .cons hh hat htl =>
    .cons (hR ext hh) (ext.getElem?_eq hat) (DataValListRel.mono hR ext htl)

theorem DataValListRel.type_eq {α : Type*} {en nilCtor consCtor : String}
    {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {v : SourceValue F}
    (hr : DataValListRel en nilCtor consCtor R h xs v) :
    v.type = .enum en := by
  cases hr <;> simp

/-- Unified representation relation for an unboxed (`boxed = false`) or pointer-boxed
(`boxed = true`) monomorphic `Prog::D<id>` value list on heap `h`. -/
def DataValListValRel {α : Type*} (en nilCtor consCtor : String) (boxed : Bool)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) (xs : List α) (v : SourceValue F) : Prop :=
  if boxed then
    ∃ addr cell, v = .ptr (.enum en) addr ∧ h[addr]? = some cell ∧
      DataValListRel en nilCtor consCtor R h xs cell
  else
    DataValListRel en nilCtor consCtor R h xs v

theorem DataValListValRel.mono {α : Type*} {en nilCtor consCtor : String} {boxed : Bool}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) {xs : List α} {v : SourceValue F}
    (hr : DataValListValRel en nilCtor consCtor boxed R h₁ xs v) :
    DataValListValRel en nilCtor consCtor boxed R h₂ xs v := by
  unfold DataValListValRel at hr ⊢
  cases boxed
  · exact hr.mono hR ext
  · obtain ⟨addr, cell, rfl, hcell, hrel⟩ := hr
    exact ⟨addr, cell, rfl, ext.getElem?_eq hcell, hrel.mono hR ext⟩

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
        | cons _ _ =>
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast'
          simp only [List.cons_append, List.nil_append, hasDoubleColon, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Or.inl hlast', hb⟩
      | cons _ _ =>
        simp only [hasDoubleColon, Bool.or_eq_false_iff] at ha
        simp only [List.cons_append, hasDoubleColon, Bool.or_eq_false_iff]
        exact ⟨ha.1, ih b ha.2 hb (by rw [List.getLast?_cons_cons] at hlast'; exact hlast')⟩
  exact aux pfx.toList s.toList hp hs hlast

private theorem qualifyName_eq_of_no_colon {s : String} (hno : hasDoubleColon s.toList = false) :
    qualifyName s = qualified s := by
  simp [qualifyName, hno]

private theorem qualifyName_dataValListToList (d : DataValListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    qualifyName (dataValListToListName d) = qualified (dataValListToListName d) := by
  have hf : hasDoubleColon (dataValListToListName d).toList = false := by
    unfold dataValListToListName
    cases d.boxed <;> exact hasDoubleColon_append_of_false (by decide) hno (by decide)
  simp [qualifyName, hf]

private theorem qualifyName_listToDataValList (d : DataValListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    qualifyName (listToDataValListName d) = qualified (listToDataValListName d) := by
  have hf : hasDoubleColon (listToDataValListName d).toList = false := by
    unfold listToDataValListName
    cases d.boxed <;> exact hasDoubleColon_append_of_false (by decide) hno (by decide)
  simp [qualifyName, hf]

variable [Field F] [DecidableEq F]

private theorem eval_dataValListToList_N {α : Type} {world : World F}
    (c : ContainerPrimContracts world) (d : DataValListDesc)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (dataValListToListName d)) ["xs"]
      (qualifyExprF F (dataValListToListBody d))) :
    ∀ (depth : Nat) {xs : List α} {v r : SourceValue F} {h h' : Heap F},
      DataValListValRel (qualified d.enumName) d.nilCtor d.consCtor d.boxed R h xs v →
      EvalFnN world depth (qualified (dataValListToListName d)) [v] h r h' →
      Heap.Extends h h' ∧
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName (qualifyTy d.elemTy)) R h' xs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro xs v r h h' hrel evN
    have hplain : isPlainExpr (qualifyExprF F (dataValListToListBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_dataValListToListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hqEn := qualifyName_eq_of_no_colon hno
    have hqSelf := qualifyName_dataValListToList d hno
    have hqNil : qualifyName "ContainerPrim::idx_nil" = "ContainerPrim::idx_nil" := by decide
    have hqCons : qualifyName "ContainerPrim::idx_cons" = "ContainerPrim::idx_cons" := by decide
    have hCtorNm : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    cases hb : d.boxed with
    | false =>
      simp only [DataValListValRel, hb, Bool.false_eq_true, ↓reduceIte] at hrel
      simp only [dataValListToListBody, hb, Bool.false_eq_true, ↓reduceIte, matchE, vE, callE,
        qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map, Option.map_some, hqEn, hqSelf, hqNil, hqCons] at body
      cases body with
      | matchValue evScr hsel evArm =>
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        cases hrel with
        | nil =>
          rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm1
            subst hm1
            cases evArm with
            | call _ ea calNil =>
              cases ea
              have hInst : instanceName [] "ContainerPrim::idx_nil" (some [qualifyTy d.elemTy]) =
                  genericFnSym "ContainerPrim::idx_nil" (qualifyTy d.elemTy) := by
                simp [instanceName, genericFnSym]
              rw [hInst] at calNil
              exact c.idx_nil (qualifyTy d.elemTy) R _ _ _ calNil.toEvalFn
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno1
        | @cons hd rest vh _ vt hh hat htl =>
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm2
              subst hm2
              cases evArm with
              | call _ ea calCons =>
                cases ea with
                | cons evhd ea1 =>
                  cases ea1 with
                  | cons evtl ea2 =>
                    cases ea2
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
                    obtain ⟨d', vt', _, hlt, evt', calRec⟩ := evalExprN_call1_inv evtl
                    obtain ⟨vptr, evptr, hload⟩ := evalExprN_load_inv evt'
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evptr
                    obtain rfl := loadValue_ptr_eq hat htl.type_eq hload
                    have htlVal : DataValListValRel (qualified d.enumName) d.nilCtor d.consCtor
                        d.boxed R h rest vt := by
                      simp only [DataValListValRel, hb, Bool.false_eq_true, ↓reduceIte]; exact htl
                    obtain ⟨ext1, hrec⟩ := ih d' hlt htlVal calRec
                    have hInst : instanceName [] "ContainerPrim::idx_cons" (some [qualifyTy d.elemTy]) =
                        genericFnSym "ContainerPrim::idx_cons" (qualifyTy d.elemTy) := by
                      simp [instanceName, genericFnSym]
                    rw [hInst] at calCons
                    obtain ⟨ext2, hcons⟩ := c.idx_cons (qualifyTy d.elemTy) R hR hd rest vh _ _ _ _
                      (hR ext1 hh) hrec calCons.toEvalFn
                    exact ⟨ext1.trans ext2, hcons⟩
            · exfalso
              simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno2
    | true =>
      simp only [DataValListValRel, hb, ↓reduceIte] at hrel
      obtain ⟨addr, cell, rfl, hcell, hrel⟩ := hrel
      simp only [dataValListToListBody, hb, ↓reduceIte, matchE, vE, callE,
        qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map, Option.map_some, hqEn, hqSelf, hqNil, hqCons] at body
      cases body with
      | matchValue evScr hsel evArm =>
        obtain ⟨vptr, evptr, hload⟩ := evalExprN_load_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evptr
        obtain rfl := loadValue_ptr_eq hcell hrel.type_eq hload
        cases hrel with
        | nil =>
          rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm1
            subst hm1
            cases evArm with
            | call _ ea calNil =>
              cases ea
              have hInst : instanceName [] "ContainerPrim::idx_nil" (some [qualifyTy d.elemTy]) =
                  genericFnSym "ContainerPrim::idx_nil" (qualifyTy d.elemTy) := by
                simp [instanceName, genericFnSym]
              rw [hInst] at calNil
              exact c.idx_nil (qualifyTy d.elemTy) R _ _ _ calNil.toEvalFn
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno1
        | @cons hd rest vh addr' vt hh hat htl =>
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm2
              subst hm2
              cases evArm with
              | call _ ea calCons =>
                cases ea with
                | cons evhd ea1 =>
                  cases ea1 with
                  | cons evtl ea2 =>
                    cases ea2
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
                    obtain ⟨d', vt', _, hlt, evt', calRec⟩ := evalExprN_call1_inv evtl
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
                    have htlVal : DataValListValRel (qualified d.enumName) d.nilCtor d.consCtor
                        d.boxed R h rest (.ptr (.enum (qualified d.enumName)) addr') := by
                      simp only [DataValListValRel, hb, ↓reduceIte]
                      exact ⟨addr', vt, rfl, hat, htl⟩
                    obtain ⟨ext1, hrec⟩ := ih d' hlt htlVal calRec
                    have hInst : instanceName [] "ContainerPrim::idx_cons" (some [qualifyTy d.elemTy]) =
                        genericFnSym "ContainerPrim::idx_cons" (qualifyTy d.elemTy) := by
                      simp [instanceName, genericFnSym]
                    rw [hInst] at calCons
                    obtain ⟨ext2, hcons⟩ := c.idx_cons (qualifyTy d.elemTy) R hR hd rest vh _ _ _ _
                      (hR ext1 hh) hrec calCons.toEvalFn
                    exact ⟨ext1.trans ext2, hcons⟩
            · exfalso
              simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Proved `EvalFn` Soundness of `dataValListToListFn`**:
converts any well-formed monomorphic `Prog::D<id>` value list (unboxed or boxed) into a canonical
`Lists::List<qualifyTy d.elemTy>` (`Aiur.Library.List.RepList`) with monotonic heap extension. -/
theorem eval_dataValListToList_sound {α : Type} {world : World F}
    (c : ContainerPrimContracts world) (d : DataValListDesc)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (dataValListToListName d)) ["xs"]
      (qualifyExprF F (dataValListToListBody d)))
    {xs : List α} {v r : SourceValue F} {h h' : Heap F}
    (hrel : DataValListValRel (qualified d.enumName) d.nilCtor d.consCtor d.boxed R h xs v)
    (ev : EvalFn world (qualified (dataValListToListName d)) [v] h r h') :
    Heap.Extends h h' ∧
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName (qualifyTy d.elemTy)) R h' xs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_dataValListToList_N c d hR hno hfn depth hrel evN

private theorem eval_listToDataValList_N {α : Type*} {world : World F}
    (d : DataValListDesc)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (listToDataValListName d)) ["xs"]
      (qualifyExprF F (listToDataValListBody d))) :
    ∀ (depth : Nat) {xs : List α} {p r : SourceValue F} {h h' : Heap F},
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName (qualifyTy d.elemTy)) R h xs p →
      EvalFnN world depth (qualified (listToDataValListName d)) [p] h r h' →
      Heap.Extends h h' ∧
      DataValListValRel (qualified d.enumName) d.nilCtor d.consCtor d.boxed R h' xs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro xs p r h h' hp evN
    have hplain : isPlainExpr (qualifyExprF F (listToDataValListBody d)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_listToDataValListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hqEn := qualifyName_eq_of_no_colon hno
    have hqSelf := qualifyName_listToDataValList d hno
    have hqNode : qualifyName "Lists::Node" = "Lists::Node" := by decide
    have hCtorNm : constructorName [] (.named "Lists::Node" [qualifyTy d.elemTy]) =
        Aiur.Library.List.nodeEnumName (qualifyTy d.elemTy) := by
      simp [constructorName, Aiur.Library.List.nodeEnumName, Generic.Ty.toCore]
    have hInst : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
      simp [instanceName, Instance.symbol]
    cases hb : d.boxed with
    | false =>
      simp only [listToDataValListBody, hb, Bool.false_eq_true, ↓reduceIte, matchE, vE, callE,
        qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map, Option.map_some, hqEn, hqSelf, hqNode] at body
      cases body with
      | matchValue evLoad hsel evArm =>
        obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
        cases hp with
        | nil hcell =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm1
            subst hm1
            cases evArm with
            | construct ea =>
              cases ea
              rw [hInst]
              refine ⟨Heap.Extends.refl h, ?_⟩
              simp only [DataValListValRel, hb, Bool.false_eq_true, ↓reduceIte]
              exact .nil
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno1
        | cons hcell hhead htail =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm2
              subst hm2
              cases evArm with
              | construct ea =>
                cases ea with
                | cons evhd ea1 =>
                  cases ea1 with
                  | cons evStore ea2 =>
                    cases ea2
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
                    obtain ⟨vt, _, evRec, rfl, rfl⟩ := evalExprN_store_inv evStore
                    obtain ⟨d', vtl', _, hlt, evtl', calRec⟩ := evalExprN_call1_inv evRec
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
                    obtain ⟨ext1, htlVal⟩ := ih d' hlt htail calRec
                    simp only [DataValListValRel, hb, Bool.false_eq_true, ↓reduceIte] at htlVal
                    have ext2 := ext1.trans (Heap.Extends.snoc _ vt)
                    rw [htlVal.type_eq, hInst]
                    refine ⟨ext2, ?_⟩
                    simp only [DataValListValRel, hb, Bool.false_eq_true, ↓reduceIte]
                    exact .cons (hR ext2 hhead) (by simp) (htlVal.mono hR (Heap.Extends.snoc _ vt))
            · exfalso
              simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno2
    | true =>
      simp only [listToDataValListBody, hb, ↓reduceIte, matchE, vE, callE,
        qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map, Option.map_some, hqEn, hqSelf, hqNode] at body
      cases body with
      | matchValue evLoad hsel evArm =>
        obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
        cases hp with
        | nil hcell =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm1
            subst hm1
            obtain ⟨vn, _, evCon, rfl, rfl⟩ := evalExprN_store_inv evArm
            cases evCon with
            | construct ea =>
              cases ea
              rw [hInst]
              let cell : SourceValue F := .construct (qualified d.enumName) d.nilCtor []
              refine ⟨Heap.Extends.snoc h cell, ?_⟩
              simp only [DataValListValRel, hb, ↓reduceIte]
              exact ⟨h.length, cell, by simp only [cell, Value.type], by simp [cell], .nil⟩
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno1
        | cons (headVal := vh) hcell hhead htail =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm2
              subst hm2
              obtain ⟨vc, _, evCon, rfl, rfl⟩ := evalExprN_store_inv evArm
              cases evCon with
              | construct ea =>
                cases ea with
                | cons evhd ea1 =>
                  cases ea1 with
                  | cons evRec ea2 =>
                    cases ea2
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
                    obtain ⟨d', vtl', _, hlt, evtl', calRec⟩ := evalExprN_call1_inv evRec
                    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
                    obtain ⟨ext1, htlVal⟩ := ih d' hlt htail calRec
                    simp only [DataValListValRel, hb, ↓reduceIte] at htlVal
                    obtain ⟨addr1, vt1, rfl, hat1, htlRel⟩ := htlVal
                    rw [hInst]
                    let cell : SourceValue F :=
                      .construct (qualified d.enumName) d.consCtor
                        [vh, .ptr (.enum (qualified d.enumName)) addr1]
                    have extSnoc := Heap.Extends.snoc _ cell
                    have ext2 := ext1.trans extSnoc
                    refine ⟨ext2, ?_⟩
                    simp only [DataValListValRel, hb, ↓reduceIte]
                    exact ⟨_, cell, by simp only [cell, Value.type], by simp [cell],
                      .cons (hR ext2 hhead) (extSnoc.getElem?_eq hat1) (htlRel.mono hR extSnoc)⟩
            · exfalso
              simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- **Proved `EvalFn` Soundness of `listToDataValListFn`**:
converts any canonical `Lists::List<qualifyTy d.elemTy>` (`Aiur.Library.List.RepList`) into a
well-formed monomorphic `Prog::D<id>` value list (unboxed or boxed) with monotonic heap extension. -/
theorem eval_listToDataValList_sound {α : Type*} {world : World F}
    (d : DataValListDesc)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (listToDataValListName d)) ["xs"]
      (qualifyExprF F (listToDataValListBody d)))
    {xs : List α} {p r : SourceValue F} {h h' : Heap F}
    (hp : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName (qualifyTy d.elemTy)) R h xs p)
    (ev : EvalFn world (qualified (listToDataValListName d)) [p] h r h') :
    Heap.Extends h h' ∧
    DataValListValRel (qualified d.enumName) d.nilCtor d.consCtor d.boxed R h' xs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_listToDataValList_N d hR hno hfn depth hp evN

end ValListAdapterSoundness

/-! ## Section 3: Lowering Pass, Resolver, Validator & Plainness Preservation -/

private def unwrapIdxListParam (enums : List Aiur.Generic.EnumDecl) (valTy : Lower.Ty)
    (p : String × Lower.Ty) : Option Expr :=
  if p.2 == idxListTy valTy then some (vE p.1)
  else
    match findDataValListDesc enums p.2 with
    | some d => if d.elemTy == valTy then some (callE (dataValListToListName d) [vE p.1]) else none
    | none => none

private def wrapIdxListResult (enums : List Aiur.Generic.EnumDecl) (valTy resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == idxListTy valTy then some raw
  else
    match findDataValListDesc enums resultTy with
    | some d => if d.elemTy == valTy then some (callE (listToDataValListName d) [raw]) else none
    | none => none

private def wrapOptionResult (enums : List Aiur.Generic.EnumDecl) (valTy resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == optValTy valTy then some raw
  else
    match findOptionEnumDesc enums resultTy with
    | some od =>
      if od.valTy == valTy then
        some (matchE raw
          [ (.construct (.named "Options::Option" [valTy]) "None" [],
             .construct od.enumName (some []) od.noneCtor [])
          , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"],
             .construct od.enumName (some []) od.someCtor [vE "_cp_ov"]) ])
      else none
    | none => none

private def wrapIdx16GetResult (enums : List Aiur.Generic.EnumDecl) (valTy resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  match wrapOptionResult enums valTy resultTy raw with
  | some e => some e
  | none =>
    if valTy == .field then
      if resultTy == .field then
        some (matchE raw
          [ (.construct (.named "Options::Option" [.field]) "None" [], litE 0)
          , (.construct (.named "Options::Option" [.field]) "Some" [.bind "_cp_ov"], vE "_cp_ov") ])
      else
        match findBoolEnumDesc enums resultTy with
        | some bd =>
          some (matchE raw
            [ (.construct (.named "Options::Option" [.field]) "None" [],
               .construct bd.enumName (some []) bd.falseCtor [])
            , (.construct (.named "Options::Option" [.field]) "Some" [.wildcard],
               .construct bd.enumName (some []) bd.trueCtor []) ])
        | none => none
    else none

private def unwrapAddrKeyParam (enums : List Aiur.Generic.EnumDecl)
    (p : String × Lower.Ty) : Option (Expr × (Expr → Expr)) :=
  if p.2 == addrRefTy then some (vE p.1, id)
  else
    match findDigestWordsSpec enums p.2 with
    | some (dKey, isObjs) =>
      let varNames := (List.range 8).map fun i => "_cp_dw_" ++ p.1 ++ "_" ++ String.ofList (Lower.natDigits i)
      let pats : List Pat := (List.range 8).map fun i =>
        let v := varNames[i]?.getD "_cp_dw"
        if isObjs[i]?.getD false then Lower.pN (.bind v) else .bind v
      let pat : Pat := .construct (.named dKey.enumName []) dKey.mkCtor pats
      some (callE "ContainerPrim::addr_of_words8" (varNames.map vE),
        fun body => .letValue pat (vE p.1) body)
    | none => none

private def idxListParamAdapters (enums : List Aiur.Generic.EnumDecl) (valTy ty : Lower.Ty) : List Fn :=
  match findDataValListDesc enums ty with
  | some d => if d.elemTy == valTy then [dataValListToListFn d] else []
  | none => []

private def idxListResultAdapters (enums : List Aiur.Generic.EnumDecl) (valTy ty : Lower.Ty) : List Fn :=
  match findDataValListDesc enums ty with
  | some d => if d.elemTy == valTy then [listToDataValListFn d] else []
  | none => []

/-- Binding of a lowered `Prog` function `fnName` to a monomorphic instantiation
`op<valTy>` of a verified `ContainerPrimOp`. -/
structure ContainerPrimBinding where
  fnName : String
  op : ContainerPrimOp
  valTy : Lower.Ty
  canInline : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for `lowerContainerPrimOps` and `lowerContainerPrimProgram`. -/
structure ContainerPrimConfig where
  bindings : List ContainerPrimBinding := []
  enums : List Aiur.Generic.EnumDecl := []
  enableIdxTable : Bool := true
  enableIdx16Table : Bool := true
  enableAddrMap : Bool := true
  inlineOps : Bool := true
  pruneRoots : Option (List String) := none
  deriving BEq, Repr, Inhabited

/-- Whether `op` is enabled under `cfg`. -/
def containerPrimOpEnabled (cfg : ContainerPrimConfig) (op : ContainerPrimOp) : Bool :=
  match op.family with
  | .idxTable => cfg.enableIdxTable
  | .idx16Table => cfg.enableIdx16Table
  | .addrMap => cfg.enableAddrMap

/-- Direct inline Formal Aiur expression for a canonical-ABI monomorphic `ContainerPrimOp`. -/
def containerPrimOpExpr (op : ContainerPrimOp) (valTy : Lower.Ty) (xs : List Expr) : Option Expr :=
  if isMonoValTy valTy && xs.length == op.arity then
    some (.call op.qualifiedCall (some [valTy]) xs)
  else none

/-- Enum-adapted `TypedRep` body synthesis (used when `enums ≠ []` and `isMonoValTy valTy`). -/
def containerPrimAdaptedBody (enums : List Aiur.Generic.EnumDecl) (op : ContainerPrimOp)
    (valTy : Lower.Ty) (params : List (String × Lower.Ty)) (resultTy : Lower.Ty) : Option Expr :=
  if !isMonoValTy valTy then none
  else
    match op, params with
    | .idxNil, [] =>
      wrapIdxListResult enums valTy resultTy (.call op.qualifiedCall (some [valTy]) [])
    | .idxCons, [(hd, hdTy), ptl] =>
      if hdTy == valTy then
        match unwrapIdxListParam enums valTy ptl with
        | some tlE =>
          wrapIdxListResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [vE hd, tlE])
        | none => none
      else none
    | .idxDrop, [pl, (idx, idxTy)] =>
      if idxTy == .field then
        match unwrapIdxListParam enums valTy pl with
        | some lE =>
          wrapIdxListResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [lE, vE idx])
        | none => none
      else none
    | .idxLookup, [p0, p1] =>
      if p1.2 == .field then
        match unwrapIdxListParam enums valTy p0 with
        | some lE =>
          wrapOptionResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [lE, vE p1.1])
        | none => none
      else if p0.2 == .field then
        match unwrapIdxListParam enums valTy p1 with
        | some lE =>
          wrapOptionResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [lE, vE p0.1])
        | none => none
      else none
    | .idxLookupOrDefault, [pl, (idx, idxTy), (dv, dvTy)] =>
      if idxTy == .field && dvTy == valTy && resultTy == valTy then
        match unwrapIdxListParam enums valTy pl with
        | some lE => some (.call op.qualifiedCall (some [valTy]) [lE, vE idx, vE dv])
        | none => none
      else none
    | .idx16Empty, [] =>
      if resultTy == idx16PtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [])
      else none
    | .idx16Set, [(pn, pnTy), (idx, idxTy), (val, vTy)] =>
      if pnTy == idx16PtrValTy valTy && idxTy == .field && vTy == valTy &&
          resultTy == idx16PtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [vE pn, vE idx, vE val])
      else none
    | .idx16Set, [(pn, pnTy), (idx, idxTy)] =>
      if valTy == .field && pnTy == idx16PtrValTy valTy && idxTy == .field &&
          resultTy == idx16PtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [vE pn, vE idx, litE 1])
      else none
    | .idx16Get, [(pn, pnTy), (idx, idxTy)] =>
      if pnTy == idx16PtrValTy valTy && idxTy == .field then
        wrapIdx16GetResult enums valTy resultTy
          (.call op.qualifiedCall (some [valTy]) [vE pn, vE idx])
      else none
    | .addrEmpty, [] =>
      if resultTy == radixPtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [])
      else none
    | .addrInsert, [(pn, pnTy), pk, (val, vTy)] =>
      if pnTy == radixPtrValTy valTy && vTy == valTy && resultTy == radixPtrValTy valTy then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          some (wK (.call op.qualifiedCall (some [valTy]) [vE pn, kE, vE val]))
        | none => none
      else none
    | .addrFind, [(pn, pnTy), pk] =>
      if pnTy == radixPtrValTy valTy then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          (wrapOptionResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [vE pn, kE])).map wK
        | none => none
      else none
    | .addrFindOrDefault, [(pn, pnTy), pk, (dv, dvTy)] =>
      if pnTy == radixPtrValTy valTy && dvTy == valTy && resultTy == valTy then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          some (wK (.call op.qualifiedCall (some [valTy]) [vE pn, kE, vE dv]))
        | none => none
      else none
    | .addrFindOrDefault, [(pn, pnTy), pk] =>
      if valTy == .field && pnTy == radixPtrValTy valTy && resultTy == .field then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          some (wK (.call op.qualifiedCall (some [valTy]) [vE pn, kE, litE 0]))
        | none => none
      else none
    | _, _ => none

/-- Unified function-body lowering for a monomorphic `ContainerPrimOp<valTy>`:
1. Enforces `isMonoValTy valTy = true` fail-closed (never `Prog::Obj`),
2. Direct canonical `ContainerPrim` ABI (`params.map Prod.snd == op.canonicalParamTys valTy` and
   `resultTy == op.canonicalResultTy valTy`),
3. Monomorphic enum-adapted `TypedRep` ABI when `!enums.isEmpty`. -/
def containerPrimOpBody (op : ContainerPrimOp) (valTy : Lower.Ty)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl := []) : Option Expr :=
  if !isMonoValTy valTy then none
  else if params.map Prod.snd == op.canonicalParamTys valTy &&
      resultTy == op.canonicalResultTy valTy then
    some (.call op.qualifiedCall (some [valTy]) (params.map fun p => vE p.1))
  else if !enums.isEmpty then
    containerPrimAdaptedBody enums op valTy params resultTy
  else none

/-- Infer a concrete monomorphic value type `valTy` (`isMonoValTy valTy = true`) for `op`
from a lowered function's parameter types, return type, and enum declarations. -/
def inferContainerValTy? (enums : List Aiur.Generic.EnumDecl) (op : ContainerPrimOp)
    (paramTys : List Lower.Ty) (resultTy : Lower.Ty) : Option Lower.Ty :=
  let fromOptionResult : Option Lower.Ty :=
    match resultTy with
    | .named "Options::Option" [vt] => some vt
    | _ => (findOptionEnumDesc enums resultTy).map (·.valTy)
  let cand? : Option Lower.Ty :=
    match op with
    | .idxNil =>
      match resultTy with
      | .named "Lists::List" [vt] => some vt
      | _ => (findDataValListDesc enums resultTy).map (·.elemTy)
    | .idxCons => paramTys[0]?
    | .idxDrop =>
      match paramTys[0]? with
      | some (Aiur.Generic.Ty.named "Lists::List" [vt]) => some vt
      | some ty => (findDataValListDesc enums ty).map (·.elemTy)
      | none => none
    | .idxLookup =>
      let listTy? :=
        match paramTys[0]? with
        | some Aiur.Generic.Ty.field => paramTys[1]?
        | other => other
      match listTy? with
      | some (Aiur.Generic.Ty.named "Lists::List" [vt]) => some vt
      | some ty => (findDataValListDesc enums ty).map (·.elemTy)
      | none => none
    | .idxLookupOrDefault => paramTys[2]?
    | .idx16Empty =>
      match resultTy with
      | .ptr (.named "ContainerPrim::Idx16Node" [vt]) => some vt
      | _ => none
    | .idx16Set =>
      match paramTys[2]? with
      | some vt => some vt
      | none =>
        if paramTys.length == 2 && paramTys[1]? == some Aiur.Generic.Ty.field then
          some Aiur.Generic.Ty.field
        else none
    | .idx16Get =>
      match paramTys[0]? with
      | some (Aiur.Generic.Ty.ptr (Aiur.Generic.Ty.named "ContainerPrim::Idx16Node" [vt])) => some vt
      | _ =>
        match fromOptionResult with
        | some vt => some vt
        | none =>
          if resultTy == .field || (findBoolEnumDesc enums resultTy).isSome then
            some Aiur.Generic.Ty.field
          else none
    | .addrEmpty =>
      match resultTy with
      | .ptr (.named "ContainerPrim::RadixNode" [vt]) => some vt
      | _ => none
    | .addrInsert => paramTys[2]?
    | .addrFind =>
      match paramTys[0]? with
      | some (Aiur.Generic.Ty.ptr (Aiur.Generic.Ty.named "ContainerPrim::RadixNode" [vt])) => some vt
      | _ => fromOptionResult
    | .addrFindOrDefault =>
      match paramTys[2]? with
      | some vt => some vt
      | none =>
        if paramTys.length == 2 && resultTy == .field then some Aiur.Generic.Ty.field else none
  match cand? with
  | some vt => if isMonoValTy vt then some vt else none
  | none => none

/-- Local call-site rewriter for bound `ContainerPrimOp`s:
only inlines canonical-ABI bindings with `canInline = true` directly at call sites;
enum-adapted wrappers keep their body rewritten as shared chips. -/
def lowerContainerPrimCall (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs' : List Expr) : Expr :=
  if inlineOps && targs == some [] then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if !b.canInline then .call nm targs xs'
      else (containerPrimOpExpr b.op b.valTy xs').getD (.call nm targs xs')
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

/-- Strictly structural bottom-up `ContainerPrim` intrinsic expression rewriter. -/
def lowerContainerPrimExpr (bindings : List ContainerPrimBinding) (inlineOps : Bool) : Expr → Expr
  | .call nm targs xs =>
    lowerContainerPrimCall bindings inlineOps nm targs (lowerContainerPrimExprList bindings inlineOps xs)
  | .tuple xs => .tuple (lowerContainerPrimExprList bindings inlineOps xs)
  | .array xs => .array (lowerContainerPrimExprList bindings inlineOps xs)
  | .construct ty targs nm xs =>
    .construct ty targs nm (lowerContainerPrimExprList bindings inlineOps xs)
  | .constructAs ty targs nm xs =>
    .constructAs ty targs nm (lowerContainerPrimExprList bindings inlineOps xs)
  | .record ty fs => .record ty (lowerContainerPrimExprList bindings inlineOps fs)
  | .update ty fs => .update ty (lowerContainerPrimExprList bindings inlineOps fs)
  | .builtin op xs => .builtin op (lowerContainerPrimExprList bindings inlineOps xs)
  | .repeat x n => .repeat (lowerContainerPrimExpr bindings inlineOps x) n
  | .index x i => .index (lowerContainerPrimExpr bindings inlineOps x) i
  | .slice x a b => .slice (lowerContainerPrimExpr bindings inlineOps x) a b
  | .member x f => .member (lowerContainerPrimExpr bindings inlineOps x) f
  | .project x i => .project (lowerContainerPrimExpr bindings inlineOps x) i
  | .store x => .store (lowerContainerPrimExpr bindings inlineOps x)
  | .load x => .load (lowerContainerPrimExpr bindings inlineOps x)
  | .hint ty x ch => .hint ty (lowerContainerPrimExpr bindings inlineOps x) ch
  | .neg x => .neg (lowerContainerPrimExpr bindings inlineOps x)
  | .binary op x y =>
    .binary op (lowerContainerPrimExpr bindings inlineOps x)
      (lowerContainerPrimExpr bindings inlineOps y)
  | .letValue p x b =>
    .letValue p (lowerContainerPrimExpr bindings inlineOps x)
      (lowerContainerPrimExpr bindings inlineOps b)
  | .matchValue s arms =>
    .matchValue (lowerContainerPrimExpr bindings inlineOps s)
      (lowerContainerPrimArms bindings inlineOps arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control c e => .control c e

def lowerContainerPrimExprList (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    List Expr → List Expr
  | [] => []
  | x :: xs =>
    lowerContainerPrimExpr bindings inlineOps x :: lowerContainerPrimExprList bindings inlineOps xs

def lowerContainerPrimArms (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (p, lowerContainerPrimExpr bindings inlineOps b) :: lowerContainerPrimArms bindings inlineOps rest

end

/-- Lower a single `Lower.Fn` under `bindings`. -/
def lowerContainerPrimFn (bindings : List ContainerPrimBinding) (inlineOps : Bool) (f : Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      match containerPrimOpBody b.op b.valTy f.params f.result enums with
      | some body' => { f with body := body', isInline := b.canInline }
      | none => { f with body := lowerContainerPrimExpr bindings inlineOps f.body }
    else
      { f with body := lowerContainerPrimExpr bindings inlineOps f.body }
  | none =>
    { f with body := lowerContainerPrimExpr bindings inlineOps f.body }

/-- Adapter helper functions demanded by a single bound `ContainerPrim` function against `enums`. -/
def adaptersForContainerPrimFn (enums : List Aiur.Generic.EnumDecl) (b : ContainerPrimBinding)
    (f : Fn) : List Fn :=
  if enums.isEmpty || !f.typeParams.isEmpty || !isMonoValTy b.valTy then []
  else if f.params.map Prod.snd == b.op.canonicalParamTys b.valTy &&
      f.result == b.op.canonicalResultTy b.valTy then []
  else
    match b.op, f.params with
    | .idxNil, [] => idxListResultAdapters enums b.valTy f.result
    | .idxCons, [_, (_, tlTy)] =>
      idxListParamAdapters enums b.valTy tlTy ++ idxListResultAdapters enums b.valTy f.result
    | .idxDrop, [(_, lTy), _] =>
      idxListParamAdapters enums b.valTy lTy ++ idxListResultAdapters enums b.valTy f.result
    | .idxLookup, [(_, lTy), (_, rTy)] =>
      if lTy == .field then idxListParamAdapters enums b.valTy rTy
      else idxListParamAdapters enums b.valTy lTy
    | .idxLookupOrDefault, [(_, lTy), _, _] =>
      idxListParamAdapters enums b.valTy lTy
    | _, _ => []

private def dedupFnsByName (seen : List String) : List Fn → List Fn
  | [] => []
  | f :: rest =>
    if seen.contains f.name then dedupFnsByName seen rest
    else f :: dedupFnsByName (f.name :: seen) rest

/-- Deduplicated `Prog` adapter helper functions demanded by `active` bindings over `fns`. -/
def demandedContainerPrimAdapters (enums : List Aiur.Generic.EnumDecl)
    (active : List ContainerPrimBinding) (fns : List Fn) : List Fn :=
  let raw := fns.flatMap fun f =>
    match active.find? (·.fnName == f.name) with
    | some b => adaptersForContainerPrimFn enums b f
    | none => []
  dedupFnsByName (fns.map (·.name)) raw

/-- Active bindings enabled by `cfg : ContainerPrimConfig`. -/
def activeContainerPrimBindings (cfg : ContainerPrimConfig) : List ContainerPrimBinding :=
  cfg.bindings.filter (fun b => containerPrimOpEnabled cfg b.op)

/-- Core `ContainerPrim` intrinsic lowering pass on a list of `Lower.Fn`s (before pruning). -/
def lowerContainerPrimOpsCore (cfg : ContainerPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeContainerPrimBindings cfg
  if active.isEmpty then fns
  else
    let adapters := demandedContainerPrimAdapters cfg.enums active fns
    fns.map (fun f => lowerContainerPrimFn active cfg.inlineOps f cfg.enums) ++ adapters

/-- Full `ContainerPrim` intrinsic lowering pass (with optional `pruneUnreachable`). -/
def lowerContainerPrimOps (cfg : ContainerPrimConfig) (fns : List Fn) : List Fn :=
  let lowered := lowerContainerPrimOpsCore cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots lowered
  | none => lowered

/-! ### Opaque Container Type-Elimination Pass (`&Prog::D<id> → &ContainerPrim::{RadixNode,Idx16Node}<V>`) -/

/-- Target `ContainerPrim` node representation for opaque boxed `Prog::D<id>` container elimination. -/
inductive OpaqueContainerKind where
  | radixMap
  | idx16Table
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Specification replacing an opaque boxed `Prog::D<id>` container enum (with unique nullary
`emptyCtor`) by a verified monomorphic `&ContainerPrim::{RadixNode,Idx16Node}<valTy>` handle. -/
structure OpaqueContainerSpec where
  enumName : String
  emptyCtor : String
  kind : OpaqueContainerKind
  valTy : Lower.Ty
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Target Formal Aiur pointer type (`&ContainerPrim::RadixNode<V>` or `&ContainerPrim::Idx16Node<V>`). -/
def OpaqueContainerSpec.targetPtrTy (s : OpaqueContainerSpec) : Lower.Ty :=
  match s.kind with
  | .radixMap => radixPtrValTy s.valTy
  | .idx16Table => idx16PtrValTy s.valTy

/-- Qualified instantiated core enum symbol for `s`'s target `ContainerPrim` node. -/
def OpaqueContainerSpec.targetCoreEnum (s : OpaqueContainerSpec) : String :=
  match s.kind with
  | .radixMap => radixNodeEnum (qualifyTy s.valTy)
  | .idx16Table => idx16NodeEnum (qualifyTy s.valTy)

/-- Core `Aiur.Ty` of `s`'s target `ContainerPrim` node. -/
def OpaqueContainerSpec.targetCoreTy (s : OpaqueContainerSpec) : Aiur.Ty :=
  .enum s.targetCoreEnum

/-- Plain call expression constructing an empty container of kind `s`. -/
def OpaqueContainerSpec.emptyCallExpr (s : OpaqueContainerSpec) : Expr :=
  match s.kind with
  | .radixMap => .call "ContainerPrim::addr_empty" (some [s.valTy]) []
  | .idx16Table => .call "ContainerPrim::idx16_empty" (some [s.valTy]) []

/-- Qualified instantiated function symbol for `s.emptyCallExpr`. -/
def OpaqueContainerSpec.emptyCallSym (s : OpaqueContainerSpec) : String :=
  match s.kind with
  | .radixMap => genericFnSym "ContainerPrim::addr_empty" (qualifyTy s.valTy)
  | .idx16Table => genericFnSym "ContainerPrim::idx16_empty" (qualifyTy s.valTy)

mutual

/-- Rewrite `.ptr (.named s.enumName [])` → `s.targetPtrTy` throughout a `Lower.Ty`. -/
def rewriteOpaqueTy (specs : List OpaqueContainerSpec) : Lower.Ty → Lower.Ty
  | .ptr (.named nm []) =>
    match specs.find? (·.enumName == nm) with
    | some s => s.targetPtrTy
    | none => .ptr (.named nm [])
  | .ptr t => .ptr (rewriteOpaqueTy specs t)
  | .named nm args => .named nm (rewriteOpaqueTyList specs args)
  | .tuple ts => .tuple (rewriteOpaqueTyList specs ts)
  | .array t n => .array (rewriteOpaqueTy specs t) n
  | .field => .field
  | .param p => .param p

def rewriteOpaqueTyList (specs : List OpaqueContainerSpec) : List Lower.Ty → List Lower.Ty
  | [] => []
  | t :: ts => rewriteOpaqueTy specs t :: rewriteOpaqueTyList specs ts

end

mutual

/-- Core-type mirror of `rewriteOpaqueTy`: maps `.enum (qualified s.enumName)` → `s.targetCoreTy`. -/
def rewriteOpaqueCoreTy (specs : List OpaqueContainerSpec) : Aiur.Ty → Aiur.Ty
  | .field => .field
  | .enum en =>
    match specs.find? (fun s => qualified s.enumName == en) with
    | some s => s.targetCoreTy
    | none => .enum en
  | .tuple ts => .tuple (rewriteOpaqueCoreTyList specs ts)
  | .ptr t => .ptr (rewriteOpaqueCoreTy specs t)

def rewriteOpaqueCoreTyList (specs : List OpaqueContainerSpec) : List Aiur.Ty → List Aiur.Ty
  | [] => []
  | t :: ts => rewriteOpaqueCoreTy specs t :: rewriteOpaqueCoreTyList specs ts

end

mutual

/-- True iff `ty` contains an unboxed `.named enumName []` (not directly beneath `.ptr`). -/
def tyHasUnboxedOpaque (enumName : String) : Lower.Ty → Bool
  | .ptr (.named _ []) => false
  | .ptr t => tyHasUnboxedOpaque enumName t
  | .named nm args => (nm == enumName) || tyHasUnboxedOpaqueList enumName args
  | .tuple ts => tyHasUnboxedOpaqueList enumName ts
  | .array t _ => tyHasUnboxedOpaque enumName t
  | .field | .param _ => false

def tyHasUnboxedOpaqueList (enumName : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasUnboxedOpaque enumName t || tyHasUnboxedOpaqueList enumName ts

end

mutual

/-- True iff `ty` mentions `enumName` anywhere (boxed or unboxed). -/
def tyMentionsOpaque (enumName : String) : Lower.Ty → Bool
  | .named nm args => (nm == enumName) || tyMentionsOpaqueList enumName args
  | .ptr t | .array t _ => tyMentionsOpaque enumName t
  | .tuple ts => tyMentionsOpaqueList enumName ts
  | .field | .param _ => false

def tyMentionsOpaqueList (enumName : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyMentionsOpaque enumName t || tyMentionsOpaqueList enumName ts

end

mutual

/-- True iff `ty` consists solely of `.field`, `.tuple`, and `.array` (zero enums or pointers). -/
def tyIsFieldOnly : Lower.Ty → Bool
  | .field => true
  | .tuple ts => tyIsFieldOnlyList ts
  | .array t _ => tyIsFieldOnly t
  | .named _ _ | .ptr _ | .param _ => false

def tyIsFieldOnlyList : List Lower.Ty → Bool
  | [] => true
  | t :: ts => tyIsFieldOnly t && tyIsFieldOnlyList ts

end

/-- True iff nominal enum name `nm` refers to an eliminated opaque container or a `ContainerPrim`
radix node enum (forbidden in non-bound patterns and non-empty constructors). -/
def isOpaqueEnumName (specs : List OpaqueContainerSpec) (nm : String) : Bool :=
  specs.any (fun s => nm == s.enumName || nm == qualified s.enumName) ||
  nm.startsWith "ContainerPrim::RadixNode" ||
  nm.startsWith "ContainerPrim::Idx16Node"

mutual

/-- Fail-closed pattern safety predicate for opaque container type elimination. -/
def patOpaqueSafe (specs : List OpaqueContainerSpec) : Pat → Bool
  | .wildcard | .bind _ | .literal _ => true
  | .tuple ps | .array ps => patOpaqueSafeList specs ps
  | .construct ty _ ps =>
    (match ty with
     | .named nm _ => !isOpaqueEnumName specs nm
     | _ => false) && patOpaqueSafeList specs ps
  | .global _ _ | .load _ | .orElse _ _ _ | .repeat _ _ | .record _ _ | .constructAs _ _ _ _ => false

def patOpaqueSafeList (specs : List OpaqueContainerSpec) : List Pat → Bool
  | [] => true
  | p :: ps => patOpaqueSafe specs p && patOpaqueSafeList specs ps

end

mutual

/-- Fail-closed expression safety predicate for opaque container type elimination:
permits arbitrary pointer passing/struct storage and `.store (.construct s.enumName (some []) s.emptyCtor [])`,
while rejecting any other construction or pattern-match of an eliminated opaque container enum. -/
def exprOpaqueSafe (specs : List OpaqueContainerSpec) : Expr → Bool
  | .store (.construct nm targs ctor xs) =>
    match specs.find? (·.enumName == nm) with
    | some s => targs == some [] && ctor == s.emptyCtor && xs.isEmpty
    | none => !isOpaqueEnumName specs nm && exprOpaqueSafeList specs xs
  | .construct nm _ _ xs =>
    !isOpaqueEnumName specs nm && exprOpaqueSafeList specs xs
  | .store e | .load e | .neg e | .repeat e _ | .index e _ | .slice e _ _
  | .project e _ => exprOpaqueSafe specs e
  | .hint t e _ => tyIsFieldOnly t && exprOpaqueSafe specs e
  | .binary _ l r => exprOpaqueSafe specs l && exprOpaqueSafe specs r
  | .tuple xs | .array xs | .builtin _ xs | .call _ _ xs => exprOpaqueSafeList specs xs
  | .letValue p val body =>
    patOpaqueSafe specs p && exprOpaqueSafe specs val && exprOpaqueSafe specs body
  | .matchValue scrut arms =>
    exprOpaqueSafe specs scrut && exprOpaqueSafeArms specs arms
  | .literal _ | .var _ => true
  | .constructAs _ _ _ _ | .record _ _ | .update _ _ | .member _ _
  | .global _ _ | .control _ _ => false

def exprOpaqueSafeList (specs : List OpaqueContainerSpec) : List Expr → Bool
  | [] => true
  | x :: xs => exprOpaqueSafe specs x && exprOpaqueSafeList specs xs

def exprOpaqueSafeArms (specs : List OpaqueContainerSpec) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    patOpaqueSafe specs p && exprOpaqueSafe specs b && exprOpaqueSafeArms specs rest

end

mutual

/-- Single-pass structural rewriter replacing `.store (.construct s.enumName (some []) s.emptyCtor [])`
with `s.emptyCallExpr` (`ContainerPrim::{addr_empty,idx16_empty}<V>()`). -/
def rewriteOpaqueExpr (specs : List OpaqueContainerSpec) : Expr → Expr
  | .store (.construct nm targs ctor xs) =>
    match specs.find? (·.enumName == nm) with
    | some s =>
      if targs == some [] && ctor == s.emptyCtor && xs.isEmpty then
        s.emptyCallExpr
      else
        .store (.construct nm targs ctor (rewriteOpaqueExprList specs xs))
    | none => .store (.construct nm targs ctor (rewriteOpaqueExprList specs xs))
  | .store e => .store (rewriteOpaqueExpr specs e)
  | .load e => .load (rewriteOpaqueExpr specs e)
  | .neg e => .neg (rewriteOpaqueExpr specs e)
  | .repeat e n => .repeat (rewriteOpaqueExpr specs e) n
  | .index e i => .index (rewriteOpaqueExpr specs e) i
  | .slice e a b => .slice (rewriteOpaqueExpr specs e) a b
  | .member e f => .member (rewriteOpaqueExpr specs e) f
  | .project e i => .project (rewriteOpaqueExpr specs e) i
  | .hint t k ch => .hint t (rewriteOpaqueExpr specs k) ch
  | .binary op l r => .binary op (rewriteOpaqueExpr specs l) (rewriteOpaqueExpr specs r)
  | .tuple xs => .tuple (rewriteOpaqueExprList specs xs)
  | .array xs => .array (rewriteOpaqueExprList specs xs)
  | .construct nm targs ctor xs => .construct nm targs ctor (rewriteOpaqueExprList specs xs)
  | .constructAs ps t ctor xs => .constructAs ps t ctor (rewriteOpaqueExprList specs xs)
  | .record h xs => .record h (rewriteOpaqueExprList specs xs)
  | .update ps xs => .update ps (rewriteOpaqueExprList specs xs)
  | .builtin op xs => .builtin op (rewriteOpaqueExprList specs xs)
  | .call nm targs xs => .call nm targs (rewriteOpaqueExprList specs xs)
  | .letValue p val body =>
    .letValue p (rewriteOpaqueExpr specs val) (rewriteOpaqueExpr specs body)
  | .matchValue scrut arms =>
    .matchValue (rewriteOpaqueExpr specs scrut) (rewriteOpaqueArms specs arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control k b => .control k b

def rewriteOpaqueExprList (specs : List OpaqueContainerSpec) : List Expr → List Expr
  | [] => []
  | x :: xs => rewriteOpaqueExpr specs x :: rewriteOpaqueExprList specs xs

def rewriteOpaqueArms (specs : List OpaqueContainerSpec) : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest => (p, rewriteOpaqueExpr specs b) :: rewriteOpaqueArms specs rest

end

/-- Rewrite one `Lower.Fn`'s parameter/result types and empty-container allocations under `specs`. -/
def rewriteOpaqueFn (specs : List OpaqueContainerSpec) (f : Fn) : Fn :=
  { f with
    params := f.params.map fun (nm, ty) => (nm, rewriteOpaqueTy specs ty)
    result := rewriteOpaqueTy specs f.result
    body := rewriteOpaqueExpr specs f.body }

/-- Rewrite an `Aiur.Generic.Program Nat` under `specs`, removing every eliminated opaque container
enum from `enums` and rewriting all remaining enum constructor fields and functions. -/
def rewriteContainerTypesProgram (specs : List OpaqueContainerSpec)
    (prog : Aiur.Generic.Program Nat) : Aiur.Generic.Program Nat :=
  if specs.isEmpty then prog
  else
    let enums' := prog.enums.filterMap fun ed =>
      if specs.any (·.enumName == ed.name) then none
      else some { ed with
        constructors := ed.constructors.map fun c =>
          { c with fields := rewriteOpaqueTyList specs c.fields } }
    { prog with
      enums := enums'
      functions := prog.functions.map (rewriteOpaqueFn specs) }

private def dedupConsistentOpaqueSpecs (xs : List OpaqueContainerSpec) : List OpaqueContainerSpec :=
  let rec go (seen : List String) : List OpaqueContainerSpec → List OpaqueContainerSpec
    | [] => []
    | s :: rest =>
      if seen.contains s.enumName then go seen rest
      else
        let ok := xs.all fun s' => s'.enumName != s.enumName || (s'.kind == s.kind && s'.valTy == s.valTy)
        if ok then s :: go (s.enumName :: seen) rest
        else go (s.enumName :: seen) rest
  go [] xs

/-- Infer consistent `OpaqueContainerSpec` candidates from `(fnDef, op)` pairs against `enums`.
Each candidate requires a boxed non-`Obj` nominal enum with a unique nullary `empty` constructor
and a concrete 1-column `valTy` (`isMonoValTy valTy = true`). -/
def inferOpaqueContainerSpecsFromPairs (enums : List Aiur.Generic.EnumDecl)
    (pairs : List (Fn × ContainerPrimOp)) : List OpaqueContainerSpec :=
  let raw := pairs.filterMap fun (fnDef, op) =>
    if !fnDef.typeParams.isEmpty then none
    else
      let kind? : Option OpaqueContainerKind :=
        match op.family with
        | .addrMap => some .radixMap
        | .idx16Table => some .idx16Table
        | .idxTable => none
      match kind? with
      | none => none
      | some kind =>
        let containerTy? : Option Lower.Ty :=
          match op with
          | .addrEmpty | .idx16Empty => none
          | _ => fnDef.params[0]?.map Prod.snd
        match containerTy? with
        | some (Aiur.Generic.Ty.ptr (Aiur.Generic.Ty.named enumName [])) =>
          if hasDoubleColon enumName.toList || enumName == "Obj" || enumName.toList.contains '<' then
            none
          else
            match enums.find? (·.name == enumName) with
            | some ed =>
              if !ed.typeParams.isEmpty then none
              else
                match ed.constructors.filter (·.fields.isEmpty) with
                | [cEmpty] =>
                  match inferContainerValTy? enums op (fnDef.params.map Prod.snd) fnDef.result with
                  | some valTy =>
                    if isMonoValTy valTy && !tyMentionsOpaque enumName valTy then
                      some { enumName, emptyCtor := cEmpty.name, kind, valTy }
                    else none
                  | none => none
                | _ => none
            | none => none
        | _ => none
  let deduped := dedupConsistentOpaqueSpecs raw
  deduped.filter fun s =>
    !deduped.any (fun s' => tyMentionsOpaque s'.enumName s.valTy)

/-- Infer `OpaqueContainerSpec` candidates from active `ContainerPrimBinding`s against `(enums, fns)`. -/
def inferOpaqueContainerSpecs (enums : List Aiur.Generic.EnumDecl) (fns : List Fn)
    (active : List ContainerPrimBinding) : List OpaqueContainerSpec :=
  let pairs := active.filterMap fun b =>
    (fns.find? (·.name == b.fnName)).map fun f => (f, b.op)
  inferOpaqueContainerSpecsFromPairs enums pairs

/-- Fail-closed eligibility predicate verifying that opaque container `s` can be safely
eliminated across `prog` (with reachable function set `reachFns`, bound op names `boundNames`,
and entrypoint names `roots`). -/
def canElimOpaqueContainer (s : OpaqueContainerSpec) (prog : Aiur.Generic.Program Nat)
    (reachFns : List Fn) (boundNames : List String) (roots : List String) : Bool :=
  !hasDoubleColon s.enumName.toList &&
  s.enumName != "Obj" &&
  !s.enumName.toList.contains '<' &&
  isMonoValTy s.valTy &&
  !tyMentionsOpaque s.enumName s.valTy &&
  (match prog.enums.find? (·.name == s.enumName) with
   | some ed =>
     ed.typeParams.isEmpty &&
     (ed.constructors.filter (·.fields.isEmpty)).map (·.name) == [s.emptyCtor]
   | none => false) &&
  prog.enums.all (fun ed =>
    ed.name == s.enumName ||
    ed.constructors.all (fun c => !tyHasUnboxedOpaqueList s.enumName c.fields)) &&
  reachFns.all (fun f =>
    (!(roots.contains f.name || f.name.startsWith "main")) ||
    (!tyMentionsOpaque s.enumName f.result &&
     f.params.all (fun p => !tyMentionsOpaque s.enumName p.2))) &&
  reachFns.all (fun f =>
    boundNames.contains f.name ||
    (!tyHasUnboxedOpaque s.enumName f.result &&
     f.params.all (fun p => !tyHasUnboxedOpaque s.enumName p.2) &&
     exprOpaqueSafe [s] f.body))

/-- Apply `lowerContainerPrimOps` (with automatic opaque boxed-container elimination
`&Prog::D<id> → &ContainerPrim::{RadixNode,Idx16Node}<V>` whenever eligible) to a
`TypedLower.LoweredProgram` and recompute its minimal `TableTier`. -/
def lowerContainerPrimProgram (cfg : ContainerPrimConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let active := activeContainerPrimBindings cfg'
  if active.isEmpty then lp
  else
    let candSpecs := inferOpaqueContainerSpecs lp.program.enums lp.program.functions active
    let effectiveRoots : List String :=
      match cfg'.pruneRoots with
      | some roots => roots
      | none =>
        if lp.exportReps.isEmpty then
          (lp.program.functions.filter (·.name.startsWith "main")).map (·.name)
        else
          (List.range lp.exportReps.length).map Lower.entryName
    let goodSpecs :=
      if candSpecs.isEmpty || effectiveRoots.isEmpty then []
      else
        let previewProg := rewriteContainerTypesProgram candSpecs lp.program
        let previewFns := previewProg.functions.map fun f =>
          lowerContainerPrimFn active cfg'.inlineOps f previewProg.enums
        let reachNames := (pruneUnreachable effectiveRoots previewFns).map (·.name)
        let reachOrigFns := lp.program.functions.filter fun f => reachNames.contains f.name
        let boundNames := active.map (·.fnName)
        candSpecs.filter fun s =>
          canElimOpaqueContainer s lp.program reachOrigFns boundNames effectiveRoots
    if goodSpecs.isEmpty then
      let fns' := lowerContainerPrimOps cfg' lp.program.functions
      let tier' := FieldLower.computeTier fns'
      { lp with
        program := { lp.program with functions := fns' }
        tier := tier' }
    else
      let prog1 := rewriteContainerTypesProgram goodSpecs lp.program
      let cfg1 : ContainerPrimConfig :=
        { cfg' with enums := prog1.enums, pruneRoots := some effectiveRoots }
      let fns' := lowerContainerPrimOps cfg1 prog1.functions
      let tier' := FieldLower.computeTier fns'
      { lp with
        program := { prog1 with functions := fns' }
        tier := tier' }

private def gkeySourceCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

private def funAddress? (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) :
    Option IxCC.Ixon.Address :=
  (gkeySourceCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

/-- Resolve all `@[circuit_intrinsic "ixvm.{table,map}.*"]` directives from a resolved
`Schedule.CircuitSchedule` into concrete monomorphic `ContainerPrimBinding`s against `fns` and
`enums` (including opaque boxed `Prog::D<id>` containers eligible for representation elimination).
Rejects `Prog::Obj` value types fail-closed (`isMonoValTy`). Only canonical-ABI functions are
marked `canInline := true`; enum-adapted wrappers stay shared chips. -/
def resolveContainerPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : List ContainerPrimBinding :=
  let rawEntries : List (String × ContainerPrimOp × Fn) :=
    P.funList.filterMap fun (fid, fd) => do
      let fs := resolvedSched.forFun fid (funAddress? src fd)
      let intrName ← fs.intrinsic
      let op ← ContainerPrimOp.ofIntrinsicName? intrName
      let nm := funName fid
      let fnDef ← fns.find? (·.name == nm)
      if fnDef.typeParams.isEmpty then some (nm, op, fnDef) else none
  let specs := inferOpaqueContainerSpecsFromPairs enums (rawEntries.map fun (_, op, f) => (f, op))
  let enumsRew :=
    if specs.isEmpty then enums
    else enums.filterMap fun ed =>
      if specs.any (·.enumName == ed.name) then none
      else some { ed with
        constructors := ed.constructors.map fun c =>
          { c with fields := rewriteOpaqueTyList specs c.fields } }
  rawEntries.filterMap fun (nm, op, fnDef) => do
    let paramsRew := fnDef.params.map fun (p, ty) => (p, rewriteOpaqueTy specs ty)
    let resRew := rewriteOpaqueTy specs fnDef.result
    let valTy ← inferContainerValTy? enumsRew op (paramsRew.map Prod.snd) resRew
    if (containerPrimOpBody op valTy paramsRew resRew enumsRew).isSome then
      let isCanonical :=
        paramsRew.map Prod.snd == op.canonicalParamTys valTy &&
        resRew == op.canonicalResultTy valTy
      some { fnName := nm, op, valTy, canInline := isCanonical }
    else none

/-- Fail-closed validation: verify every function carrying an enabled
`@[circuit_intrinsic "ixvm.{table,map}.*"]` directive has a concrete monomorphic value type
(`isMonoValTy = true`, never `Prog::Obj`) and matches `containerPrimOpBody` (after opaque
container type rewriting when applicable). -/
def validateContainerPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (enableIdxTable enableIdx16Table enableAddrMap : Bool := true) : Except String Unit := do
  let rawPairs : List (Fn × ContainerPrimOp) :=
    P.funList.filterMap fun (fid, fd) => do
      let fs := resolvedSched.forFun fid (funAddress? src fd)
      let intrName ← fs.intrinsic
      let op ← ContainerPrimOp.ofIntrinsicName? intrName
      let enabled := match op.family with
        | .idxTable => enableIdxTable
        | .idx16Table => enableIdx16Table
        | .addrMap => enableAddrMap
      if !enabled then none
      else
        let fnDef ← fns.find? (·.name == funName fid)
        if fnDef.typeParams.isEmpty then some (fnDef, op) else none
  let specs := inferOpaqueContainerSpecsFromPairs enums rawPairs
  let enumsRew :=
    if specs.isEmpty then enums
    else enums.filterMap fun ed =>
      if specs.any (·.enumName == ed.name) then none
      else some { ed with
        constructors := ed.constructors.map fun c =>
          { c with fields := rewriteOpaqueTyList specs c.fields } }
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := ContainerPrimOp.ofIntrinsicName? intrName then
        let enabled := match op.family with
          | .idxTable => enableIdxTable
          | .idx16Table => enableIdx16Table
          | .addrMap => enableAddrMap
        if enabled then
          let nm := funName fid
          match fns.find? (·.name == nm) with
          | none =>
            throw s!"container primitive intrinsic '{intrName}' on {nm}: lowered function missing"
          | some fnDef =>
            if !fnDef.typeParams.isEmpty then
              throw s!"container primitive intrinsic '{intrName}' on {nm}: generic function unsupported"
            let paramsRew := fnDef.params.map fun (p, ty) => (p, rewriteOpaqueTy specs ty)
            let resRew := rewriteOpaqueTy specs fnDef.result
            match inferContainerValTy? enumsRew op (paramsRew.map Prod.snd) resRew with
            | none =>
              throw s!"container primitive intrinsic '{intrName}' on {nm}: value type is not a \
                monomorphic 1-column rep (params={reprStr fnDef.params}, result={reprStr fnDef.result})"
            | some valTy =>
              if (containerPrimOpBody op valTy paramsRew resRew enumsRew).isNone then
                throw s!"container primitive intrinsic '{intrName}' on {nm} failed signature match \
                  for valTy={reprStr valTy}: params={reprStr paramsRew}, result={reprStr resRew}"

/-! ### Plainness Preservation Proofs (`Lower.isPlainExpr = true`, Zero `sorry`) -/

private theorem isPlainList_vars (ns : List String) :
    isPlainList (ns.map vE) = true := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

private theorem isPlainList_paramVars (ps : List (String × Lower.Ty)) :
    isPlainList (ps.map fun p => vE p.1) = true := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

theorem containerPrimOpExpr_plain {op : ContainerPrimOp} {valTy : Lower.Ty} {xs : List Expr}
    {e : Expr} (h : containerPrimOpExpr op valTy xs = some e) (hxs : isPlainList xs = true) :
    isPlainExpr e = true := by
  unfold containerPrimOpExpr at h
  split at h
  · injection h with h; subst h; simp [isPlainExpr, hxs]
  · cases h

private theorem unwrapIdxListParam_plain {enums : List Aiur.Generic.EnumDecl} {valTy : Lower.Ty}
    {p : String × Lower.Ty} {e : Expr} (h : unwrapIdxListParam enums valTy p = some e) :
    isPlainExpr e = true := by
  unfold unwrapIdxListParam at h
  repeat any_goals split at h
  · injection h with h; subst h; rfl
  · injection h with h; subst h; rfl
  · cases h
  · cases h

private theorem wrapIdxListResult_plain {enums : List Aiur.Generic.EnumDecl}
    {valTy ty : Lower.Ty} {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapIdxListResult enums valTy ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapIdxListResult at h
  repeat any_goals split at h
  · injection h with h; subst h; exact hraw
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · cases h
  · cases h

private theorem wrapOptionResult_plain {enums : List Aiur.Generic.EnumDecl}
    {valTy ty : Lower.Ty} {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapOptionResult enums valTy ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapOptionResult at h
  repeat any_goals split at h
  · injection h with h; subst h; exact hraw
  · injection h with h; subst h; simp [matchE, vE, isPlainExpr, isPlainArms, isPlainList, hraw]
  · cases h
  · cases h

private theorem wrapIdx16GetResult_plain {enums : List Aiur.Generic.EnumDecl}
    {valTy ty : Lower.Ty} {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapIdx16GetResult enums valTy ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapIdx16GetResult at h
  cases ho : wrapOptionResult enums valTy ty raw with
  | some e =>
    rw [ho] at h; injection h with h; subst h
    exact wrapOptionResult_plain hraw ho
  | none =>
    rw [ho] at h
    split at h
    · split at h
      · injection h with h; subst h
        simp [matchE, vE, litE, isPlainExpr, isPlainArms, isPlainList, hraw]
      · cases hb : findBoolEnumDesc enums ty with
        | none => simp [hb] at h
        | some bd =>
          simp only [hb, Option.some.injEq] at h; subst h
          simp [matchE, isPlainExpr, isPlainArms, isPlainList, hraw]
    · cases h

private theorem unwrapAddrKeyParam_plain {enums : List Aiur.Generic.EnumDecl}
    {p : String × Lower.Ty} {e : Expr} {w : Expr → Expr}
    (h : unwrapAddrKeyParam enums p = some (e, w)) :
    isPlainExpr e = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true := by
  unfold unwrapAddrKeyParam at h
  split at h
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, fun _ hb => hb⟩
  · cases hf : findDigestWordsSpec enums p.2 with
    | none => simp [hf] at h
    | some spec =>
      rcases spec with ⟨dKey, isObjs⟩
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [callE, isPlainExpr]; exact isPlainList_vars _,
        fun body hb => by simp [isPlainExpr, vE, hb]⟩

private theorem containerPrimAdaptedBody_plain {enums : List Aiur.Generic.EnumDecl}
    {op : ContainerPrimOp} {valTy : Lower.Ty} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {e : Expr}
    (h : containerPrimAdaptedBody enums op valTy params resultTy = some e) :
    isPlainExpr e = true := by
  unfold containerPrimAdaptedBody at h
  split at h
  · cases h
  · cases op with
    | idxNil =>
      rcases params with _ | _
      · exact wrapIdxListResult_plain rfl h
      · cases h
    | idxCons =>
      rcases params with _ | ⟨⟨hd, hdTy⟩, _ | ⟨ptl, _ | _⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hl : unwrapIdxListParam enums valTy ptl with
          | none => simp [hl] at h
          | some tlE =>
            simp only [hl] at h
            exact wrapIdxListResult_plain
              (by simp [vE, isPlainExpr, isPlainList, unwrapIdxListParam_plain hl]) h
        · cases h
      · cases h
    | idxDrop =>
      rcases params with _ | ⟨pl, _ | ⟨⟨idx, idxTy⟩, _ | _⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hl : unwrapIdxListParam enums valTy pl with
          | none => simp [hl] at h
          | some lE =>
            simp only [hl] at h
            exact wrapIdxListResult_plain
              (by simp [vE, isPlainExpr, isPlainList, unwrapIdxListParam_plain hl]) h
        · cases h
      · cases h
    | idxLookup =>
      rcases params with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hl : unwrapIdxListParam enums valTy p0 with
          | none => simp [hl] at h
          | some lE =>
            simp only [hl] at h
            exact wrapOptionResult_plain
              (by simp [vE, isPlainExpr, isPlainList, unwrapIdxListParam_plain hl]) h
        · split at h
          · cases hl : unwrapIdxListParam enums valTy p1 with
            | none => simp [hl] at h
            | some lE =>
              simp only [hl] at h
              exact wrapOptionResult_plain
                (by simp [vE, isPlainExpr, isPlainList, unwrapIdxListParam_plain hl]) h
          · cases h
      · cases h
    | idxLookupOrDefault =>
      rcases params with _ | ⟨pl, _ | ⟨⟨idx, idxTy⟩, _ | ⟨⟨dv, dvTy⟩, _ | _⟩⟩⟩
      · cases h
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hl : unwrapIdxListParam enums valTy pl with
          | none => simp [hl] at h
          | some lE =>
            simp only [hl, Option.some.injEq] at h; subst h
            simp [vE, isPlainExpr, isPlainList, unwrapIdxListParam_plain hl]
        · cases h
      · cases h
    | idx16Empty =>
      rcases params with _ | _
      · dsimp only at h
        split at h
        · injection h with h; subst h; rfl
        · cases h
      · cases h
    | idx16Set =>
      rcases params with _ | ⟨⟨pn, pnTy⟩, _ | ⟨⟨idx, idxTy⟩, _ | ⟨⟨val, vTy⟩, _ | _⟩⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · injection h with h; subst h; rfl
        · cases h
      · dsimp only at h
        split at h
        · injection h with h; subst h; rfl
        · cases h
      · cases h
    | idx16Get =>
      rcases params with _ | ⟨⟨pn, pnTy⟩, _ | ⟨⟨idx, idxTy⟩, _ | _⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · exact wrapIdx16GetResult_plain rfl h
        · cases h
      · cases h
    | addrEmpty =>
      rcases params with _ | _
      · dsimp only at h
        split at h
        · injection h with h; subst h; rfl
        · cases h
      · cases h
    | addrInsert =>
      rcases params with _ | ⟨⟨pn, pnTy⟩, _ | ⟨pk, _ | ⟨⟨val, vTy⟩, _ | _⟩⟩⟩
      · cases h
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hk : unwrapAddrKeyParam enums pk with
          | none => simp [hk] at h
          | some kw =>
            rcases kw with ⟨kE, wK⟩
            simp only [hk, Option.some.injEq] at h; subst h
            obtain ⟨hkP, hwK⟩ := unwrapAddrKeyParam_plain hk
            exact hwK _ (by simp [vE, isPlainExpr, isPlainList, hkP])
        · cases h
      · cases h
    | addrFind =>
      rcases params with _ | ⟨⟨pn, pnTy⟩, _ | ⟨pk, _ | _⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hk : unwrapAddrKeyParam enums pk with
          | none => simp [hk] at h
          | some kw =>
            rcases kw with ⟨kE, wK⟩
            simp only [hk] at h
            rcases Option.map_eq_some_iff.mp h with ⟨out, ho, rfl⟩
            obtain ⟨hkP, hwK⟩ := unwrapAddrKeyParam_plain hk
            exact hwK _ (wrapOptionResult_plain (by simp [vE, isPlainExpr, isPlainList, hkP]) ho)
        · cases h
      · cases h
    | addrFindOrDefault =>
      rcases params with _ | ⟨⟨pn, pnTy⟩, _ | ⟨pk, _ | ⟨⟨dv, dvTy⟩, _ | _⟩⟩⟩
      · cases h
      · cases h
      · dsimp only at h
        split at h
        · cases hk : unwrapAddrKeyParam enums pk with
          | none => simp [hk] at h
          | some kw =>
            rcases kw with ⟨kE, wK⟩
            simp only [hk, Option.some.injEq] at h; subst h
            obtain ⟨hkP, hwK⟩ := unwrapAddrKeyParam_plain hk
            exact hwK _ (by simp [vE, litE, isPlainExpr, isPlainList, hkP])
        · cases h
      · dsimp only at h
        split at h
        · cases hk : unwrapAddrKeyParam enums pk with
          | none => simp [hk] at h
          | some kw =>
            rcases kw with ⟨kE, wK⟩
            simp only [hk, Option.some.injEq] at h; subst h
            obtain ⟨hkP, hwK⟩ := unwrapAddrKeyParam_plain hk
            exact hwK _ (by simp [vE, isPlainExpr, isPlainList, hkP])
        · cases h
      · cases h

/-- Every function body produced by `containerPrimOpBody` is strictly plain (`isPlainExpr = true`). -/
theorem containerPrimOpBody_plain {op : ContainerPrimOp} {valTy : Lower.Ty}
    {params : List (String × Lower.Ty)} {resultTy : Lower.Ty}
    {enums : List Aiur.Generic.EnumDecl} {e : Expr}
    (h : containerPrimOpBody op valTy params resultTy enums = some e) :
    isPlainExpr e = true := by
  unfold containerPrimOpBody at h
  split at h
  · cases h
  · split at h
    · injection h with h; subst h
      simp [isPlainExpr, isPlainList_paramVars]
    · split at h
      · exact containerPrimAdaptedBody_plain h
      · cases h

theorem isPlainExpr_lowerContainerPrimCall (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) {xs' : List Expr}
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerContainerPrimCall bindings inlineOps nm targs xs') = true := by
  unfold lowerContainerPrimCall
  split
  · cases bindings.find? (·.fnName == nm) with
    | none => simp [isPlainExpr, hxs]
    | some b =>
      dsimp only
      split
      · simp [isPlainExpr, hxs]
      · cases he : containerPrimOpExpr b.op b.valTy xs' with
        | none => simp only [Option.getD_none, isPlainExpr, hxs]
        | some e => exact containerPrimOpExpr_plain he hxs
  · simp [isPlainExpr, hxs]

mutual

/-- `lowerContainerPrimExpr` preserves `Lower.isPlainExpr = true` on every expression. -/
theorem lowerContainerPrimExpr_plain (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerContainerPrimExpr bindings inlineOps e) = true
  | .call nm targs xs, h =>
    isPlainExpr_lowerContainerPrimCall bindings inlineOps nm targs
      (lowerContainerPrimExprList_plain bindings inlineOps xs h)
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    lowerContainerPrimExprList_plain bindings inlineOps xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    lowerContainerPrimExpr_plain bindings inlineOps x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerContainerPrimExpr, isPlainExpr,
      lowerContainerPrimExpr_plain bindings inlineOps x h.1,
      lowerContainerPrimExpr_plain bindings inlineOps y h.2,
      Bool.and_self]
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerContainerPrimExpr, isPlainExpr,
      lowerContainerPrimExpr_plain bindings inlineOps s h.1,
      lowerContainerPrimArms_plain bindings inlineOps arms h.2,
      Bool.and_self]
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerContainerPrimExprList_plain (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerContainerPrimExprList bindings inlineOps xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    simp only [lowerContainerPrimExprList, isPlainList,
      lowerContainerPrimExpr_plain bindings inlineOps x h.1,
      lowerContainerPrimExprList_plain bindings inlineOps xs h.2,
      Bool.and_self]

theorem lowerContainerPrimArms_plain (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerContainerPrimArms bindings inlineOps arms) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    simp only [lowerContainerPrimArms, isPlainArms,
      lowerContainerPrimExpr_plain bindings inlineOps b h.1,
      lowerContainerPrimArms_plain bindings inlineOps rest h.2,
      Bool.and_self]

end

private theorem mem_dedupFnsByName {seen : List String} :
    ∀ {xs : List Fn} {f : Fn}, f ∈ dedupFnsByName seen xs → f ∈ xs
  | [], _, h => by simp [dedupFnsByName] at h
  | _ :: _, _, h => by
    unfold dedupFnsByName at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupFnsByName h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupFnsByName hrest)

private theorem idxListParamAdapters_plain (enums : List Aiur.Generic.EnumDecl)
    (valTy ty : Lower.Ty) :
    ∀ g ∈ idxListParamAdapters enums valTy ty, isPlainExpr g.body = true := by
  intro g hg
  unfold idxListParamAdapters at hg
  cases hf : findDataValListDesc enums ty with
  | none => simp [hf] at hg
  | some d =>
    simp only [hf] at hg
    split at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact isPlainExpr_dataValListToListBody d
    · cases hg

private theorem idxListResultAdapters_plain (enums : List Aiur.Generic.EnumDecl)
    (valTy ty : Lower.Ty) :
    ∀ g ∈ idxListResultAdapters enums valTy ty, isPlainExpr g.body = true := by
  intro g hg
  unfold idxListResultAdapters at hg
  cases hf : findDataValListDesc enums ty with
  | none => simp [hf] at hg
  | some d =>
    simp only [hf] at hg
    split at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact isPlainExpr_listToDataValListBody d
    · cases hg

private theorem adaptersForContainerPrimFn_plain (enums : List Aiur.Generic.EnumDecl)
    (b : ContainerPrimBinding) (f : Fn) :
    ∀ g ∈ adaptersForContainerPrimFn enums b f, isPlainExpr g.body = true := by
  have hnil : ∀ g ∈ ([] : List Fn), isPlainExpr g.body = true := fun _ h => nomatch h
  have hL : ∀ {xs ys : List Fn},
      (∀ g ∈ xs, isPlainExpr g.body = true) → (∀ g ∈ ys, isPlainExpr g.body = true) →
      ∀ g ∈ xs ++ ys, isPlainExpr g.body = true := fun hx hy g hg =>
    (List.mem_append.mp hg).elim (hx g) (hy g)
  unfold adaptersForContainerPrimFn
  repeat any_goals split
  all_goals first
    | exact hnil
    | exact idxListParamAdapters_plain _ _ _
    | exact idxListResultAdapters_plain _ _ _
    | exact hL (idxListParamAdapters_plain _ _ _) (idxListResultAdapters_plain _ _ _)

/-- `lowerContainerPrimFn` preserves `Lower.isPlainExpr = true`. -/
theorem lowerContainerPrimFn_plain (bindings : List ContainerPrimBinding) (inlineOps : Bool) {f : Fn}
    (enums : List Aiur.Generic.EnumDecl := [])
    (hf : isPlainExpr f.body = true) :
    isPlainExpr (lowerContainerPrimFn bindings inlineOps f enums).body = true := by
  unfold lowerContainerPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerContainerPrimExpr_plain bindings inlineOps f.body hf
  | some b =>
    dsimp only
    cases f.typeParams.isEmpty with
    | true =>
      simp only
      cases hbody : containerPrimOpBody b.op b.valTy f.params f.result enums with
      | some _ => exact containerPrimOpBody_plain hbody
      | none => exact lowerContainerPrimExpr_plain bindings inlineOps f.body hf
    | false => exact lowerContainerPrimExpr_plain bindings inlineOps f.body hf

/-- `lowerContainerPrimOps` (including optional `pruneUnreachable`) preserves
`Lower.isPlainExpr = true` on every surviving function body. -/
theorem lowerContainerPrimOps_plain (cfg : ContainerPrimConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerContainerPrimOps cfg fns, isPlainExpr f.body = true := by
  have hcore : ∀ f ∈ lowerContainerPrimOpsCore cfg fns, isPlainExpr f.body = true := by
    intro f hf
    unfold lowerContainerPrimOpsCore at hf
    dsimp only at hf
    split at hf
    · exact hfns f hf
    · rcases List.mem_append.mp hf with hmap | hadapt
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
        exact lowerContainerPrimFn_plain _ _ _ (hfns g hg)
      · have hraw := mem_dedupFnsByName hadapt
        obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
        cases hfind : (activeContainerPrimBindings cfg).find? (·.fnName == g.name) with
        | none => simp [hfind] at hmem
        | some b =>
          simp only [hfind] at hmem
          exact adaptersForContainerPrimFn_plain cfg.enums b g f hmem
  unfold lowerContainerPrimOps
  split
  · intro f hf
    unfold pruneUnreachable at hf
    exact hcore f (List.mem_filter.mp hf).1
  · exact hcore

mutual

/-- `rewriteOpaqueExpr` preserves `Lower.isPlainExpr = true` on every expression. -/
theorem rewriteOpaqueExpr_plain (specs : List OpaqueContainerSpec) :
    ∀ (e : Expr), isPlainExpr e = true → isPlainExpr (rewriteOpaqueExpr specs e) = true
  | .store (.construct nm targs ctor xs), h => by
    unfold rewriteOpaqueExpr
    cases specs.find? (·.enumName == nm) with
    | none => exact rewriteOpaqueExprList_plain specs xs h
    | some s =>
      dsimp only
      split
      · unfold OpaqueContainerSpec.emptyCallExpr; cases s.kind <;> rfl
      · exact rewriteOpaqueExprList_plain specs xs h
  | .store (.literal n), _ => rfl
  | .store (.var x), _ => rfl
  | .store (.global _ _), h => h
  | .store (.control _ _), h => h
  | .store (.tuple xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.array xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.repeat x n), h => rewriteOpaqueExpr_plain specs x h
  | .store (.index x i), h => rewriteOpaqueExpr_plain specs x h
  | .store (.slice x a b), h => rewriteOpaqueExpr_plain specs x h
  | .store (.builtin op xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.update ps xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.record hd xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.member x f), h => rewriteOpaqueExpr_plain specs x h
  | .store (.constructAs ps t c xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.project x i), h => rewriteOpaqueExpr_plain specs x h
  | .store (.letValue p x b), h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs x h.1, rewriteOpaqueExpr_plain specs b h.2⟩
  | .store (.store x), h => rewriteOpaqueExpr_plain specs (.store x) h
  | .store (.load x), h => rewriteOpaqueExpr_plain specs x h
  | .store (.hint t x ch), h => rewriteOpaqueExpr_plain specs x h
  | .store (.neg x), h => rewriteOpaqueExpr_plain specs x h
  | .store (.binary op x y), h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs x h.1, rewriteOpaqueExpr_plain specs y h.2⟩
  | .store (.call nm ta xs), h => rewriteOpaqueExprList_plain specs xs h
  | .store (.matchValue s arms), h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs s h.1, rewriteOpaqueArms_plain specs arms h.2⟩
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    rewriteOpaqueExprList_plain specs xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .load x, h | .hint _ x _, h | .neg x, h =>
    rewriteOpaqueExpr_plain specs x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs x h.1, rewriteOpaqueExpr_plain specs y h.2⟩
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs s h.1, rewriteOpaqueArms_plain specs arms h.2⟩
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => h

theorem rewriteOpaqueExprList_plain (specs : List OpaqueContainerSpec) :
    ∀ (xs : List Expr), isPlainList xs = true → isPlainList (rewriteOpaqueExprList specs xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs x h.1, rewriteOpaqueExprList_plain specs xs h.2⟩

theorem rewriteOpaqueArms_plain (specs : List OpaqueContainerSpec) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (rewriteOpaqueArms specs arms) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨rewriteOpaqueExpr_plain specs b h.1, rewriteOpaqueArms_plain specs rest h.2⟩

end

/-- `rewriteContainerTypesProgram` preserves `Lower.isPlainExpr = true` on every function body. -/
theorem rewriteContainerTypesProgram_plain (specs : List OpaqueContainerSpec)
    {prog : Aiur.Generic.Program Nat}
    (hfns : ∀ f ∈ prog.functions, isPlainExpr f.body = true) :
    ∀ f ∈ (rewriteContainerTypesProgram specs prog).functions, isPlainExpr f.body = true := by
  intro f hf
  unfold rewriteContainerTypesProgram at hf
  split at hf
  · exact hfns f hf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact rewriteOpaqueExpr_plain specs g.body (hfns g hg)

private theorem flatMap_eq_nil_of {α β : Type} {f : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = []) → xs.flatMap f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_eq_nil_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- With `enums = []`, no adapter functions are demanded. -/
theorem demandedContainerPrimAdapters_nil (active : List ContainerPrimBinding) (fns : List Fn) :
    demandedContainerPrimAdapters [] active fns = [] := by
  unfold demandedContainerPrimAdapters
  have hflat : (fns.flatMap fun f =>
      match active.find? (·.fnName == f.name) with
      | some b => adaptersForContainerPrimFn [] b f
      | none => []) = [] := by
    refine flatMap_eq_nil_of fun f _ => ?_
    cases active.find? (·.fnName == f.name) with
    | none => rfl
    | some b => simp [adaptersForContainerPrimFn]
  rw [hflat]; rfl

/-- When `cfg.enums = []`, `lowerContainerPrimOpsCore` appends no adapters and maps
`lowerContainerPrimFn` with default `enums := []`. -/
theorem lowerContainerPrimOpsCore_nil_enums {cfg : ContainerPrimConfig} (h : cfg.enums = [])
    (fns : List Fn) :
    lowerContainerPrimOpsCore cfg fns =
      let active := activeContainerPrimBindings cfg
      if active.isEmpty then fns
      else fns.map (fun f => lowerContainerPrimFn active cfg.inlineOps f) := by
  unfold lowerContainerPrimOpsCore
  simp only [h, demandedContainerPrimAdapters_nil, List.append_nil]

/-! ## Section 4: Demand-Driven Deduplicated Multi-Field Linker & World Check -/

mutual

private def exprHasPrefix (pfx : String) : Expr → Bool
  | .call nm _ xs => nm.startsWith pfx || exprListHasPrefix pfx xs
  | .global nm _ => nm.startsWith pfx
  | .literal _ | .var _ | .control _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListHasPrefix pfx xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasPrefix pfx x
  | .letValue _ x b | .binary _ x b => exprHasPrefix pfx x || exprHasPrefix pfx b
  | .matchValue x arms => exprHasPrefix pfx x || armsHasPrefix pfx arms

private def exprListHasPrefix (pfx : String) : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPrefix pfx x || exprListHasPrefix pfx xs

private def armsHasPrefix (pfx : String) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => exprHasPrefix pfx b || armsHasPrefix pfx rest

end

mutual

private def tyHasPrefix (pfx : String) : Lower.Ty → Bool
  | .named nm args => nm.startsWith pfx || tyListHasPrefix pfx args
  | .tuple ts => tyListHasPrefix pfx ts
  | .array t _ | .ptr t => tyHasPrefix pfx t
  | _ => false

private def tyListHasPrefix (pfx : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasPrefix pfx t || tyListHasPrefix pfx ts

end

private def fnHasPrefix (pfx : String) (f : Fn) : Bool :=
  exprHasPrefix pfx f.body ||
  tyHasPrefix pfx f.result ||
  f.params.any (fun p => tyHasPrefix pfx p.2)

/-- True iff any function in `fns` references `ContainerPrim::*`. -/
def usesContainerPrimLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "ContainerPrim::")

/-- Deduplicated `Aiur.Modules.Program Nat` composition extending
`KernelPrimLink.linkedProgramWithKernelPrimNat` with demand-linked
`Aiur.Library.Option.declarations` and `ContainerPrimSpec.containerPrimModule`
(reusing ONLY existing `UInt8` tables; zero extra `UInt32`/`UInt64` linkage unless already demanded). -/
def linkedProgramWithContainerPrimNat (cfg : LinkConfig) (lp : LoweredProgram)
    (forceContainerPrim : Bool := false) (forceKernelPrim : Bool := false) :
    Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needContainerPrim := forceContainerPrim || usesContainerPrimLibrary fns
  let needKernelPrim := forceKernelPrim || usesKernelPrimLibrary fns
  let needBlake3 := cfg.linkBlake3 || usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || usesIxvmIOLibrary fns
  let needOptions := needContainerPrim || fns.any (fnHasPrefix "Options::")
  let needBytes := needContainerPrim || needKernelPrim || needBlake3 || needStarkIO ||
    needKzgIO || needIxvmIO || fns.any (fnHasPrefix "Bytes::")
  let needLists := needBytes || needContainerPrim || needKernelPrim || needBlake3 ||
    needStarkIO || needKzgIO || needIxvmIO || fns.any (fnHasPrefix "Lists::")
  let needU64 := lp.tier == .u64 || needKernelPrim || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needStarkIO || needIxvmIO
  let needU8Byte := lp.tier == .byte256
  let needFields := FieldLower.usesFieldsLibrary fns || needBlake3 || needGoldilocks
  let acc : Aiur.Modules.Program Nat := {}
  let acc := if needU8Byte then acc.append TypedLower.u8ByteModule else acc
  let acc := if needU8 then acc.append Aiur.Library.U8.source else acc
  let acc := if needU32 then acc.append Aiur.Library.U32.declarations else acc
  let acc := if needU64 then acc.append Aiur.Library.U64.declarations else acc
  let acc := if needOptions then acc.append Aiur.Library.Option.declarations else acc
  let acc := if needLists then acc.append Aiur.Library.List.declarations else acc
  let acc := if needFields then acc.append Aiur.Library.Field.declarations else acc
  let acc := if needBytes then acc.append Aiur.Library.Bytes.declarations else acc
  let acc := if needBlake3 then acc.append Aiur.Library.Blake3.declarations else acc
  let acc := if needGoldilocks then
    acc.append (if cfg.emulateGoldilocks then Aiur.Library.Field.Goldilocks.Emulated.declarations
                else Aiur.Library.Field.Goldilocks.declarations)
    else acc
  let acc := if needStarkIO then acc.append WitnessIO.starkIOModule else acc
  let acc := if needKzgIO then acc.append WitnessIO.kzgIOModule else acc
  let acc := if needIxvmIO then acc.append WitnessIO.ixvmIOModule else acc
  let acc := if needKernelPrim then acc.append KernelPrimSpec.kernelPrimModule else acc
  let acc := if needContainerPrim then acc.append containerPrimModule else acc
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Specialize `linkedProgramWithContainerPrimNat` over any prime field `F`
(Goldilocks, BN254 `Fr`, BLS12-381 `Fr`, or arbitrary `ZMod p`). -/
def linkedProgramWithContainerPrim (F : Type) [NatCast F] (cfg : LinkConfig)
    (lp : LoweredProgram) (forceContainerPrim : Bool := false)
    (forceKernelPrim : Bool := false) : Aiur.Modules.Program F :=
  (linkedProgramWithContainerPrimNat cfg lp forceContainerPrim forceKernelPrim).toField F

/-- Executable world check extending `KernelPrimLink.checkKernelPrimLinkedWorld` with
demand-gated `ContainerPrimSpec.checkContainerPrimWorld`. -/
def checkContainerPrimLinkedWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : LoweredProgram)
    (aliasSpec? : Option AliasSpec := none) : Bool :=
  checkKernelPrimLinkedWorld s lp aliasSpec? &&
  (!usesContainerPrimLibrary lp.program.functions || checkContainerPrimWorld s)

theorem checkContainerPrimLinkedWorld_sound {F : Type} [Field F] [DecidableEq F]
    {s : Aiur.Generic.Source F} {lp : LoweredProgram} {aliasSpec? : Option AliasSpec}
    (h : checkContainerPrimLinkedWorld s lp aliasSpec? = true) :
    checkKernelPrimLinkedWorld s lp aliasSpec? = true ∧
    (usesContainerPrimLibrary lp.program.functions = true → checkContainerPrimWorld s = true) := by
  unfold checkContainerPrimLinkedWorld at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hu => ?_⟩
  rcases h.2 with h0 | h1
  · exact absurd hu (by simp [h0])
  · exact h1

/-! ## Section 5: Certified Per-Op & Whole-Program Backward Simulation Soundness -/

section PerOpSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Canonical mathematical specification of every `ContainerPrimOp` instantiated at concrete
monomorphic value type `valTy : Aiur.Generic.Ty`, polymorphic over any abstract value type
`α : Type` and heap-monotone representation relation `R : Heap F → α → SourceValue F → Prop`. -/
def ContainerPrimOpSpec (F : Type) [Field F] :
    ContainerPrimOp → Aiur.Generic.Ty → Heap F → Heap F →
      List (SourceValue F) → SourceValue F → Prop
  | .idxNil, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop),
      args = [] → Heap.Extends h h' ∧
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' [] r
  | .idxCons, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop), HeapMono₂ R →
      ∀ x xs vx ptl, args = [vx, ptl] → R h x vx →
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs ptl →
      Heap.Extends h h' ∧
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (x :: xs) r
  | .idxDrop, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop) (xs : List α) (n : Nat) p,
      n < 2 ^ 57 → args = [p, .field (n : F)] →
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p →
      Heap.Extends h h' ∧
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (xs.drop n) r
  | .idxLookup, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop) (xs : List α) (n : Nat) p,
      n < 2 ^ 57 → args = [p, .field (n : F)] →
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p →
      Heap.Extends h h' ∧ RepOption (optionEnumName valTy) R h' xs[n]? r
  | .idxLookupOrDefault, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop), HeapMono₂ R →
      ∀ (xs : List α) (n : Nat) dVal p vd, n < 2 ^ 57 → args = [p, .field (n : F), vd] →
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p →
      R h dVal vd →
      Heap.Extends h h' ∧ R h' (xs[n]?.getD dVal) r
  | .idx16Empty, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop),
      args = [] → Heap.Extends h h' ∧ RepIdx16Tree (idx16NodeEnum valTy) R h' .empty r
  | .idx16Get, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop) pref t p vq,
      args = [p, vq] → Idx16Tree.Wf pref 0 t → RepIdx16Tree (idx16NodeEnum valTy) R h t p →
      h' = h ∧ ∃ q : Nat, q < 65536 ∧ vq = .field (q : F) ∧
        RepOption (optionEnumName valTy) R h (t.get q) r
  | .idx16Set, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop), HeapMono₂ R →
      ∀ pref t val p vk vv, args = [p, vk, vv] →
      Idx16Tree.Wf pref 0 t → RepIdx16Tree (idx16NodeEnum valTy) R h t p → R h val vv →
      ∃ (k : Nat) (t' : Idx16Tree α), k < 65536 ∧ vk = .field (k : F) ∧ Heap.Extends h h' ∧
        RepIdx16Tree (idx16NodeEnum valTy) R h' t' r ∧ Idx16Tree.Wf pref 0 t' ∧
        ∀ q < 65536, t'.get q = if q = k then some val else t.get q
  | .addrEmpty, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop),
      args = [] → Heap.Extends h h' ∧
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' .empty r
  | .addrFind, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop) pref t q p pq,
      args = [p, pq] → RadixMap.Wf pref 0 t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p → AddrRefRel h q pq →
      h' = h ∧ RepOption (optionEnumName valTy) R h (t.find q) r
  | .addrFindOrDefault, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop) pref t q dVal p pq vd,
      args = [p, pq, vd] → RadixMap.Wf pref 0 t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p →
      AddrRefRel h q pq → R h dVal vd →
      h' = h ∧ R h ((t.find q).getD dVal) r
  | .addrInsert, valTy, h, h', args, r =>
    ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop), HeapMono₂ R →
      ∀ pref t k val p pk pv, args = [p, pk, pv] →
      RadixMap.Wf pref 0 t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p →
      AddrRefRel h k pk → R h val pv →
      ∃ t', Heap.Extends h h' ∧
        RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' t' r ∧
        RadixMap.Wf pref 0 t' ∧
        ∀ q, t'.find q = if q = k then some val else t.find q

/-- **Unified Per-Op Operational Soundness**: under `ContainerPrimContracts world`, any `EvalFn`
derivation of `genericFnSym op.qualifiedCall valTy` satisfies `ContainerPrimOpSpec F op valTy`
(and extends the heap). -/
theorem evalFn_containerPrimOp_sound {world : World F}
    (c : ContainerPrimContracts world) {op : ContainerPrimOp} {valTy : Aiur.Generic.Ty}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (genericFnSym op.qualifiedCall valTy) args h r h') :
    Heap.Extends h h' ∧ ContainerPrimOpSpec F op valTy h h' args r := by
  refine ⟨ev.heap_extends, ?_⟩
  cases op with
  | idxNil => rintro α R rfl; exact c.idx_nil valTy R h r h' ev
  | idxCons => rintro α R hR x xs vx ptl rfl hx hxs; exact c.idx_cons valTy R hR x xs vx ptl h r h' hx hxs ev
  | idxDrop => rintro α R xs n p hn rfl hxs; exact c.idx_drop valTy R xs n p h r h' hn hxs ev
  | idxLookup => rintro α R xs n p hn rfl hxs; exact c.idx_lookup valTy R xs n p h r h' hn hxs ev
  | idxLookupOrDefault =>
    rintro α R hR xs n dVal p vd hn rfl hxs hd
    exact c.idx_lookup_or_default valTy R hR xs n dVal p vd h r h' hn hxs hd ev
  | idx16Empty => rintro α R rfl; exact c.idx16_empty valTy R h r h' ev
  | idx16Get => rintro α R pref t p vq rfl hwf ht; exact c.idx16_get valTy R pref t p vq h r h' hwf ht ev
  | idx16Set =>
    rintro α R hR pref t val p vk vv rfl hwf ht hvv
    exact c.idx16_set valTy R hR pref t val p vk vv h r h' hwf ht hvv ev
  | addrEmpty => rintro α R rfl; exact c.addr_empty valTy R h r h' ev
  | addrFind => rintro α R pref t q p pq rfl hwf ht hq; exact c.addr_find valTy R pref t q p pq h r h' hwf ht hq ev
  | addrFindOrDefault =>
    rintro α R pref t q dVal p pq vd rfl hwf ht hq hd
    exact c.addr_find_or_default valTy R pref t q dVal p pq vd h r h' hwf ht hq hd ev
  | addrInsert =>
    rintro α R hR pref t k val p pk pv rfl hwf ht hk hvv
    exact c.addr_insert valTy R hR pref t k val p pk pv h r h' hwf ht hk hvv ev

private theorem evalExpr_gcall_inv {world : World F} {locals : Environment F Nat}
    {name : String} {ty : Aiur.Generic.Ty} {args : List (Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some [ty]) args) h r h') :
    ∃ vs hm,
      EvalArgs world [] locals args h vs hm ∧
      EvalFn world (genericFnSym name ty) vs hm r h' := by
  cases ev with
  | call hargs hcal =>
    have hInst : instanceName [] name (some [ty]) = genericFnSym name ty := by
      simp [instanceName, genericFnSym]
    rw [hInst] at hcal
    exact ⟨_, _, hargs, hcal⟩

/-- Per-op call-site inversion for `containerPrimOpExpr`. -/
theorem evalExpr_containerPrimOpExpr_inv {world : World F} {locals : Environment F Nat}
    {op : ContainerPrimOp} {valTy : Lower.Ty} {xs : List Expr} {e : Expr}
    (hop : containerPrimOpExpr op valTy xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ vs hm,
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
      vs.length = op.arity ∧
      EvalFn world (op.instanceSymbol valTy) vs hm r h' := by
  unfold containerPrimOpExpr at hop
  split at hop
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    injection hop with he; subst he
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
      qualifyName_containerPrimOp, map_qualifyExprF] at ev
    obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_gcall_inv ev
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
    exact ⟨vs, hm, eva, hvsLen.trans hcond.2, hcal⟩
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
        have hkv : locals.find? (·.1 == k) = some (k, v) := hlook k v (by simp)
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hkv evHd
        have htl : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
          fun k' v' hm => hlook k' v' (by simp [hm])
        obtain ⟨rfl, rfl⟩ := ih htl hlen evTl
        exact ⟨rfl, rfl⟩

end PerOpSoundness

/-! ### Whole-Program Backward Simulation for `lowerContainerPrimOps` (`ContainerPrimIntrinsicWorld`) -/

section WholeProgramBackward

variable {F : Type} [Field F] [DecidableEq F]

/-- Reference-world semantic specification of a monomorphic `ContainerPrimBinding` `b` in `wOrig`:
* `noColon`: `b.fnName` is a local `Prog` function name (unqualified).
* `canonical`: any `EvalFn` of `b.op.instanceSymbol b.valTy` (which satisfies `ContainerPrimOpSpec`
  under `ContainerPrimContracts`) refines `Prog::<b.fnName>` on the same arguments and heaps. -/
structure ContainerPrimBindingSpec (wOrig : World F) (b : ContainerPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical :
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = b.op.arity →
      EvalFn wOrig (b.op.instanceSymbol b.valTy) args h r h' →
      ContainerPrimOpSpec F b.op (qualifyTy b.valTy) h h' args r →
      EvalFn wOrig (qualified b.fnName) args h r h'

/-- Demand-gated contract world for `lowerContainerPrimOps`:
requires `ContainerPrimContracts wOrig` only when `active` is non-empty, together with
`ContainerPrimBindingSpec` for every active binding. -/
structure ContainerPrimIntrinsicWorld (wOrig : World F) (active : List ContainerPrimBinding) : Prop where
  contracts : active ≠ [] → ContainerPrimContracts wOrig
  bindings_ok : ∀ b ∈ active, ContainerPrimBindingSpec wOrig b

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
  | (p1, b1) :: _, (p2, _) :: _, .cons hhd htl, bs, body', hsel => by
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

private theorem evalExpr_lowerContainerPrimCall_backward {wOrig : World F}
    {bindings : List ContainerPrimBinding} {inlineOps : Bool}
    (hspec : ContainerPrimIntrinsicWorld wOrig bindings)
    {locals : Environment F Nat} {nm : String} {targs : Option (List Lower.Ty)}
    {xs xs' : List Expr}
    (hrel : List.Forall₂ (fun x x' =>
      ∀ h h' r,
        EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
        EvalExpr wOrig [] locals (qualifyExprF F x) h r h') xs xs')
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] locals
      (qualifyExprF F (lowerContainerPrimCall bindings inlineOps nm targs xs')) h r h') :
    EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
  have hfallback :
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs')) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
    intro evc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at evc ⊢
    cases evc with
    | call ea ef => exact .call (evalArgs_lift_forall2 hrel ea) ef
  unfold lowerContainerPrimCall at ev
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
        cases he : containerPrimOpExpr b.op b.valTy xs' with
        | none => rw [he] at ev; exact hfallback ev
        | some e =>
          rw [he] at ev
          obtain ⟨vs, hm, eva', hlen, hcal⟩ := evalExpr_containerPrimOpExpr_inv he ev
          have eva := evalArgs_lift_forall2 hrel eva'
          have ⟨_, hopSpec⟩ := evalFn_containerPrimOp_sound (hspec.contracts hneNil) hcal
          have hfn := hbSpec.canonical vs hm h' r hlen hcal hopSpec
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
            Option.map_some, List.map_nil]
          exact .call eva (by rwa [hInst])
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev
    exact hfallback ev

mutual

/-- **Core Expression Backward Simulation for `lowerContainerPrimExpr`**. -/
theorem evalExpr_lowerContainerPrimExpr_backward {wOrig : World F}
    {bindings : List ContainerPrimBinding} {inlineOps : Bool}
    (hspec : ContainerPrimIntrinsicWorld wOrig bindings) :
    ∀ (e : Expr) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExpr wOrig [] locals
        (qualifyExprF F (lowerContainerPrimExpr bindings inlineOps e)) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F e) h r h'
  | .call nm targs xs, locals, h, h', r, ev =>
    evalExpr_lowerContainerPrimCall_backward hspec
      (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals) ev
  | .tuple xs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple ea =>
      exact .tuple (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals) ea)
  | .array xs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | array ea =>
      exact .array (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals) ea)
  | .construct ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | construct ea =>
      exact .construct (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals) ea)
  | .constructAs ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | constructAs ea =>
      exact .constructAs (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals) ea)
  | .record ty fs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | record ea =>
      exact .record (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec fs locals) ea)
  | .update ty fs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | update ea hu =>
      exact .update (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec fs locals) ea) hu
  | .builtin op xs, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin ea ha =>
      exact .builtin (evalArgs_lift_forall2 (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals) ea) ha
  | .repeat x n, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» evx => exact .«repeat» (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx)
  | .index x i, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index evx hp => exact .index (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .slice x a b, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice evx hs => exact .slice (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) hs
  | .member x f, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | member evx hm => exact .member (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) hm
  | .project x i, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project evx hp => exact .project (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .store x, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store evx => exact .store (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx)
  | .load x, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load evx hl => exact .load (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) hl
  | .hint ty x ch, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint evx ht => exact .hint (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) ht
  | .neg x, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg evx ho => exact .neg (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) ho
  | .binary op x y, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evl evr ho =>
      exact .binary (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evl)
        (evalExpr_lowerContainerPrimExpr_backward hspec y locals _ _ _ evr) ho
  | .letValue pat x b, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evx hm evb =>
      exact .letValue (evalExpr_lowerContainerPrimExpr_backward hspec x locals _ _ _ evx) hm
        (evalExpr_lowerContainerPrimExpr_backward hspec b _ _ _ _ evb)
  | .matchValue s arms, locals, h, h', r, ev => by
    simp only [lowerContainerPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyArmsF] at ev ⊢
    cases ev with
    | matchValue evs hsel evbr =>
      obtain ⟨body, hsel', hbr⟩ :=
        selectArm_lift_backward (evalExpr_lowerContainerPrimArms_forall2 hspec arms) hsel
      exact .matchValue (evalExpr_lowerContainerPrimExpr_backward hspec s locals _ _ _ evs)
        hsel' (hbr _ _ _ _ evbr)
  | .literal _, _, _, _, _, ev => ev
  | .var _, _, _, _, _, ev => ev
  | .global _ _, _, _, _, _, ev => ev
  | .control _ _, _, _, _, _, ev => ev

theorem evalExpr_lowerContainerPrimExprList_forall2 {wOrig : World F}
    {bindings : List ContainerPrimBinding} {inlineOps : Bool}
    (hspec : ContainerPrimIntrinsicWorld wOrig bindings) :
    ∀ (xs : List Expr) (locals : Environment F Nat),
      List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h')
        xs (lowerContainerPrimExprList bindings inlineOps xs)
  | [], _ => .nil
  | x :: xs, locals =>
    .cons (fun h h' r ev => evalExpr_lowerContainerPrimExpr_backward hspec x locals h h' r ev)
      (evalExpr_lowerContainerPrimExprList_forall2 hspec xs locals)

theorem evalExpr_lowerContainerPrimArms_forall2 {wOrig : World F}
    {bindings : List ContainerPrimBinding} {inlineOps : Bool}
    (hspec : ContainerPrimIntrinsicWorld wOrig bindings) :
    ∀ (arms : List (Pat × Expr)),
      List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2)
        arms (lowerContainerPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest =>
    .cons ⟨rfl, fun bs h1 h2 r ev => evalExpr_lowerContainerPrimExpr_backward hspec b bs h1 h2 r ev⟩
      (evalExpr_lowerContainerPrimArms_forall2 hspec rest)

end

/-- Function-level backward simulation for `lowerContainerPrimFn` (canonical monomorphic ABI). -/
theorem evalExpr_lowerContainerPrimFn_backward {wOrig : World F}
    {bindings : List ContainerPrimBinding} {inlineOps : Bool}
    (hspec : ContainerPrimIntrinsicWorld wOrig bindings)
    {f : Fn}
    (hOrigHas : WorldHasFn wOrig (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (hOrigPlain : isPlainExpr f.body = true)
    (hnd : (f.params.map Prod.fst).Nodup)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
      (qualifyExprF F (lowerContainerPrimFn bindings inlineOps f).body) h r h') :
    EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
  have hplainQ : isPlainExpr (qualifyExprF F f.body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact hOrigPlain
  unfold lowerContainerPrimFn at ev
  cases hfind : bindings.find? (·.fnName == f.name) with
  | none =>
    rw [hfind] at ev
    exact evalExpr_lowerContainerPrimExpr_backward hspec f.body _ h h' r ev
  | some b =>
    rw [hfind] at ev
    dsimp only at ev
    by_cases htp : f.typeParams.isEmpty = true
    · simp only [htp, ↓reduceIte] at ev
      cases hbody : containerPrimOpBody b.op b.valTy f.params f.result [] with
      | none =>
        rw [hbody] at ev
        exact evalExpr_lowerContainerPrimExpr_backward hspec f.body _ h h' r ev
      | some body' =>
        rw [hbody] at ev
        have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
        have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
        have hbNm : b.fnName = f.name := by
          have := List.find?_some hfind
          simpa [beq_iff_eq] using this
        have hbSpec := hspec.bindings_ok b hbMem
        unfold containerPrimOpBody at hbody
        split at hbody
        · cases hbody
        · split at hbody
          · next hcanon =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcanon
            injection hbody with hEq; subst hEq
            have hlenMap : (f.params.map Prod.fst).length = args.length := by simp [hlen]
            have hlook : ∀ k v, (k, v) ∈ (f.params.map Prod.fst).zip args →
                ((f.params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
              fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
              List.map, qualifyName_containerPrimOp, map_qualifyExprF] at ev
            obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_gcall_inv ev
            have hmapEq : (f.params.map fun p => vE p.1) = (f.params.map Prod.fst).map vE := by
              rw [List.map_map]; rfl
            rw [hmapEq] at eva
            obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
            have har : vals.length = b.op.arity := by
              have hpLen : f.params.length = b.op.arity := by
                have := congrArg List.length hcanon.1
                simp only [List.length_map, ContainerPrimOp.canonicalParamTys_length] at this
                exact this
              exact hlen.trans hpLen
            have ⟨_, hopSpec⟩ := evalFn_containerPrimOp_sound (hspec.contracts hneNil) hcal
            have hfnOrig : EvalFn wOrig (qualified f.name) vals hm r h' := by
              rw [← hbNm]; exact hbSpec.canonical vals hm h' r har hcal hopSpec
            exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
          · simp at hbody
    · simp only [htp, Bool.false_eq_true, ↓reduceIte] at ev
      exact evalExpr_lowerContainerPrimExpr_backward hspec f.body _ h h' r ev

private theorem lowerContainerPrimFn_name_params (bindings : List ContainerPrimBinding)
    (inlineOps : Bool) (f : Fn) :
    (lowerContainerPrimFn bindings inlineOps f).name = f.name ∧
    (lowerContainerPrimFn bindings inlineOps f).params = f.params := by
  unfold lowerContainerPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some _ =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **Program-Level Backward Soundness for `lowerContainerPrimOpsCore`** over arbitrary
`[Field F] [DecidableEq F]`: every `EvalFn` derivation in the container-linked world `wOpt`
simulates backward to `EvalFn` in the pre-intrinsic world `wOrig`. -/
theorem lowerContainerPrimOpsCore_backward {wOpt wOrig : World F}
    {cfg : ContainerPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (haux : SameAuxWorld wOpt wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hOptHas : WorldHasFns wOpt (lowerContainerPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ lowerContainerPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : ContainerPrimIntrinsicWorld wOrig (activeContainerPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  rw [lowerContainerPrimOpsCore_nil_enums hNoEnums] at hOptHas hExt
  dsimp only at hOptHas hExt
  by_cases hempty : (activeContainerPrimBindings cfg).isEmpty = true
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
  · have he : (activeContainerPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hOptHas hExt
    set active := activeContainerPrimBindings cfg
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params)
        fns (fns.map (lowerContainerPrimFn active cfg.inlineOps)) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerContainerPrimFn_name_params active cfg.inlineOps f
    have hPlainOpt : ∀ f' ∈ fns.map (lowerContainerPrimFn active cfg.inlineOps),
        isPlainExpr f'.body = true := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerContainerPrimFn_plain active cfg.inlineOps [] (hPlain f hf)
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
      (lowerContainerPrimFn_name_params active cfg.inlineOps g).1.symm.trans hnm
    have hgf : g = f := hUnique g f hg hf hgnm
    subst hgf
    exact evalExpr_lowerContainerPrimFn_backward hspec (hOrigHas g hg) (hPlain g hg)
      (hndParams g hg) hlen evBody

/-- **End-to-End Whole-Program Backward Soundness for `lowerContainerPrimOps` + `pruneUnreachable`**
over arbitrary `[Field F] [DecidableEq F]`: composes `InlineFuseProof.pruneUnreachable_backward`
with `lowerContainerPrimOpsCore_backward`. -/
theorem lowerContainerPrimOps_backward {wPruned wMid wOrig : World F}
    {cfg : ContainerPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid)
    (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerContainerPrimOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerContainerPrimOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerContainerPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerContainerPrimOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerContainerPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : ContainerPrimIntrinsicWorld wOrig (activeContainerPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evMid : EvalFn wMid nm args h r h' := by
    unfold lowerContainerPrimOps at hPrunedHas hExtPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPrunedHas hExtPM
      have hsub : WorldSub wPruned wMid := by
        refine ⟨hauxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerContainerPrimOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨types, locals, body⟩
          obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
          exact hMidProv f hf args' hlen
        · exact hExtPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPrunedHas hExtPM
      exact pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact lowerContainerPrimOpsCore_backward hNoEnums hauxMO hndNames hndParams hPlain
    hMidHas hOrigHas hOrigProv hExtMO hspec evMid

end WholeProgramBackward

/-! ## Section 6: `ContainerPrimLowerBridge`, 3-Field Corollaries & End-to-End `Claim.Accepted` / `ContainerPrimCert` -/

section EndToEndContainerPrim

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.CompiledCert (ArtifactKind)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram)
open IxCC.AiurBackend.TypedClaim (typed_entry_source_sound_checked result_fieldNat)
open IxCC.AiurBackend.Claim (Accepted obs_nat)
open IxCC.AiurBackend.Progress (checkShape neverStuck_of_checkShape)

/-- Bundles the structural world correspondence connecting a final pruned `ContainerPrim`-linked
world `wPruned` back through its unpruned intermediate world `wMid` to the pre-intrinsic
`TypedLower` world `wOrig`. -/
structure ContainerPrimLowerBridge {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : ContainerPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  noEnums : cfg.enums = []
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerContainerPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerContainerPrimOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerContainerPrimOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerContainerPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerContainerPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  intrinsicWorld : ContainerPrimIntrinsicWorld wOrig (activeContainerPrimBindings cfg)

/-- Lift any `EvalFn` derivation across a `ContainerPrimLowerBridge`. -/
theorem ContainerPrimLowerBridge.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : ContainerPrimConfig} {fns : List Fn}
    (bridge : ContainerPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerContainerPrimOps_backward bridge.noEnums bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld ev

/-- Goldilocks (`p_G`) specialization of `lowerContainerPrimOps_backward`. -/
theorem lowerContainerPrimOps_backward_goldilocks
    {wPruned wOrig : World GLF} {cfg : ContainerPrimConfig} {fns : List Fn}
    (bridge : ContainerPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BN254 `Fr` specialization of `lowerContainerPrimOps_backward`. -/
theorem lowerContainerPrimOps_backward_bn254
    {wPruned wOrig : World Aiur.Library.Field.BN254.F} {cfg : ContainerPrimConfig} {fns : List Fn}
    (bridge : ContainerPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BN254.F)}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BLS12-381 `Fr` specialization of `lowerContainerPrimOps_backward`. -/
theorem lowerContainerPrimOps_backward_bls12381
    {wPruned wOrig : World Aiur.Library.Field.BLS12381.F} {cfg : ContainerPrimConfig} {fns : List Fn}
    (bridge : ContainerPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- **Direct `Claim.Accepted` Soundness Bridge (Goldilocks)**:
composes an accepted Goldilocks `Claim.Accepted` proof on a `lowerContainerPrimOps`-linked circuit
directly with `ContainerPrimLowerBridge` + `TypedClaim` + `Progress.checkShape` (escape-free). -/
theorem accepted_containerPrim_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : ContainerPrimConfig}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GLF} (prepared : Aiur.Modules.Prepared moduleProg)
    {sOrig : Aiur.Generic.Source GLF}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : ContainerPrimLowerBridge prepared.environment.source.world cpCfg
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

/-- **Certified `ContainerPrim`-Linked Artifact Certificate (`ContainerPrimCert`)** over an
arbitrary prime field `F`, mirroring `KernelPrimLink.KernelPrimCert`. -/
structure ContainerPrimCert {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {cpCfg : ContainerPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : natCoreProgram P shapeCert = true
  linkedEq : lpLinked = lowerContainerPrimProgram cpCfg lp
  aliasSpec : AliasSpec
  targetEntryEq : aliasSpec.targetEntry = qualified (entryName entryIdx)
  identityOk : aliasSpec.hasWrapper = false →
    aliasSpec.entry = aliasSpec.targetEntry ∧ aliasSpec.assertOk = false
  worldOk : checkContainerPrimLinkedWorld prepared.environment.source lpLinked (some aliasSpec) = true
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

/-- **End-to-End Multi-Field `--assert-ok` Theorem for `ContainerPrimCert`** over any prime field
`ZMod p` (`[Fact (Nat.Prime p)]`). -/
theorem ContainerPrimCert.accepted_assertOk_source {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : ContainerPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : ContainerPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : ContainerPrimLowerBridge prepared.environment.source.world cpCfg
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
    (checkKernelPrimLinkedWorld_sound (checkContainerPrimLinkedWorld_sound cert.worldOk).1).1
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

/-- Goldilocks (`p_G`) concrete end-to-end `ContainerPrimCert` theorem. -/
theorem containerPrimCert_assertOk_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : ContainerPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : ContainerPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source GLF} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : ContainerPrimLowerBridge prepared.environment.source.world cpCfg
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

/-- BN254 `Fr` concrete end-to-end `ContainerPrimCert` theorem. -/
theorem containerPrimCert_assertOk_bn254
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : ContainerPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : ContainerPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : ContainerPrimLowerBridge prepared.environment.source.world cpCfg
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

/-- BLS12-381 `Fr` concrete end-to-end `ContainerPrimCert` theorem. -/
theorem containerPrimCert_assertOk_bls12381
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : ContainerPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : ContainerPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : ContainerPrimLowerBridge prepared.environment.source.world cpCfg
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

end EndToEndContainerPrim

/-! ## Section 7: Linker Elaboration Smoke Check & Kernel-Checked Axiom Fences -/

/-- Goldilocks smoke test exercising `lowerContainerPrimOps` across canonical `Field` containers,
`&D_Val` pointer containers, `Prog::D_List` / `Prog::D_Opt` / `Prog::D_Digest` adapters, and
fail-closed rejection of `Prog::Obj` value types, verified end-to-end through `Aiur.Modules.prepare`. -/
def smokeCheckContainerPrimLink : String :=
  if isMonoValTy (.named "Obj" []) || isMonoValTy (.ptr (.named "Obj" [])) ||
      isMonoValTy (.ptr (.named "Prog::Obj" [])) then
    "fail: Obj not rejected"
  else
    let boxPtrTy : Lower.Ty := .ptr (.named "Box" [])
    let enums : List Aiur.Generic.EnumDecl :=
      [ { name := "Box", typeParams := []
          constructors := [{ name := "Mk", fields := [.field] }] }
      , { name := "MyList", typeParams := []
          constructors :=
            [ { name := "Nil", fields := [] }
            , { name := "Cons", fields := [boxPtrTy, .ptr (.named "MyList" [])] } ] }
      , { name := "MyOpt", typeParams := []
          constructors :=
            [ { name := "None", fields := [] }
            , { name := "Some", fields := [boxPtrTy] } ] }
      , { name := "Digest8", typeParams := []
          constructors := [{ name := "Mk", fields := List.replicate 8 .field }] } ]
    let rawFns : List Fn :=
      [ { name := "t_lookup", params := [("xs", .named "MyList" []), ("i", .field)]
          result := .named "MyOpt" [], isInline := false
          body := .construct "MyOpt" (some []) "None" [] }
      , { name := "m_empty", params := []
          result := radixPtrValTy boxPtrTy, isInline := false
          body := .call "ContainerPrim::addr_empty" (some [boxPtrTy]) [] }
      , { name := "m_insert"
          params := [("m", radixPtrValTy boxPtrTy), ("k", .named "Digest8" []), ("v", boxPtrTy)]
          result := radixPtrValTy boxPtrTy, isInline := false
          body := vE "m" }
      , { name := "m_find"
          params := [("m", radixPtrValTy boxPtrTy), ("k", .named "Digest8" [])]
          result := .named "MyOpt" [], isInline := false
          body := .construct "MyOpt" (some []) "None" [] }
      , { name := "main0"
          params := [("k0", .field), ("v", .field)]
          result := .field, isInline := false
          body :=
            letE "b" (.store (.construct "Box" (some []) "Mk" [vE "v"])) <|
            letE "xs" (.construct "MyList" (some []) "Cons"
              [vE "b", .store (.construct "MyList" (some []) "Nil" [])]) <|
            letE "o1" (callE "t_lookup" [vE "xs", litE 0]) <|
            letE "b1" (matchE (vE "o1")
              [ (.construct (.named "MyOpt" []) "None" [], vE "b")
              , (.construct (.named "MyOpt" []) "Some" [.bind "z"], vE "z") ]) <|
            letE "dg" (.construct "Digest8" (some []) "Mk"
              [vE "k0", litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]) <|
            letE "m0" (callE "m_empty" []) <|
            letE "m1" (callE "m_insert" [vE "m0", vE "dg", vE "b1"]) <|
            matchE (callE "m_find" [vE "m1", vE "dg"])
              [ (.construct (.named "MyOpt" []) "None" [], litE 0)
              , (.construct (.named "MyOpt" []) "Some" [.bind "p"],
                 matchE (.load (vE "p"))
                   [ (.construct (.named "Box" []) "Mk" [.bind "out"], vE "out") ]) ] } ]
    let cfg : ContainerPrimConfig :=
      { bindings :=
          [ { fnName := "t_lookup", op := .idxLookup, valTy := boxPtrTy, canInline := false }
          , { fnName := "m_empty", op := .addrEmpty, valTy := boxPtrTy, canInline := true }
          , { fnName := "m_insert", op := .addrInsert, valTy := boxPtrTy, canInline := false }
          , { fnName := "m_find", op := .addrFind, valTy := boxPtrTy, canInline := false } ]
        enums := enums }
    let fns' := lowerContainerPrimOps cfg rawFns
    if !usesContainerPrimLibrary fns' then "fail: usesContainerPrimLibrary"
    else if !fns'.all (fun f => isPlainExpr f.body) then "fail: not plain"
    else
      let progMod : Aiur.Modules.Program Nat :=
        { modules := [{ name := moduleName
                        body := .definitions { program := { enums, functions := fns' } } }] }
      let prog : Aiur.Modules.Program GLF :=
        (((((Aiur.Library.U8.templates.append Aiur.Library.Option.declarations).append
            Aiur.Library.List.declarations).append
            Aiur.Library.Bytes.declarations).append containerPrimModule).append progMod).toField _
      match Aiur.Modules.prepare prog ["Prog::main0"] with
      | .error e => s!"prepare_error: {e}"
      | .ok prep =>
        if ContainerPrimSpec.checkContainerPrimBaseFns prep.environment.source &&
            ContainerPrimSpec.checkContainerPrimFunctions prep.environment.source then "ok"
        else "fail: world check"

#guard smokeCheckContainerPrimLink == "ok"

section AxiomFences

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.eval_dataValListToList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_dataValListToList_sound

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.eval_listToDataValList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_listToDataValList_sound

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.lowerContainerPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerContainerPrimOps_plain

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.evalFn_containerPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_containerPrimOp_sound

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.lowerContainerPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerContainerPrimOps_backward

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.accepted_containerPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_containerPrim_nat

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.containerPrimCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrimCert_assertOk_goldilocks

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.containerPrimCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrimCert_assertOk_bn254

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.containerPrimCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrimCert_assertOk_bls12381

end AxiomFences

end IxCC.AiurBackend.ContainerPrimLink

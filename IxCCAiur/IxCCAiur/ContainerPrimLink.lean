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
     to a non-`Obj` nominal enum, or `&[Field; 32]`);
     rejects `Obj`, `Prog::Obj`, `&Obj`, `&Prog::Obj`, unbound type parameters, and any value
     type mentioning the opaque `UInt8::U8` fail-closed.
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
parameters), and `&[Field; 32]`. Strictly rejects `Obj`, `Prog::Obj`, `&Obj`, `&Prog::Obj`,
unbound type parameters, multi-column aggregates, and any value type mentioning the opaque
`UInt8::U8` (`Bytes::Stream`, `Bytes::AddressRef`, `&[UInt8::U8; 32]`): `Aiur.Modules.prepare`
erases opaque types inside stored bodies, so an explicit `UInt8::U8` type argument could never
pass `World.checkFunctions`. -/
def isMonoValTy : Lower.Ty → Bool
  | .field => true
  | .ptr (.named nm []) => nm != "Obj" && nm != "Prog::Obj"
  | .ptr (.array .field 32) => true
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
monomorphic value type `valTy` (`isMonoValTy valTy = true`), either unboxed (`boxed = false`,
`D<id>`) or pointer-boxed (`boxed = true`, `&D<id>`). -/
structure OptionEnumDesc where
  enumName : String
  noneCtor : String
  someCtor : String
  valTy : Lower.Ty
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for an unboxed (`D<id>`) or pointer-boxed (`&D<id>`) monomorphic
`Option`-like `Prog::D<id>` enum matching `ty`. -/
def findOptionEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option OptionEnumDesc :=
  let (nm?, boxed) : Option String × Bool :=
    match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty && ed.constructors.length == 2 then
          match ed.constructors.find? (·.fields.isEmpty),
                ed.constructors.find? (fun c => c.fields.length == 1) with
          | some cNone, some cSome =>
            match cSome.fields with
            | [vt] =>
              if isMonoValTy vt then
                some { enumName := nm, noneCtor := cNone.name, someCtor := cSome.name,
                       valTy := vt, boxed }
              else none
            | _ => none
          | _, _ => none
        else none
      | none => none
  | none => none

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
                    have hvtEq := loadValue_ptr_eq hat htl.type_eq hload
                    rw [hvtEq] at calRec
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
              simp only [DataValListValRel, Bool.false_eq_true, ↓reduceIte]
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
                    simp only [DataValListValRel, Bool.false_eq_true, ↓reduceIte]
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
              refine ⟨Heap.Extends.snoc h _, ?_⟩
              simp only [DataValListValRel, ↓reduceIte]
              exact ⟨h.length, .construct (qualified d.enumName) d.nilCtor [],
                by simp only [Value.type], by simp, .nil⟩
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno1
        | @cons _ _ _ vh _ hcell hhead htail =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm2
              subst hm2
              obtain ⟨vc, hm, evCon, rfl, rfl⟩ := evalExprN_store_inv evArm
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
                    have extSnoc := Heap.Extends.snoc hm
                      (.construct (qualified d.enumName) d.consCtor
                        [vh, .ptr (.enum (qualified d.enumName)) addr1])
                    have ext2 := ext1.trans extSnoc
                    refine ⟨ext2, ?_⟩
                    simp only [DataValListValRel, ↓reduceIte]
                    exact ⟨hm.length,
                      .construct (qualified d.enumName) d.consCtor
                        [vh, .ptr (.enum (qualified d.enumName)) addr1],
                      by simp only [Value.type], by simp,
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
        let noneE : Expr := .construct od.enumName (some []) od.noneCtor []
        let someE : Expr := .construct od.enumName (some []) od.someCtor [vE "_cp_ov"]
        let wrap (e : Expr) : Expr := if od.boxed then .store e else e
        some (matchE raw
          [ (.construct (.named "Options::Option" [valTy]) "None" [], wrap noneE)
          , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"], wrap someE) ])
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

/-- True iff nominal enum name `nm` refers to an eliminated opaque container or a `ContainerPrim`
radix node enum (forbidden in non-bound patterns, non-empty constructors, and hint types). -/
def isOpaqueEnumName (specs : List OpaqueContainerSpec) (nm : String) : Bool :=
  specs.any (fun s => nm == s.enumName || nm == qualified s.enumName) ||
  nm == "ContainerPrim::RadixNode" ||
  nm == "ContainerPrim::Idx16Node" ||
  nm.toList.head? == some '$'

mutual

/-- True iff `ty` is pointer-free and mentions no eliminated opaque container enum
(permits `.field`, `.tuple`, `.array`, and non-opaque `.named` enums/structs such as
`@[circuit_guess]` unboxed hint structs). -/
def tyOpaqueSafeForHint (specs : List OpaqueContainerSpec) : Lower.Ty → Bool
  | .field => true
  | .tuple ts => tyOpaqueSafeForHintList specs ts
  | .array t _ => tyOpaqueSafeForHint specs t
  | .named nm args => !isOpaqueEnumName specs nm && tyOpaqueSafeForHintList specs args
  | .ptr _ | .param _ => false

def tyOpaqueSafeForHintList (specs : List OpaqueContainerSpec) : List Lower.Ty → Bool
  | [] => true
  | t :: ts => tyOpaqueSafeForHint specs t && tyOpaqueSafeForHintList specs ts

end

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

/-- True iff pattern `p` can never match an unboxed opaque container enum value
(`s.targetCoreTy = .enum s.targetCoreEnum` or `.enum (qualified s.enumName)`),
i.e. `p` is a literal, tuple, array, or non-opaque constructor pattern (never `.wildcard` or `.bind`). -/
def patRejectsOpaqueVal (specs : List OpaqueContainerSpec) : Pat → Bool
  | .literal _ => true
  | .tuple ps | .array ps => patOpaqueSafeList specs ps
  | .construct ty _ ps =>
    (match ty with
     | .named nm _ => !isOpaqueEnumName specs nm
     | _ => false) && patOpaqueSafeList specs ps
  | _ => false

mutual

/-- Fail-closed expression safety predicate for opaque container type elimination (`S5-12`):
permits arbitrary pointer passing/struct storage and `.store (.construct s.enumName (some []) s.emptyCtor [])`,
while rejecting:
- any non-empty construction or pattern-match of an eliminated opaque container enum,
- any `.builtin .ptrEq` (whose heap-level pointer equality is not preserved by representation change),
- any unguarded `.load` (only permitting `.load e` when immediately destructured by non-opaque
  constructor/literal/tuple patterns via `match (.load e) { ... }` or `let x = .load e; match x { ... }`,
  so no opaque container pointer can ever be dereferenced into an unboxed value or passed to `.assertEq`). -/
def exprOpaqueSafe (specs : List OpaqueContainerSpec) : Expr → Bool
  | .store (.construct nm targs ctor xs) =>
    match specs.find? (·.enumName == nm) with
    | some s => targs == some [] && ctor == s.emptyCtor && xs.isEmpty
    | none => !isOpaqueEnumName specs nm && exprOpaqueSafeList specs xs
  | .construct nm _ _ xs =>
    !isOpaqueEnumName specs nm && exprOpaqueSafeList specs xs
  | .matchValue (.load e) arms =>
    exprOpaqueSafe specs e && exprOpaqueSafeLoadArms specs arms
  | .letValue (.bind x) (.load e) (.matchValue (.var y) arms) =>
    x == y && exprOpaqueSafe specs e && exprOpaqueSafeLoadArms specs arms
  | .load _ => false
  | .store e | .neg e | .repeat e _ | .index e _ | .slice e _ _
  | .project e _ => exprOpaqueSafe specs e
  | .hint t e _ => tyOpaqueSafeForHint specs t && exprOpaqueSafe specs e
  | .binary _ l r => exprOpaqueSafe specs l && exprOpaqueSafe specs r
  | .builtin op xs =>
    match op with
    | .ptrEq => false
    | .ascribe _ | .debug _ | .assertEq _ => exprOpaqueSafeList specs xs
  | .tuple xs | .array xs | .call _ _ xs => exprOpaqueSafeList specs xs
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

def exprOpaqueSafeLoadArms (specs : List OpaqueContainerSpec) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    patRejectsOpaqueVal specs p && exprOpaqueSafe specs b && exprOpaqueSafeLoadArms specs rest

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

/-- Deduplicate opaque container specs by `targetCoreEnum` (preserving first occurrence),
guaranteeing `((dedupTargetCoreEnums specs).map (·.targetCoreEnum)).Nodup` by construction (`S5-12`). -/
def dedupTargetCoreEnums (specs : List OpaqueContainerSpec) : List OpaqueContainerSpec :=
  let rec go (seen : List String) : List OpaqueContainerSpec → List OpaqueContainerSpec
    | [] => []
    | s :: rest =>
      if seen.contains s.targetCoreEnum then go seen rest
      else s :: go (s.targetCoreEnum :: seen) rest
  go [] specs

theorem dedupTargetCoreEnums_nodup (specs : List OpaqueContainerSpec) :
    ((dedupTargetCoreEnums specs).map (·.targetCoreEnum)).Nodup := by
  have hgo : ∀ (seen : List String) (xs : List OpaqueContainerSpec),
      (∀ t ∈ (dedupTargetCoreEnums.go seen xs).map (·.targetCoreEnum), t ∉ seen) ∧
      ((dedupTargetCoreEnums.go seen xs).map (·.targetCoreEnum)).Nodup := by
    intro seen xs
    induction xs generalizing seen with
    | nil => simp [dedupTargetCoreEnums.go]
    | cons s rest ih =>
      unfold dedupTargetCoreEnums.go
      cases hmem : seen.contains s.targetCoreEnum with
      | true =>
        simp only [↓reduceIte]
        exact ih seen
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
        have ⟨hNotSeen, hNd⟩ := ih (s.targetCoreEnum :: seen)
        have hsNotIn : s.targetCoreEnum ∉ seen := by
          intro h
          have : seen.contains s.targetCoreEnum = true := by simp [h]
          rw [this] at hmem
          cases hmem
        refine ⟨?_, ?_, hNd⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact hsNotIn
          · exact fun h => hNotSeen t htl (List.mem_cons_of_mem _ h)
        · intro h
          exact hNotSeen s.targetCoreEnum h List.mem_cons_self
  exact (hgo [] specs).2

/-- Fixed-point preview filter for opaque container elimination (`S5-12`):
iterates reachability-based `canElimOpaqueContainer` filtering and `targetCoreEnum` deduplication
until the candidate set stabilizes, preventing dropping one spec from invalidating another spec
and guaranteeing `targetCoreEnum` uniqueness by construction. -/
def filterGoodOpaqueSpecs (active : List ContainerPrimBinding) (inlineOps : Bool)
    (prog : Aiur.Generic.Program Nat) (effectiveRoots : List String)
    (specs : List OpaqueContainerSpec) : List OpaqueContainerSpec :=
  let boundNames := active.map (·.fnName)
  let rec loop : Nat → List OpaqueContainerSpec → List OpaqueContainerSpec
    | 0, _ => []
    | _ + 1, [] => []
    | fuel + 1, cur =>
      let previewProg := rewriteContainerTypesProgram cur prog
      let previewFns := previewProg.functions.map fun f =>
        lowerContainerPrimFn active inlineOps f previewProg.enums
      let reachNames := (pruneUnreachable effectiveRoots previewFns).map (·.name)
      let reachOrigFns := prog.functions.filter fun f => reachNames.contains f.name
      let next := dedupTargetCoreEnums (cur.filter fun s =>
        canElimOpaqueContainer s prog reachOrigFns boundNames effectiveRoots)
      if next.length == cur.length then next
      else loop fuel next
  loop (specs.length + 1) specs

theorem filterGoodOpaqueSpecs_target_nodup (active : List ContainerPrimBinding) (inlineOps : Bool)
    (prog : Aiur.Generic.Program Nat) (effectiveRoots : List String)
    (specs : List OpaqueContainerSpec) :
    ((filterGoodOpaqueSpecs active inlineOps prog effectiveRoots specs).map (·.targetCoreEnum)).Nodup := by
  unfold filterGoodOpaqueSpecs
  dsimp only
  have hloop : ∀ (fuel : Nat) (cur : List OpaqueContainerSpec),
      ((filterGoodOpaqueSpecs.loop active inlineOps prog effectiveRoots
          (active.map (·.fnName)) fuel cur).map (·.targetCoreEnum)).Nodup := by
    intro fuel
    induction fuel with
    | zero => intro _; simp [filterGoodOpaqueSpecs.loop]
    | succ fuel ih =>
      intro cur
      cases cur with
      | nil => simp [filterGoodOpaqueSpecs.loop]
      | cons s rest =>
        unfold filterGoodOpaqueSpecs.loop
        dsimp only
        split
        · exact dedupTargetCoreEnums_nodup _
        · exact ih _
  exact hloop (specs.length + 1) specs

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
      else filterGoodOpaqueSpecs active cfg'.inlineOps lp.program effectiveRoots candSpecs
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
  split at h
  · injection h with h; subst h; exact hraw
  · cases ho : findOptionEnumDesc enums ty with
    | none => simp [ho] at h
    | some od =>
      simp only [ho] at h
      split at h
      · injection h with h; subst h
        cases od.boxed <;> simp [matchE, vE, isPlainExpr, isPlainArms, isPlainList, hraw]
      · cases h

private theorem wrapIdx16GetResult_plain {enums : List Aiur.Generic.EnumDecl}
    {valTy ty : Lower.Ty} {raw out : Expr} (hraw : isPlainExpr raw = true)
    (h : wrapIdx16GetResult enums valTy ty raw = some out) :
    isPlainExpr out = true := by
  unfold wrapIdx16GetResult at h
  cases ho : wrapOptionResult enums valTy ty raw with
  | some e =>
    rw [ho] at h; dsimp only at h; injection h with h; subst h
    exact wrapOptionResult_plain hraw ho
  | none =>
    rw [ho] at h; dsimp only at h
    split at h
    · split at h
      · injection h with h; subst h
        simp [matchE, vE, litE, isPlainExpr, isPlainArms, hraw]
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

/-! ## Section 6b: Whole-Program Backward Simulation for Opaque Container Type Elimination -/

section OpaqueContainerBackward

private theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  simp only [qualified, moduleName] at h
  have hlist := congrArg String.toList h
  simp only [String.toList_append] at hlist
  exact String.toList_inj.mp (List.append_cancel_left hlist)

private theorem find?_specs_qualified :
    ∀ {specs : List OpaqueContainerSpec} {s : OpaqueContainerSpec},
      (specs.map (·.enumName)).Nodup → s ∈ specs →
      specs.find? (fun s' => qualified s'.enumName == qualified s.enumName) = some s
  | [], _, _, hmem => nomatch hmem
  | s0 :: rest, s, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · have hne : (qualified s0.enumName == qualified s.enumName) = false := by
        apply beq_false_of_ne
        intro heq
        exact hnd.1 ⟨s, hrest, (qualified_inj heq).symm⟩
      simp only [List.find?_cons, hne]
      exact find?_specs_qualified hnd.2 hrest

private theorem find?_specs_none_of_ne :
    ∀ {specs : List OpaqueContainerSpec} {en : String},
      (∀ s ∈ specs, en ≠ qualified s.enumName) →
      specs.find? (fun s' => qualified s'.enumName == en) = none
  | [], _, _ => rfl
  | s0 :: rest, en, hne => by
    have h0 : (qualified s0.enumName == en) = false :=
      beq_false_of_ne (fun h => hne s0 List.mem_cons_self h.symm)
    simp only [List.find?_cons, h0]
    exact find?_specs_none_of_ne (fun s hs => hne s (List.mem_cons_of_mem _ hs))

private theorem rewriteOpaqueCoreTyList_eq_map (specs : List OpaqueContainerSpec) :
    ∀ (ts : List Aiur.Ty), rewriteOpaqueCoreTyList specs ts = ts.map (rewriteOpaqueCoreTy specs)
  | [] => rfl
  | t :: ts => by
    simp only [rewriteOpaqueCoreTyList, List.map_cons, rewriteOpaqueCoreTyList_eq_map specs ts]

private theorem list_forall2_iff_getElem {α β : Type*} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys ↔
      ∃ (hlen : xs.length = ys.length), ∀ (i : Nat) (hi : i < xs.length), P xs[i] (ys[i]'(hlen ▸ hi))
  | [], [] => ⟨fun _ => ⟨rfl, fun _ hi => nomatch hi⟩, fun _ => .nil⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), fun ⟨hl, _⟩ => by simp at hl⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), fun ⟨hl, _⟩ => by simp at hl⟩
  | x :: xs, y :: ys => by
    constructor
    · intro h
      cases h with
      | cons hxy htl =>
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp htl
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact hxy
        | succ i' => exact hall i' (by simpa using hi)
    · rintro ⟨hlen, hall⟩
      have hlen' : xs.length = ys.length := by simpa using hlen
      exact .cons (hall 0 (by simp))
        (list_forall2_iff_getElem.mpr ⟨hlen', fun i hi => hall (i + 1) (by simpa using hi)⟩)

private theorem qualifyName_head_ne_dollar {nm : String} (h : nm.toList.head? ≠ some '$') :
    (qualifyName nm).toList.head? ≠ some '$' := by
  unfold qualifyName
  split
  · exact h
  · simp [qualified, moduleName, String.toList_append]

theorem constructorName_not_opaque {specs : List OpaqueContainerSpec}
    {nm : String} {targs : List Lower.Ty}
    (hSafe : isOpaqueEnumName specs nm = false) :
    ∀ s ∈ specs,
      constructorName [] (qualifyTy (.named nm targs)) ≠ qualified s.enumName ∧
      constructorName [] (qualifyTy (.named nm targs)) ≠ s.targetCoreEnum := by
  simp only [isOpaqueEnumName, Bool.or_eq_false_iff, List.any_eq_false,
    beq_eq_false_iff_ne] at hSafe
  obtain ⟨⟨⟨hNotSpec, hNotRad⟩, hNotIdx⟩, hNotDol⟩ := hSafe
  have hqHead := qualifyName_head_ne_dollar hNotDol
  have hCtor : constructorName [] (qualifyTy (.named nm targs)) =
      (Instance.mk (qualifyName nm) (targs.map qualifyTy)).symbol := by
    simp [constructorName, qualifyTy, Generic.Ty.toCore]
  have hOfSym : Instance.ofSymbol (constructorName [] (qualifyTy (.named nm targs))) =
      .ok ⟨qualifyName nm, targs.map qualifyTy⟩ := by
    rw [hCtor]
    exact Instance.ofSymbol_symbol ⟨qualifyName nm, targs.map qualifyTy⟩ (fun _ => hqHead)
  intro s hs
  have hSpec : nm ≠ s.enumName ∧ nm ≠ qualified s.enumName := by
    have h := hNotSpec s hs
    simpa [Bool.or_eq_true, beq_iff_eq] using h
  constructor
  · intro heq
    have hOfOrig : Instance.ofSymbol (qualified s.enumName) = .ok ⟨qualified s.enumName, []⟩ := by
      have hsym : (Instance.mk (qualified s.enumName) []).symbol = qualified s.enumName := by
        simp [Instance.symbol]
      rw [← hsym]
      exact Instance.ofSymbol_symbol ⟨qualified s.enumName, []⟩ (fun _ => by
        simp [qualified, moduleName, String.toList_append])
    have hEqInst := congrArg Instance.ofSymbol heq
    rw [hOfSym, hOfOrig, Except.ok.injEq] at hEqInst
    have hNmEq : qualifyName nm = qualified s.enumName := congrArg Instance.name hEqInst
    unfold qualifyName at hNmEq
    split at hNmEq
    · exact hSpec.2 hNmEq
    · exact hSpec.1 (qualified_inj hNmEq)
  · intro heq
    have hOfTgt : Instance.ofSymbol s.targetCoreEnum =
        .ok ⟨match s.kind with
             | .radixMap => "ContainerPrim::RadixNode"
             | .idx16Table => "ContainerPrim::Idx16Node",
             [qualifyTy s.valTy]⟩ := by
      cases hk : s.kind <;>
        simp only [OpaqueContainerSpec.targetCoreEnum, hk, radixNodeEnum, idx16NodeEnum]
      · exact Instance.ofSymbol_symbol_of_ne_nil _ (by simp)
      · exact Instance.ofSymbol_symbol_of_ne_nil _ (by simp)
    have hEqInst := congrArg Instance.ofSymbol heq
    rw [hOfSym, hOfTgt, Except.ok.injEq] at hEqInst
    have hNmEq : qualifyName nm = match s.kind with
        | .radixMap => "ContainerPrim::RadixNode"
        | .idx16Table => "ContainerPrim::Idx16Node" := congrArg Instance.name hEqInst
    unfold qualifyName at hNmEq
    split at hNmEq
    · cases hk : s.kind
      · rw [hk] at hNmEq; exact hNotRad hNmEq
      · rw [hk] at hNmEq; exact hNotIdx hNmEq
    · cases hk : s.kind <;> rw [hk] at hNmEq <;>
        (have hch := congrArg (fun x => x.toList.head?) hNmEq;
         simp [qualified, moduleName, String.toList_append] at hch)

private theorem rewriteOpaqueExpr_store_of_not_empty {specs : List OpaqueContainerSpec}
    {e : Expr}
    (hne : ∀ nm targs ctor xs s, e = .construct nm targs ctor xs →
      specs.find? (·.enumName == nm) = some s → False) :
    rewriteOpaqueExpr specs (.store e) = .store (rewriteOpaqueExpr specs e) ∧
    exprOpaqueSafe specs (.store e) = exprOpaqueSafe specs e := by
  cases e with
  | construct nm targs ctor xs =>
    simp only [rewriteOpaqueExpr, exprOpaqueSafe]
    cases hf : specs.find? (·.enumName == nm) with
    | some s => exact False.elim (hne nm targs ctor xs s rfl hf)
    | none => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

variable {F : Type}

/-- Structural value-simulation relation between an opaque-container-eliminated world `hOpt`
(where each `s ∈ specs` is represented by `&ContainerPrim::{RadixNode,Idx16Node}<V>`) and
the original world `hOrig` (where each `s ∈ specs` is represented by `&Prog::<s.enumName>`). -/
inductive OpaqueValRel (specs : List OpaqueContainerSpec)
    (rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop)
    (hOpt hOrig : Heap F) : SourceValue F → SourceValue F → Prop where
  | field (x : F) :
      OpaqueValRel specs rel hOpt hOrig (.field x) (.field x)
  | tuple {vsOpt vsOrig : List (SourceValue F)}
      (hlen : vsOpt.length = vsOrig.length)
      (hvs : ∀ (i : Nat) (hi : i < vsOpt.length),
        OpaqueValRel specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi))) :
      OpaqueValRel specs rel hOpt hOrig (.tuple vsOpt) (.tuple vsOrig)
  | construct {en ctor : String} {vsOpt vsOrig : List (SourceValue F)}
      (hNotOrig : ∀ s ∈ specs, en ≠ qualified s.enumName)
      (hNotTgt : ∀ s ∈ specs, en ≠ s.targetCoreEnum)
      (hlen : vsOpt.length = vsOrig.length)
      (hvs : ∀ (i : Nat) (hi : i < vsOpt.length),
        OpaqueValRel specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi))) :
      OpaqueValRel specs rel hOpt hOrig (.construct en ctor vsOpt) (.construct en ctor vsOrig)
  | ptr {tyOpt tyOrig : Aiur.Ty} {aOpt aOrig : Nat} {vOpt vOrig : SourceValue F}
      (hty : tyOpt = rewriteOpaqueCoreTy specs tyOrig)
      (hOptAt : hOpt[aOpt]? = some vOpt)
      (hOrigAt : hOrig[aOrig]? = some vOrig)
      (hOptTy : vOpt.type = tyOpt)
      (hOrigTy : vOrig.type = tyOrig)
      (hval : OpaqueValRel specs rel hOpt hOrig vOpt vOrig) :
      OpaqueValRel specs rel hOpt hOrig (.ptr tyOpt aOpt) (.ptr tyOrig aOrig)
  | opaquePtr (s : OpaqueContainerSpec) (hs : s ∈ specs) {aOpt aOrig : Nat}
      {vOpt vOrig : SourceValue F}
      (hOptAt : hOpt[aOpt]? = some vOpt)
      (hOrigAt : hOrig[aOrig]? = some vOrig)
      (hOptTy : vOpt.type = s.targetCoreTy)
      (hOrigTy : vOrig.type = .enum (qualified s.enumName))
      (hrel : rel s hs hOpt hOrig (.ptr s.targetCoreTy aOpt)
        (.ptr (.enum (qualified s.enumName)) aOrig)) :
      OpaqueValRel specs rel hOpt hOrig (.ptr s.targetCoreTy aOpt)
        (.ptr (.enum (qualified s.enumName)) aOrig)
  | opaqueVal (s : OpaqueContainerSpec) (hs : s ∈ specs) {aOpt aOrig : Nat}
      {vOpt vOrig : SourceValue F}
      (hOptAt : hOpt[aOpt]? = some vOpt)
      (hOrigAt : hOrig[aOrig]? = some vOrig)
      (hOptTy : vOpt.type = s.targetCoreTy)
      (hOrigTy : vOrig.type = .enum (qualified s.enumName))
      (hrel : rel s hs hOpt hOrig (.ptr s.targetCoreTy aOpt)
        (.ptr (.enum (qualified s.enumName)) aOrig)) :
      OpaqueValRel specs rel hOpt hOrig vOpt vOrig

/-- Pointwise environment simulation under `OpaqueValRel`. -/
def EnvOpaqueRel (specs : List OpaqueContainerSpec)
    (rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop)
    (hOpt hOrig : Heap F) (locOpt locOrig : Environment F Nat) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ OpaqueValRel specs rel hOpt hOrig p.2 q.2) locOpt locOrig

theorem OpaqueValRel.mono {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hRelMono : ∀ s hs h1 h1' h2 h2' v1 v2,
      Heap.Extends h1 h1' → Heap.Extends h2 h2' →
      rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2)
    {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {vOpt vOrig : SourceValue F}
    (hr : OpaqueValRel specs rel hOpt hOrig vOpt vOrig) :
    OpaqueValRel specs rel hOpt' hOrig' vOpt vOrig := by
  induction hr with
  | field x => exact .field x
  | tuple hlen _ ih => exact .tuple hlen (fun i hi => ih i hi)
  | construct hno hnt hlen _ ih => exact .construct hno hnt hlen (fun i hi => ih i hi)
  | ptr hty h1 h2 ht1 ht2 _ ih =>
    exact .ptr hty (extOpt.getElem?_eq h1) (extOrig.getElem?_eq h2) ht1 ht2 ih
  | opaquePtr s hs h1 h2 ht1 ht2 hrel =>
    exact .opaquePtr s hs (extOpt.getElem?_eq h1) (extOrig.getElem?_eq h2) ht1 ht2
      (hRelMono s hs _ _ _ _ _ _ extOpt extOrig hrel)
  | opaqueVal s hs h1 h2 ht1 ht2 hrel =>
    exact .opaqueVal s hs (extOpt.getElem?_eq h1) (extOrig.getElem?_eq h2) ht1 ht2
      (hRelMono s hs _ _ _ _ _ _ extOpt extOrig hrel)

theorem OpaqueValRel.type_eq {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hNodup : (specs.map (·.enumName)).Nodup)
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : OpaqueValRel specs rel hOpt hOrig vOpt vOrig) :
    vOpt.type = rewriteOpaqueCoreTy specs vOrig.type := by
  induction hr with
  | field _ => simp only [Value.type, rewriteOpaqueCoreTy]
  | tuple hlen _ ih =>
    simp only [Value.type, rewriteOpaqueCoreTy, rewriteOpaqueCoreTyList_eq_map]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp only [List.getElem_map]
    exact ih i (by simpa using hi)
  | construct hno _ _ _ _ =>
    simp only [Value.type, rewriteOpaqueCoreTy, find?_specs_none_of_ne hno]
  | ptr hty _ _ _ _ _ =>
    simp only [Value.type, rewriteOpaqueCoreTy, hty]
  | opaquePtr s hs _ _ _ _ _ =>
    simp only [Value.type, rewriteOpaqueCoreTy, find?_specs_qualified hNodup hs]
  | opaqueVal s hs _ _ ht1 ht2 _ =>
    rw [ht1, ht2]
    simp only [rewriteOpaqueCoreTy, find?_specs_qualified hNodup hs]

private theorem OpaqueValRel.field_inv {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {x : F} {vOrig : SourceValue F}
    (hr : OpaqueValRel specs rel hOpt hOrig (.field x) vOrig) :
    vOrig = .field x := by
  cases hr with
  | field => rfl
  | opaqueVal _ _ _ _ ht1 _ _ =>
    simp only [Value.type, OpaqueContainerSpec.targetCoreTy] at ht1
    cases ht1

private theorem OpaqueValRel.field_inv_right {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {vOpt : SourceValue F} {x : F}
    (hr : OpaqueValRel specs rel hOpt hOrig vOpt (.field x)) :
    vOpt = .field x := by
  cases hr with
  | field => rfl
  | opaqueVal _ _ _ _ _ ht2 _ =>
    simp only [Value.type] at ht2
    cases ht2

private theorem OpaqueValRel.tuple_inv {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {vsOpt : List (SourceValue F)} {vOrig : SourceValue F}
    (hr : OpaqueValRel specs rel hOpt hOrig (.tuple vsOpt) vOrig) :
    ∃ vsOrig, vOrig = .tuple vsOrig ∧ ∃ (hlen : vsOpt.length = vsOrig.length),
      ∀ i (hi : i < vsOpt.length),
        OpaqueValRel specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi)) := by
  cases hr with
  | tuple hlen hvs => exact ⟨_, rfl, hlen, hvs⟩
  | opaqueVal _ _ _ _ ht1 _ _ =>
    simp only [Value.type, OpaqueContainerSpec.targetCoreTy] at ht1
    cases ht1

private theorem OpaqueValRel.tuple_inv_right {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {vOpt : SourceValue F} {vsOrig : List (SourceValue F)}
    (hr : OpaqueValRel specs rel hOpt hOrig vOpt (.tuple vsOrig)) :
    ∃ vsOpt, vOpt = .tuple vsOpt := by
  cases hr with
  | tuple => exact ⟨_, rfl⟩
  | opaqueVal _ _ _ _ _ ht2 _ =>
    simp only [Value.type] at ht2
    cases ht2

private theorem envOpaqueRel_mono {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hRelMono : ∀ s hs h1 h1' h2 h2' v1 v2,
      Heap.Extends h1 h1' → Heap.Extends h2 h2' →
      rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2)
    {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {locOpt locOrig : Environment F Nat}
    (he : EnvOpaqueRel specs rel hOpt hOrig locOpt locOrig) :
    EnvOpaqueRel specs rel hOpt' hOrig' locOpt locOrig :=
  he.imp fun _ _ ⟨hnm, hval⟩ => ⟨hnm, hval.mono hRelMono extOpt extOrig⟩

private theorem envOpaqueRel_find? {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} {locOpt locOrig : Environment F Nat}
    (he : EnvOpaqueRel specs rel hOpt hOrig locOpt locOrig)
    {name : String} {vOpt : SourceValue F}
    (hf : locOpt.find? (·.1 == name) = some (name, vOpt)) :
    ∃ vOrig, locOrig.find? (·.1 == name) = some (name, vOrig) ∧
      OpaqueValRel specs rel hOpt hOrig vOpt vOrig := by
  induction he with
  | nil => simp at hf
  | @cons a b l1 l2 hab _ ih =>
    obtain ⟨hnm, hval⟩ := hab
    simp only [List.find?_cons] at hf ⊢
    rw [← hnm]
    cases hbeq : (a.1 == name)
    · rw [hbeq] at hf; exact ih hf
    · rw [hbeq] at hf
      injection hf with hEq
      have h1 : a.1 = name := congrArg Prod.fst hEq
      have h2 : a.2 = vOpt := congrArg Prod.snd hEq
      subst h1; subst h2
      refine ⟨b.2, ?_, hval⟩
      cases b; simp at hnm ⊢; exact hnm.symm

private theorem envOpaqueRel_zip {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F} :
    ∀ {ns : List String} {vsOpt vsOrig : List (SourceValue F)},
      List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) vsOpt vsOrig →
      EnvOpaqueRel specs rel hOpt hOrig (ns.zip vsOpt) (ns.zip vsOrig)
  | [], _, _, _ => .nil
  | _ :: _, [], [], .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hhd htl =>
    .cons ⟨rfl, hhd⟩ (envOpaqueRel_zip htl)

private theorem envOpaqueRel_append {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {hOpt hOrig : Heap F}
    {a1 b1 a2 b2 : Environment F Nat}
    (h1 : EnvOpaqueRel specs rel hOpt hOrig a1 b1)
    (h2 : EnvOpaqueRel specs rel hOpt hOrig a2 b2) :
    EnvOpaqueRel specs rel hOpt hOrig (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hhd _ ih => exact .cons hhd ih

private theorem matchListWith_map_left {α β : Type*}
    (f : β → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (g : α → β) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith f (l.map g) vs = matchListWith (fun a => f (g a)) l vs
  | [], vs => by cases vs <;> rfl
  | _ :: tl, vs => by
    cases vs with
    | nil => rfl
    | cons _ vs => simp only [List.map_cons, matchListWith, matchListWith_map_left f g tl vs]

private theorem matchListWith_attach {α : Type*}
    (f : α → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith (fun p val => f p.val val) l.attach vs = matchListWith f l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.attach_cons, matchListWith, bind, Except.bind]
    cases f a v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        rw [matchListWith_map_left, matchListWith_attach f tl vt]

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem map_qualifyPatF (ps : List Pat) :
    (ps.map qualifyPat).map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) =
      ps.map (qualifyPatF F) := by
  simp [qualifyPatF, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyExprF_store (e : Expr) :
    qualifyExprF F (.store e) = .store (qualifyExprF F e) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_literal (n : Nat) :
    qualifyExprF F (.literal n) = .literal (n : F) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_var (x : String) :
    qualifyExprF F (.var x) = .var x := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_neg (e : Expr) :
    qualifyExprF F (.neg e) = .neg (qualifyExprF F e) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_binary (op : Aiur.BinOp) (l r : Expr) :
    qualifyExprF F (.binary op l r) = .binary op (qualifyExprF F l) (qualifyExprF F r) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_tuple (xs : List Expr) :
    qualifyExprF F (.tuple xs) = .tuple (xs.map (qualifyExprF F)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF]

omit [DecidableEq F] in
private theorem qualifyExprF_array (xs : List Expr) :
    qualifyExprF F (.array xs) = .array (xs.map (qualifyExprF F)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF]

omit [DecidableEq F] in
private theorem qualifyExprF_repeat (e : Expr) (n : Nat) :
    qualifyExprF F (.repeat e n) = .repeat (qualifyExprF F e) n := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_index (e : Expr) (i : Nat) :
    qualifyExprF F (.index e i) = .index (qualifyExprF F e) i := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_project (e : Expr) (i : Nat) :
    qualifyExprF F (.project e i) = .project (qualifyExprF F e) i := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_slice (e : Expr) (a : Nat) (b : Option Nat) :
    qualifyExprF F (.slice e a b) = .slice (qualifyExprF F e) a b := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_construct (nm : String) (targs : Option (List Lower.Ty))
    (ctor : String) (xs : List Expr) :
    qualifyExprF F (.construct nm targs ctor xs) =
      .construct (qualifyName nm) (targs.map (List.map qualifyTy)) ctor (xs.map (qualifyExprF F)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF]

omit [DecidableEq F] in
private theorem qualifyExprF_load (e : Expr) :
    qualifyExprF F (.load e) = .load (qualifyExprF F e) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_hint (t : Lower.Ty) (e : Expr) (ch : String) :
    qualifyExprF F (.hint t e ch) = .hint (qualifyTy t) (qualifyExprF F e) ch := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_builtin (op : Aiur.Generic.Builtin) (xs : List Expr) :
    qualifyExprF F (.builtin op xs) = .builtin op (xs.map (qualifyExprF F)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF]

omit [DecidableEq F] in
private theorem qualifyExprF_letValue (p : Pat) (val body : Expr) :
    qualifyExprF F (.letValue p val body) =
      .letValue (qualifyPatF F p) (qualifyExprF F val) (qualifyExprF F body) := by
  simp only [qualifyExprF, qualifyPatF, qualifyExpr, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_matchValue (scrut : Expr) (arms : List (Pat × Expr)) :
    qualifyExprF F (.matchValue scrut arms) =
      .matchValue (qualifyExprF F scrut)
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF]

omit [DecidableEq F] in
private theorem qualifyExprF_call (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) :
    qualifyExprF F (.call nm targs xs) =
      .call (qualifyName nm) (targs.map (List.map qualifyTy)) (xs.map (qualifyExprF F)) := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF]

mutual

private theorem matchPattern_opaque_backward {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {wOpt wOrig : World F} {hOpt hOrig : Heap F}
    (p : Pat) (hsafe : patOpaqueSafe specs p = true)
    {vOpt vOrig : SourceValue F}
    (hrel : OpaqueValRel specs rel hOpt hOrig vOpt vOrig)
    {optOpt : Option (Environment F Nat)}
    (hm : wOpt.matchPattern [] hOpt (qualifyPatF F p) vOpt = .ok optOpt) :
    match optOpt with
    | none => wOrig.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok none
    | some bsOpt =>
      ∃ bsOrig, wOrig.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok (some bsOrig) ∧
        EnvOpaqueRel specs rel hOpt hOrig bsOpt bsOrig := by
  cases p with
  | wildcard =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    subst hm; exact ⟨[], rfl, .nil⟩
  | bind x =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    subst hm; exact ⟨[(x, vOrig)], rfl, .cons ⟨rfl, hrel⟩ .nil⟩
  | literal n =>
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
    cases vOpt with
    | field x =>
      obtain rfl := hrel.field_inv
      simp only [Aiur.Pattern.bindings] at hm ⊢
      by_cases heq : (n : F) = x
      · simp only [heq, ↓reduceIte] at hm ⊢
        subst hm
        exact ⟨[], rfl, .nil⟩
      · simp only [heq, ↓reduceIte] at hm ⊢
        subst hm
        exact trivial
    | tuple _ | ptr _ _ | construct _ _ _ =>
      have hOrigNonField : ∀ y : F, vOrig ≠ .field y := fun y heq => by
        subst heq; have := hrel.field_inv_right; cases this
      simp only [Aiur.Pattern.bindings] at hm
      subst hm
      cases vOrig with
      | field y => exact absurd rfl (hOrigNonField y)
      | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings]
  | tuple ps =>
    simp only [patOpaqueSafe] at hsafe
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, map_qualifyPatF] at hm ⊢
    cases vOpt with
    | tuple vsOpt =>
      obtain ⟨vsOrig, rfl, hlen, hvs⟩ := hrel.tuple_inv
      simp only [World.matchPattern, matchPatternWith] at hm ⊢
      cases hne : ((ps.map (qualifyPatF F)).length != vsOpt.length) with
      | true =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig.length) = true := by
          simpa [hlen] using hne
        simp only [hne, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        simp only [hne', ↓reduceIte, pure, Except.pure]
      | false =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig.length) = false := by
          simpa [hlen] using hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
        simp only [hne', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach (f := matchPatternWith wOpt.constant wOpt.constDepth [] hOpt),
          matchListWith_map_left] at hm
        rw [matchListWith_attach (f := matchPatternWith wOrig.constant wOrig.constDepth [] hOrig),
          matchListWith_map_left]
        have hres := matchList_opaque_backward (wOrig := wOrig) ps hsafe hlen hvs hm
        cases optOpt <;> exact hres
    | field _ | ptr _ _ | construct _ _ _ =>
      have hOrigNonTup : ∀ ys, vOrig ≠ .tuple ys := fun ys heq => by
        subst heq; obtain ⟨_, h⟩ := hrel.tuple_inv_right; cases h
      simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
      subst hm
      cases vOrig with
      | tuple ys => exact absurd rfl (hOrigNonTup ys)
      | field _ | ptr _ _ | construct _ _ _ =>
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
  | array ps =>
    simp only [patOpaqueSafe] at hsafe
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, map_qualifyPatF] at hm ⊢
    cases vOpt with
    | tuple vsOpt =>
      obtain ⟨vsOrig, rfl, hlen, hvs⟩ := hrel.tuple_inv
      simp only [World.matchPattern, matchPatternWith] at hm ⊢
      cases hne : ((ps.map (qualifyPatF F)).length != vsOpt.length) with
      | true =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig.length) = true := by
          simpa [hlen] using hne
        simp only [hne, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        simp only [hne', ↓reduceIte, pure, Except.pure]
      | false =>
        have hne' : ((ps.map (qualifyPatF F)).length != vsOrig.length) = false := by
          simpa [hlen] using hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
        simp only [hne', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach (f := matchPatternWith wOpt.constant wOpt.constDepth [] hOpt),
          matchListWith_map_left] at hm
        rw [matchListWith_attach (f := matchPatternWith wOrig.constant wOrig.constDepth [] hOrig),
          matchListWith_map_left]
        have hres := matchList_opaque_backward (wOrig := wOrig) ps hsafe hlen hvs hm
        cases optOpt <;> exact hres
    | field _ | ptr _ _ | construct _ _ _ =>
      have hOrigNonTup : ∀ ys, vOrig ≠ .tuple ys := fun ys heq => by
        subst heq; obtain ⟨_, h⟩ := hrel.tuple_inv_right; cases h
      simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
      subst hm
      cases vOrig with
      | tuple ys => exact absurd rfl (hOrigNonTup ys)
      | field _ | ptr _ _ | construct _ _ _ =>
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
  | construct ty ctor ps =>
    simp only [patOpaqueSafe, Bool.and_eq_true] at hsafe
    rcases hsafe with ⟨hTySafe, hPsSafe⟩
    cases ty with
    | field | tuple _ | array _ _ | ptr _ | param _ => simp at hTySafe
    | named nm targs =>
      simp only [Bool.not_eq_true'] at hTySafe
      have hNotOp := constructorName_not_opaque (specs := specs) (targs := targs) hTySafe
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, map_qualifyPatF] at hm ⊢
      cases hrel with
      | field _ | tuple _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
      | opaqueVal s hs _ _ ht1 ht2 _ =>
        have hOptNone : optOpt = none := by
          cases vOpt with
          | field _ | tuple _ | ptr _ _ =>
            simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
            exact hm.symm
          | construct en' _ _ =>
            simp only [Value.type, OpaqueContainerSpec.targetCoreTy, Aiur.Ty.enum.injEq] at ht1
            have hne : (en' != constructorName [] (qualifyTy (.named nm targs))) = true := by
              rw [ht1]; exact bne_iff_ne.mpr (hNotOp s hs).2.symm
            simp only [World.matchPattern, matchPatternWith, hne, Bool.true_or, ↓reduceIte,
              pure, Except.pure, Except.ok.injEq] at hm
            exact hm.symm
        subst hOptNone
        cases vOrig with
        | field _ | tuple _ | ptr _ _ =>
          simp only [World.matchPattern, matchPatternWith, pure, Except.pure]
        | construct en'' _ _ =>
          simp only [Value.type, Aiur.Ty.enum.injEq] at ht2
          have hne : (en'' != constructorName [] (qualifyTy (.named nm targs))) = true := by
            rw [ht2]; exact bne_iff_ne.mpr (hNotOp s hs).1.symm
          simp only [World.matchPattern, matchPatternWith, hne, Bool.true_or, ↓reduceIte,
            pure, Except.pure]
      | @construct en1 ctor1 vsOpt1 vsOrig1 _ _ hlen hvs =>
        simp only [World.matchPattern, matchPatternWith] at hm ⊢
        cases hcond :
            (en1 != constructorName [] (qualifyTy (.named nm targs)) ||
              ctor1 != ctor ||
              (ps.map (qualifyPatF F)).length != vsOpt1.length) with
        | true =>
          have hcond' :
              (en1 != constructorName [] (qualifyTy (.named nm targs)) ||
                ctor1 != ctor ||
                (ps.map (qualifyPatF F)).length != vsOrig1.length) = true := by
            simpa [hlen] using hcond
          simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
          subst hm
          simp only [hcond', ↓reduceIte, pure, Except.pure]
        | false =>
          have hcond' :
              (en1 != constructorName [] (qualifyTy (.named nm targs)) ||
                ctor1 != ctor ||
                (ps.map (qualifyPatF F)).length != vsOrig1.length) = false := by
            simpa [hlen] using hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
          simp only [hcond', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          rw [matchListWith_attach (f := matchPatternWith wOpt.constant wOpt.constDepth [] hOpt),
            matchListWith_map_left] at hm
          rw [matchListWith_attach (f := matchPatternWith wOrig.constant wOrig.constDepth [] hOrig),
            matchListWith_map_left]
          have hres := matchList_opaque_backward (wOrig := wOrig) ps hPsSafe hlen hvs hm
          cases optOpt <;> exact hres
  | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
    simp [patOpaqueSafe] at hsafe
termination_by sizeOf p

private theorem matchList_opaque_backward {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {wOpt wOrig : World F} {hOpt hOrig : Heap F}
    (ps : List Pat) (hsafe : patOpaqueSafeList specs ps = true)
    {vsOpt vsOrig : List (SourceValue F)}
    (hlen : vsOpt.length = vsOrig.length)
    (hvs : ∀ i (hi : i < vsOpt.length),
      OpaqueValRel specs rel hOpt hOrig vsOpt[i] (vsOrig[i]'(hlen ▸ hi)))
    {optOpt : Option (Environment F Nat)}
    (hm : matchListWith (fun pat value =>
      matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F pat) value)
      ps vsOpt = .ok optOpt) :
    match optOpt with
    | none =>
      matchListWith (fun pat value =>
        matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F pat) value)
        ps vsOrig = .ok none
    | some bsOpt =>
      ∃ bsOrig,
        matchListWith (fun pat value =>
          matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F pat) value)
          ps vsOrig = .ok (some bsOrig) ∧
        EnvOpaqueRel specs rel hOpt hOrig bsOpt bsOrig := by
  cases ps with
  | nil =>
    cases vsOpt with
    | nil =>
      cases vsOrig with
      | nil =>
        simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
        subst hm; exact ⟨[], rfl, .nil⟩
      | cons _ _ => simp at hlen
    | cons _ _ =>
      cases vsOrig with
      | nil => simp at hlen
      | cons _ _ =>
        simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        simp only [matchListWith, pure, Except.pure]
  | cons p ps =>
    cases vsOpt with
    | nil =>
      cases vsOrig with
      | nil =>
        simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        simp only [matchListWith, pure, Except.pure]
      | cons _ _ => simp at hlen
    | cons v1 vs1 =>
      cases vsOrig with
      | nil => simp at hlen
      | cons v2 vs2 =>
        simp only [patOpaqueSafeList, Bool.and_eq_true] at hsafe
        simp only [matchListWith, bind, Except.bind] at hm ⊢
        have hlen' : vs1.length = vs2.length := by simpa using hlen
        have hvs' : ∀ i (hi : i < vs1.length),
            OpaqueValRel specs rel hOpt hOrig vs1[i] (vs2[i]'(hlen' ▸ hi)) :=
          fun i hi => hvs (i + 1) (by simpa using hi)
        cases h1 : wOpt.matchPattern [] hOpt (qualifyPatF F p) v1 with
        | error _ =>
          simp only [World.matchPattern] at h1
          rw [h1] at hm; cases hm
        | ok o1 =>
          have h1' : matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F p) v1 = .ok o1 := h1
          rw [h1'] at hm
          have hhd := matchPattern_opaque_backward (wOrig := wOrig) p hsafe.1 (hvs 0 (by simp)) h1
          cases o1 with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at hm
            subst hm
            have hhd' : matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F p) v2 = .ok none := hhd
            rw [hhd']; rfl
          | some b1Opt =>
            dsimp only at hm
            obtain ⟨b1Orig, hb1Orig, hEnv1⟩ := hhd
            have hb1Orig' : matchPatternWith wOrig.constant wOrig.constDepth [] hOrig (qualifyPatF F p) v2 = .ok (some b1Orig) := hb1Orig
            rw [hb1Orig']; dsimp only
            have ⟨o2, h2⟩ : ∃ o2, matchListWith (fun pat value =>
                matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F pat) value)
                ps vs1 = .ok o2 := by
              generalize matchListWith (fun pat value =>
                  matchPatternWith wOpt.constant wOpt.constDepth [] hOpt (qualifyPatF F pat) value)
                  ps vs1 = r at hm ⊢
              cases r with
              | error _ => cases hm
              | ok o2 => exact ⟨o2, rfl⟩
            rw [h2] at hm; dsimp only at hm
            have htl := matchList_opaque_backward (wOrig := wOrig) ps hsafe.2 hlen' hvs' h2
            cases o2 with
            | none =>
              simp only [pure, Except.pure, Except.ok.injEq] at hm
              subst hm; rw [htl]; rfl
            | some b2Opt =>
              simp only [pure, Except.pure, Except.ok.injEq] at hm
              subst hm
              obtain ⟨b2Orig, hb2Orig, hEnv2⟩ := htl
              rw [hb2Orig]; dsimp only
              exact ⟨b1Orig ++ b2Orig, rfl, envOpaqueRel_append hEnv1 hEnv2⟩
termination_by sizeOf ps

end

private theorem selectArm_opaque_backward {specs : List OpaqueContainerSpec}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    {wOpt wOrig : World F} {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hrel : OpaqueValRel specs rel hOpt hOrig vOpt vOrig) :
    ∀ {arms : List (Pat × Expr)},
      exprOpaqueSafeArms specs arms = true →
      {bsOpt : Environment F Nat} → {bodyOpt : Aiur.Generic.Expr F} →
      SourceSemantics.selectArm wOpt [] hOpt vOpt
        ((rewriteOpaqueArms specs arms).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (bsOpt, bodyOpt)) →
      ∃ (b : Expr) (bsOrig : Environment F Nat),
        sizeOf b < sizeOf arms ∧
        exprOpaqueSafe specs b = true ∧
        bodyOpt = qualifyExprF F (rewriteOpaqueExpr specs b) ∧
        SourceSemantics.selectArm wOrig [] hOrig vOrig
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bsOrig, qualifyExprF F b)) ∧
        EnvOpaqueRel specs rel hOpt hOrig bsOpt bsOrig
  | [], _, _, _, hsel => by simp [rewriteOpaqueArms, SourceSemantics.selectArm] at hsel
  | (p, b) :: rest, hsafe, bsOpt, bodyOpt, hsel => by
    simp only [exprOpaqueSafeArms, Bool.and_eq_true] at hsafe
    rcases hsafe with ⟨⟨hpSafe, hbSafe⟩, hRestSafe⟩
    simp only [rewriteOpaqueArms, List.map_cons, SourceSemantics.selectArm, bind,
      Except.bind] at hsel ⊢
    cases hm : wOpt.matchPattern [] hOpt (qualifyPatF F p) vOpt with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      rw [hm] at hsel
      have hm' := matchPattern_opaque_backward (wOrig := wOrig) p hpSafe hrel hm
      cases o with
      | none =>
        rw [hm']
        obtain ⟨b', bsOrig, hsz, hb'Safe, hBody, hselOrig, hEnv⟩ :=
          selectArm_opaque_backward hrel hRestSafe hsel
        exact ⟨b', bsOrig, by simp only [List.cons.sizeOf_spec]; omega, hb'Safe, hBody, hselOrig, hEnv⟩
      | some bs =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨bsOrig, hbsOrig, hEnv⟩ := hm'
        rw [hbsOrig]
        exact ⟨b, bsOrig, by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega,
          hbSafe, rfl, rfl, hEnv⟩

theorem patOpaqueSafe_of_rejectsOpaqueVal {specs : List OpaqueContainerSpec} {p : Pat}
    (h : patRejectsOpaqueVal specs p = true) : patOpaqueSafe specs p = true := by
  cases p with
  | literal _ => rfl
  | tuple _ | array _ => simp [patRejectsOpaqueVal, patOpaqueSafe] at h ⊢; exact h
  | construct ty ctor ps => simp [patRejectsOpaqueVal, patOpaqueSafe] at h ⊢; exact h
  | wildcard | bind _ | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _
  | constructAs _ _ _ _ => simp [patRejectsOpaqueVal] at h

theorem exprOpaqueSafeArms_of_loadArms {specs : List OpaqueContainerSpec} :
    ∀ {arms : List (Pat × Expr)},
      exprOpaqueSafeLoadArms specs arms = true → exprOpaqueSafeArms specs arms = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [exprOpaqueSafeLoadArms, exprOpaqueSafeArms, Bool.and_eq_true] at h ⊢
    exact ⟨⟨patOpaqueSafe_of_rejectsOpaqueVal h.1.1, h.1.2⟩,
      exprOpaqueSafeArms_of_loadArms h.2⟩

theorem exprOpaqueSafe_matchValue_inv {specs : List OpaqueContainerSpec}
    {scrut : Expr} {arms : List (Pat × Expr)}
    (h : exprOpaqueSafe specs (.matchValue scrut arms) = true) :
    (exprOpaqueSafe specs scrut = true ∧ exprOpaqueSafeArms specs arms = true) ∨
    (∃ e, scrut = .load e ∧ exprOpaqueSafe specs e = true ∧
      exprOpaqueSafeLoadArms specs arms = true) := by
  cases scrut with
  | load e =>
    unfold exprOpaqueSafe at h
    simp only [Bool.and_eq_true] at h
    exact Or.inr ⟨e, rfl, h.1, h.2⟩
  | _ =>
    unfold exprOpaqueSafe at h
    simp only [Bool.and_eq_true] at h
    exact Or.inl h

theorem exprOpaqueSafe_letValue_inv {specs : List OpaqueContainerSpec}
    {p : Pat} {val body : Expr}
    (h : exprOpaqueSafe specs (.letValue p val body) = true) :
    (patOpaqueSafe specs p = true ∧ exprOpaqueSafe specs val = true ∧ exprOpaqueSafe specs body = true) ∨
    (∃ x e arms, p = .bind x ∧ val = .load e ∧ body = .matchValue (.var x) arms ∧
      exprOpaqueSafe specs e = true ∧ exprOpaqueSafeLoadArms specs arms = true) := by
  cases p with
  | bind x =>
    cases val with
    | load e =>
      cases body with
      | matchValue scrut arms =>
        cases scrut with
        | var y =>
          unfold exprOpaqueSafe at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, he⟩, harms⟩
          exact Or.inr ⟨x, e, arms, rfl, rfl, rfl, he, harms⟩
        | _ =>
          unfold exprOpaqueSafe at h
          simp only [Bool.and_eq_true] at h
          exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
      | _ =>
        unfold exprOpaqueSafe at h
        simp only [Bool.and_eq_true] at h
        exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
    | _ =>
      unfold exprOpaqueSafe at h
      simp only [Bool.and_eq_true] at h
      exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
  | _ =>
    unfold exprOpaqueSafe at h
    simp only [Bool.and_eq_true] at h
    exact Or.inl ⟨h.1.1, h.1.2, h.2⟩

theorem matchPattern_rejectsOpaqueVal_none {specs : List OpaqueContainerSpec}
    {wOpt : World F} {hOpt : Heap F} {s : OpaqueContainerSpec} (hs : s ∈ specs)
    {vOpt : SourceValue F} (hTy : vOpt.type = s.targetCoreTy)
    {p : Pat} (hp : patRejectsOpaqueVal specs p = true) :
    wOpt.matchPattern [] hOpt (qualifyPatF F p) vOpt = .ok none := by
  cases vOpt with
  | field _ | tuple _ | ptr _ _ =>
    simp only [Value.type, OpaqueContainerSpec.targetCoreTy] at hTy
    cases hTy
  | construct en ctor vs =>
    simp only [Value.type, OpaqueContainerSpec.targetCoreTy, Aiur.Ty.enum.injEq] at hTy
    subst hTy
    cases p with
    | literal n =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
    | tuple ps =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | array ps =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct ty ctor' ps =>
      simp only [patRejectsOpaqueVal, Bool.and_eq_true] at hp
      cases ty with
      | field | tuple _ | array _ _ | ptr _ | param _ => simp at hp
      | named nm targs =>
        have hSafe : isOpaqueEnumName specs nm = false := by
          simpa [Bool.not_eq_true'] using hp.1
        have hne : (s.targetCoreEnum != constructorName [] (qualifyTy (.named nm targs))) = true :=
          bne_iff_ne.mpr (constructorName_not_opaque (targs := targs) hSafe s hs).2.symm
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, hne, Bool.true_or, ↓reduceIte, pure, Except.pure]
    | wildcard | bind _ | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _
    | constructAs _ _ _ _ => simp [patRejectsOpaqueVal] at hp

theorem selectArm_loadArms_opaque_false {specs : List OpaqueContainerSpec}
    {wOpt : World F} {hOpt : Heap F} {s : OpaqueContainerSpec} (hs : s ∈ specs)
    {vOpt : SourceValue F} (hTy : vOpt.type = s.targetCoreTy) :
    ∀ {arms : List (Pat × Expr)},
      exprOpaqueSafeLoadArms specs arms = true →
      ∀ {bsOpt : Environment F Nat} {bodyOpt : Aiur.Generic.Expr F},
        SourceSemantics.selectArm wOpt [] hOpt vOpt
          ((rewriteOpaqueArms specs arms).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bsOpt, bodyOpt)) →
        False
  | [], _, _, _, hsel => by simp [rewriteOpaqueArms, SourceSemantics.selectArm] at hsel
  | (p, b) :: rest, hsafe, bsOpt, bodyOpt, hsel => by
    simp only [exprOpaqueSafeLoadArms, Bool.and_eq_true] at hsafe
    simp only [rewriteOpaqueArms, List.map_cons, SourceSemantics.selectArm, bind,
      Except.bind] at hsel
    rw [matchPattern_rejectsOpaqueVal_none hs hTy hsafe.1.1] at hsel
    exact selectArm_loadArms_opaque_false hs hTy hsafe.2 hsel

/-- World bridge linking an opaque-container-eliminated execution world `wOpt` (for
`rewriteContainerTypesProgram specs prog` with bound operations `boundNames`) back to
the original world `wOrig` (for `prog`). -/
structure OpaqueContainerWorldBridge (prog : Aiur.Generic.Program Nat)
    (specs : List OpaqueContainerSpec) (boundNames : List String)
    (wOpt wOrig : World F)
    (rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop) : Prop where
  specs_nodup : (specs.map (·.enumName)).Nodup
  specs_no_colon : ∀ s ∈ specs, hasDoubleColon s.enumName.toList = false
  specs_target_nodup : (specs.map (·.targetCoreEnum)).Nodup
  rel_mono : ∀ s hs h1 h1' h2 h2' v1 v2,
    Heap.Extends h1 h1' → Heap.Extends h2 h2' →
    rel s hs h1 h2 v1 v2 → rel s hs h1' h2' v1 v2
  rel_empty : ∀ s hs hOpt hOpt' hOrig pOpt,
    EvalFn wOpt s.emptyCallSym [] hOpt pOpt hOpt' →
    ∃ aOpt vOpt,
      pOpt = .ptr s.targetCoreTy aOpt ∧
      hOpt'[aOpt]? = some vOpt ∧
      vOpt.type = s.targetCoreTy ∧
      rel s hs hOpt' (hOrig ++ [.construct (qualified s.enumName) s.emptyCtor []])
        pOpt (.ptr (.enum (qualified s.enumName)) hOrig.length)
  rel_copy : ∀ s hs hOpt hOrig aOpt aOrig vOpt vOrig,
    hOpt[aOpt]? = some vOpt → hOrig[aOrig]? = some vOrig →
    rel s hs hOpt hOrig (.ptr s.targetCoreTy aOpt) (.ptr (.enum (qualified s.enumName)) aOrig) →
    rel s hs (hOpt ++ [vOpt]) (hOrig ++ [vOrig])
      (.ptr s.targetCoreTy hOpt.length) (.ptr (.enum (qualified s.enumName)) hOrig.length)
  rel_pf_eq : ∀ s hs hOpt hOrig a1 a2 a1' a2' v1Opt v2Opt v1Orig v2Orig,
    hOpt[a1]? = some v1Opt → hOpt[a2]? = some v2Opt →
    hOrig[a1']? = some v1Orig → hOrig[a2']? = some v2Orig →
    rel s hs hOpt hOrig (.ptr s.targetCoreTy a1) (.ptr (.enum (qualified s.enumName)) a1') →
    rel s hs hOpt hOrig (.ptr s.targetCoreTy a2) (.ptr (.enum (qualified s.enumName)) a2') →
    v1Opt.pointerFree = true → v1Opt = v2Opt →
    v1Orig.pointerFree = true ∧ v1Orig = v2Orig
  hint_typed : ∀ t (w : Constant F), tyOpaqueSafeForHint specs t = true →
    wOpt.typed (qualifyTy t).toCore w = true →
    wOrig.typed (qualifyTy t).toCore w = true ∧
    ∀ h1 h2, OpaqueValRel specs rel h1 h2 w.toValue w.toValue
  ptrEq_backward : ∀ hOpt hOrig v1Opt v2Opt v1Orig v2Orig rOpt,
    OpaqueValRel specs rel hOpt hOrig v1Opt v1Orig →
    OpaqueValRel specs rel hOpt hOrig v2Opt v2Orig →
    Aiur.Generic.Builtin.ptrEqEval hOpt [v1Opt, v2Opt] rOpt →
    Aiur.Generic.Builtin.ptrEqEval hOrig [v1Orig, v2Orig] rOpt
  nonbound_safe : ∀ f ∈ prog.functions, ¬ boundNames.contains f.name →
    hasDoubleColon f.name.toList = false ∧
    isPlainExpr f.body = true ∧
    exprOpaqueSafe specs f.body = true ∧
    WorldHasFn wOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (rewriteOpaqueFn specs f).body) ∧
    (∀ argsOrig, argsOrig.length = (f.params.map Prod.fst).length →
      wOrig.prepare (qualified f.name) argsOrig =
        .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body))
  bound_backward : ∀ f ∈ prog.functions, boundNames.contains f.name →
    ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
      List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) argsOpt argsOrig →
      EvalFn wOpt (qualified f.name) argsOpt hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
        OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig
  ext_backward : ∀ sym, (∀ f ∈ prog.functions, qualified f.name ≠ sym) →
    ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
      List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) argsOpt argsOrig →
      EvalFn wOpt sym argsOpt hOpt rOpt hOpt' →
      ∃ rOrig hOrig',
        EvalFn wOrig sym argsOrig hOrig rOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
        OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig

private theorem opaqueValRel_pointerFree_eq {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    {hOpt hOrig : Heap F} :
    ∀ {v1Opt v1Orig v2Orig : SourceValue F},
      OpaqueValRel specs rel hOpt hOrig v1Opt v1Orig →
      OpaqueValRel specs rel hOpt hOrig v1Opt v2Orig →
      v1Opt.pointerFree = true →
      v1Orig.pointerFree = true ∧ v2Orig.pointerFree = true ∧ v1Orig = v2Orig := by
  intro v1Opt v1Orig v2Orig h1
  induction h1 generalizing v2Orig with
  | field x =>
    intro h2 _
    obtain rfl := h2.field_inv
    exact ⟨by simp [Value.pointerFree], by simp [Value.pointerFree], rfl⟩
  | @tuple vs1 vs2 hlen _ ih =>
    intro h2 hpf
    obtain ⟨vsOrig2, rfl, hlen2, hvs2⟩ := h2.tuple_inv
    have hpfElem : ∀ v ∈ vs1, v.pointerFree = true := by
      intro v hv
      simp only [Value.pointerFree, List.all_eq_true] at hpf
      exact hpf _ (List.mem_map_of_mem hv)
    have hEqList : vs2 = vsOrig2 := by
      apply List.ext_getElem (hlen.symm.trans hlen2)
      intro i hi _
      have hi1 : i < vs1.length := hlen ▸ hi
      exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).2.2
    subst hEqList
    refine ⟨?_, ?_, rfl⟩ <;> (
      simp only [Value.pointerFree, List.all_eq_true, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hi1 : i < vs1.length := hlen ▸ hi
      exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).1)
  | @construct _ _ vs1 vs2 _ hnt hlen _ ih =>
    intro h2 hpf
    cases h2 with
    | @construct _ _ _ vsOrig2 _ _ hlen2 hvs2 =>
      have hpfElem : ∀ v ∈ vs1, v.pointerFree = true := by
        intro v hv
        simp only [Value.pointerFree, List.all_eq_true] at hpf
        exact hpf _ (List.mem_map_of_mem hv)
      have hEqList : vs2 = vsOrig2 := by
        apply List.ext_getElem (hlen.symm.trans hlen2)
        intro i hi _
        have hi1 : i < vs1.length := hlen ▸ hi
        exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).2.2
      subst hEqList
      refine ⟨?_, ?_, rfl⟩ <;> (
        simp only [Value.pointerFree, List.all_eq_true, List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hi1 : i < vs1.length := hlen ▸ hi
        exact (ih i hi1 (hvs2 i hi1) (hpfElem _ (List.getElem_mem hi1))).1)
    | opaqueVal s hs _ _ ht1 _ _ =>
      simp only [Value.type, OpaqueContainerSpec.targetCoreTy, Aiur.Ty.enum.injEq] at ht1
      exact absurd ht1 (hnt s hs)
  | ptr _ _ _ _ _ _ _ => intro _ hpf; simp [Value.pointerFree] at hpf
  | opaquePtr _ _ _ _ _ _ _ => intro _ hpf; simp [Value.pointerFree] at hpf
  | opaqueVal s hs hOptAt1 hOrigAt1 hOptTy1 _ hrel1 =>
    intro h2 hpf
    cases h2 with
    | field _ | tuple _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
      simp only [Value.type, OpaqueContainerSpec.targetCoreTy] at hOptTy1
      cases hOptTy1
    | construct _ hnt2 _ _ =>
      simp only [Value.type, OpaqueContainerSpec.targetCoreTy, Aiur.Ty.enum.injEq] at hOptTy1
      exact absurd hOptTy1 (hnt2 s hs)
    | opaqueVal s2 hs2 hOptAt2 hOrigAt2 hOptTy2 _ hrel2 =>
      have hsEq : s = s2 := by
        have htEq : s.targetCoreEnum = s2.targetCoreEnum := by
          have := hOptTy1.symm.trans hOptTy2
          simp only [OpaqueContainerSpec.targetCoreTy, Aiur.Ty.enum.injEq] at this
          exact this
        have hnd := hBridge.specs_target_nodup
        have haux : ∀ {l : List OpaqueContainerSpec} {a b : OpaqueContainerSpec},
            (l.map (·.targetCoreEnum)).Nodup → a ∈ l → b ∈ l →
            a.targetCoreEnum = b.targetCoreEnum → a = b := by
          intro l
          induction l with
          | nil => intro _ _ _ ha; cases ha
          | cons x xs ihl =>
            intro a b hnd' ha hb heq
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact absurd ⟨b, hb', heq.symm⟩ hnd'.1
            · exact absurd ⟨a, ha', heq⟩ hnd'.1
            · exact ihl hnd'.2 ha' hb' heq
        exact haux hnd hs hs2 htEq
      subst hsEq
      have ⟨hpf1, heqOrig⟩ := hBridge.rel_pf_eq s hs hOpt hOrig _ _ _ _ _ _ _ _
        hOptAt1 hOptAt2 hOrigAt1 hOrigAt2 hrel1 hrel2 hpf rfl
      exact ⟨hpf1, heqOrig ▸ hpf1, heqOrig⟩

private theorem store_opaqueValRel {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    {hOpt1 hOrig1 : Heap F} {vOpt vOrig : SourceValue F}
    (hval : OpaqueValRel specs rel hOpt1 hOrig1 vOpt vOrig) :
    OpaqueValRel specs rel (hOpt1 ++ [vOpt]) (hOrig1 ++ [vOrig])
      (.ptr vOpt.type hOpt1.length) (.ptr vOrig.type hOrig1.length) := by
  cases hval with
  | opaqueVal s hs hOptAt hOrigAt hOptTy hOrigTy hrel =>
    rw [hOptTy, hOrigTy]
    exact .opaquePtr s hs (by simp) (by simp) hOptTy hOrigTy
      (hBridge.rel_copy s hs hOpt1 hOrig1 _ _ vOpt vOrig hOptAt hOrigAt hrel)
  | field x =>
    exact .ptr (by simp only [Value.type, rewriteOpaqueCoreTy]) (by simp) (by simp) rfl rfl (.field x)
  | @tuple vs1 vs2 hlen hvs =>
    have hval' : OpaqueValRel specs rel hOpt1 hOrig1 (.tuple vs1) (.tuple vs2) := .tuple hlen hvs
    exact .ptr (hval'.type_eq hBridge.specs_nodup) (by simp) (by simp) rfl rfl
      (hval'.mono hBridge.rel_mono (Heap.Extends.snoc hOpt1 (.tuple vs1))
        (Heap.Extends.snoc hOrig1 (.tuple vs2)))
  | @construct en ctor vs1 vs2 hno hnt hlen hvs =>
    have hval' : OpaqueValRel specs rel hOpt1 hOrig1 (.construct en ctor vs1) (.construct en ctor vs2) :=
      .construct hno hnt hlen hvs
    exact .ptr (hval'.type_eq hBridge.specs_nodup) (by simp) (by simp) rfl rfl
      (hval'.mono hBridge.rel_mono (Heap.Extends.snoc hOpt1 (.construct en ctor vs1))
        (Heap.Extends.snoc hOrig1 (.construct en ctor vs2)))
  | @ptr t1 t2 a1 a2 _ _ hty h1 h2 ht1 ht2 hv =>
    have hval' : OpaqueValRel specs rel hOpt1 hOrig1 (.ptr t1 a1) (.ptr t2 a2) :=
      .ptr hty h1 h2 ht1 ht2 hv
    exact .ptr (hval'.type_eq hBridge.specs_nodup) (by simp) (by simp) rfl rfl
      (hval'.mono hBridge.rel_mono (Heap.Extends.snoc hOpt1 (.ptr t1 a1))
        (Heap.Extends.snoc hOrig1 (.ptr t2 a2)))
  | @opaquePtr s hs a1 a2 _ _ h1 h2 ht1 ht2 hrel =>
    have hval' : OpaqueValRel specs rel hOpt1 hOrig1 (.ptr s.targetCoreTy a1)
        (.ptr (.enum (qualified s.enumName)) a2) := .opaquePtr s hs h1 h2 ht1 ht2 hrel
    exact .ptr (hval'.type_eq hBridge.specs_nodup) (by simp) (by simp) rfl rfl
      (hval'.mono hBridge.rel_mono (Heap.Extends.snoc hOpt1 (.ptr s.targetCoreTy a1))
        (Heap.Extends.snoc hOrig1 (.ptr (.enum (qualified s.enumName)) a2)))

omit [DecidableEq F] in
private theorem evalNeg_enum_false {v r : SourceValue F} {en : String}
    (ht : v.type = .enum en) (ho : evalNeg v = .ok r) : False := by
  cases v <;> simp [Value.type, evalNeg] at ht ho

private theorem evalBinOp_enum_left_false {op : Aiur.BinOp} {x y r : SourceValue F} {en : String}
    (ht : x.type = .enum en) (ho : evalBinOp op x y = .ok r) : False := by
  cases x <;> simp [Value.type, evalBinOp] at ht ho

private theorem evalBinOp_enum_right_false {op : Aiur.BinOp} {x y r : SourceValue F} {en : String}
    (ht : y.type = .enum en) (ho : evalBinOp op x y = .ok r) : False := by
  cases y <;> cases x <;> simp [Value.type, evalBinOp] at ht ho

omit [Field F] [DecidableEq F] in
private theorem projectValue_enum_false {v r : SourceValue F} {i : Nat} {en : String}
    (ht : v.type = .enum en) (ho : projectValue v i = .ok r) : False := by
  cases v <;> simp [Value.type, projectValue] at ht ho

omit [Field F] [DecidableEq F] in
private theorem sliceValue_enum_false {v r : SourceValue F} {a : Nat} {b : Option Nat} {en : String}
    (ht : v.type = .enum en) (ho : sliceValue v a b = .ok r) : False := by
  cases v <;> simp [Value.type, sliceValue] at ht ho

omit [Field F] [DecidableEq F] in
private theorem loadValue_enum_false {h : Heap F} {v r : SourceValue F} {en : String}
    (ht : v.type = .enum en) (ho : loadValue h v = .ok r) : False := by
  cases v <;> simp [Value.type, loadValue] at ht ho

private theorem evalBuiltin_rewriteOpaque_backward {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    {op : Aiur.Generic.Builtin}
    {vsOpt vsOrig : List (SourceValue F)} {hOpt1 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hvs : List.Forall₂ (OpaqueValRel specs rel hOpt1 hOrig1) vsOpt vsOrig)
    (happ : Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
      (fun t => (Aiur.Generic.Builtin.ascribe t).apply vsOpt = .ok rOpt)
      (fun l => (Aiur.Generic.Builtin.debug l).apply vsOpt = .ok rOpt)
      (fun a => (Aiur.Generic.Builtin.assertEq a).apply vsOpt = .ok rOpt)
      (Aiur.Generic.Builtin.ptrEqEval hOpt1 vsOpt rOpt)
      op) :
    ∃ rOrig,
      Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply vsOrig = .ok rOrig)
        (fun l => (Aiur.Generic.Builtin.debug l).apply vsOrig = .ok rOrig)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply vsOrig = .ok rOrig)
        (Aiur.Generic.Builtin.ptrEqEval hOrig1 vsOrig rOrig)
        op ∧
      OpaqueValRel specs rel hOpt1 hOrig1 rOpt rOrig := by
  cases op with
  | ascribe t =>
    simp only [Aiur.Generic.Builtin.apply] at happ
    cases hvs with
    | nil => cases happ
    | @cons _ v1Orig _ _ hv1 hrest =>
      cases hrest with
      | nil =>
        simp only [Except.ok.injEq] at happ; subst happ
        exact ⟨v1Orig, by simp [Aiur.Generic.Builtin.apply], hv1⟩
      | cons _ _ => cases happ
  | debug l =>
    simp only [Aiur.Generic.Builtin.apply, Except.ok.injEq] at happ
    subst happ
    exact ⟨.tuple [], by simp [Aiur.Generic.Builtin.apply], .tuple rfl (fun _ hi => nomatch hi)⟩
  | assertEq a =>
    simp only [Aiur.Generic.Builtin.apply] at happ
    cases hvs with
    | nil => cases happ
    | @cons _ v1Orig _ _ hv1 hrest1 =>
      cases hrest1 with
      | nil => cases happ
      | @cons _ v2Orig _ _ hv2 hrest2 =>
        cases hrest2 with
        | cons _ _ => cases happ
        | nil =>
          obtain ⟨hpf1Opt, heqOpt, rfl⟩ := evalAssertEq_ok.mp happ
          subst heqOpt
          obtain ⟨_, hpf2, heqOrig⟩ := opaqueValRel_pointerFree_eq hBridge hv1 hv2 hpf1Opt
          have happOrig : (Aiur.Generic.Builtin.assertEq a).apply (F := F) [v1Orig, v2Orig] = .ok (.tuple []) := by
            simp [Aiur.Generic.Builtin.apply, evalAssertEq_ok, hpf2, heqOrig]
          exact ⟨.tuple [], happOrig, .tuple rfl (fun _ hi => nomatch hi)⟩
  | ptrEq =>
    cases hvs with
    | nil => simp [Aiur.Generic.Builtin.ptrEqEval] at happ
    | @cons _ v1Orig _ _ hv1 hrest1 =>
      cases hrest1 with
      | nil => simp [Aiur.Generic.Builtin.ptrEqEval] at happ
      | @cons _ v2Orig _ _ hv2 hrest2 =>
        cases hrest2 with
        | cons _ _ => simp [Aiur.Generic.Builtin.ptrEqEval] at happ
        | nil =>
          have happOrig := hBridge.ptrEq_backward hOpt1 hOrig1 _ _ v1Orig v2Orig rOpt hv1 hv2 happ
          have hrField : ∃ rv : F, rOpt = .field rv := by
            cases v1Orig with
            | ptr _ _ =>
              cases v2Orig with
              | ptr _ _ =>
                obtain ⟨_, _, _, _, hrEq, _⟩ := happOrig
                exact ⟨_, hrEq⟩
              | field _ | tuple _ | construct _ _ _ =>
                simp [Aiur.Generic.Builtin.ptrEqEval] at happOrig
            | field _ | tuple _ | construct _ _ _ =>
              simp [Aiur.Generic.Builtin.ptrEqEval] at happOrig
          obtain ⟨rv, rfl⟩ := hrField
          exact ⟨.field rv, happOrig, .field rv⟩

private theorem evalStoreEmpty_rewriteOpaque_backward {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    {depth : Nat} {locOpt locOrig : Environment F Nat}
    {hOpt hOrig hOpt' : Heap F} {rOpt : SourceValue F}
    {s : OpaqueContainerSpec} (hsMem : s ∈ specs)
    (ev : EvalExprN wOpt depth [] locOpt (qualifyExprF F s.emptyCallExpr) hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalExpr wOrig [] locOrig
        (qualifyExprF F (.store (.construct s.enumName (some []) s.emptyCtor []))) hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig := by
  have hSym : instanceName [] (match s.kind with
        | .radixMap => qualifyName "ContainerPrim::addr_empty"
        | .idx16Table => qualifyName "ContainerPrim::idx16_empty")
      (some [qualifyTy s.valTy]) = s.emptyCallSym := by
    cases hk : s.kind
    · have hq : qualifyName "ContainerPrim::addr_empty" = "ContainerPrim::addr_empty" := by decide
      simp [OpaqueContainerSpec.emptyCallSym, hk, hq, instanceName, genericFnSym]
    · have hq : qualifyName "ContainerPrim::idx16_empty" = "ContainerPrim::idx16_empty" := by decide
      simp [OpaqueContainerSpec.emptyCallSym, hk, hq, instanceName, genericFnSym]
  have hCal : EvalFn wOpt s.emptyCallSym [] hOpt rOpt hOpt' := by
    cases hk : s.kind
    · simp only [OpaqueContainerSpec.emptyCallExpr, hk, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, Option.map_some, List.map] at ev
      cases ev with
      | call _ ea cal =>
        cases ea
        rw [hk] at hSym
        rw [hSym] at cal
        exact cal.toEvalFn
    · simp only [OpaqueContainerSpec.emptyCallExpr, hk, qualifyExprF, qualifyExpr,
        Aiur.Generic.Expr.map, Option.map_some, List.map] at ev
      cases ev with
      | call _ ea cal =>
        cases ea
        rw [hk] at hSym
        rw [hSym] at cal
        exact cal.toEvalFn
  obtain ⟨aOpt, vOpt, rfl, hOptAt, hOptTy, hrelE⟩ :=
    hBridge.rel_empty s hsMem hOpt hOpt' hOrig rOpt hCal
  have hqNm := qualifyName_eq_of_no_colon (hBridge.specs_no_colon s hsMem)
  have hInstOrig : instanceName [] (qualifyName s.enumName) (some []) = qualified s.enumName := by
    simp [hqNm, instanceName, Instance.symbol]
  let cellOrig : SourceValue F := .construct (qualified s.enumName) s.emptyCtor []
  have evOrig : EvalExpr wOrig [] locOrig
      (qualifyExprF F (.store (.construct s.enumName (some []) s.emptyCtor [])))
      hOrig (.ptr (.enum (qualified s.enumName)) hOrig.length) (hOrig ++ [cellOrig]) := by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map]
    have hst := EvalExpr.store (EvalExpr.construct (world := wOrig) (types := []) (locals := locOrig)
      (name := qualifyName s.enumName) (args := some []) (ctor := s.emptyCtor)
      (before := hOrig) EvalArgs.nil)
    rw [hInstOrig] at hst
    simpa only [Value.type] using hst
  exact ⟨.ptr (.enum (qualified s.enumName)) hOrig.length, hOrig ++ [cellOrig], evOrig,
    hCal.heap_extends, Heap.Extends.snoc hOrig cellOrig,
    .opaquePtr s hsMem (vOrig := cellOrig) hOptAt (by simp) hOptTy
      (by simp only [cellOrig, Value.type]) hrelE⟩

private theorem evalExprN_rewriteOpaque_backward_aux {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    (depth : Nat)
    (ihCall : ∀ (d' : Nat), d' < depth → ∀ (f : Fn), f ∈ prog.functions →
      ¬ boundNames.contains f.name →
      ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
        List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) argsOpt argsOrig →
        EvalFnN wOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig) :
    ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
      exprOpaqueSafe specs e = true →
      ∀ {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
        {rOpt : SourceValue F} {hOpt' : Heap F},
        EnvOpaqueRel specs rel hOpt hOrig locOpt locOrig →
        EvalExprN wOpt depth [] locOpt (qualifyExprF F (rewriteOpaqueExpr specs e)) hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalExpr wOrig [] locOrig (qualifyExprF F e) hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    have ihE : ∀ (e' : Expr), sizeOf e' < sz →
        exprOpaqueSafe specs e' = true →
        ∀ {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {rOpt : SourceValue F} {hOpt' : Heap F},
          EnvOpaqueRel specs rel hOpt hOrig locOpt locOrig →
          EvalExprN wOpt depth [] locOpt (qualifyExprF F (rewriteOpaqueExpr specs e')) hOpt rOpt hOpt' →
          ∃ rOrig hOrig',
            EvalExpr wOrig [] locOrig (qualifyExprF F e') hOrig rOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
            OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig :=
      fun e' hlt => ih (sizeOf e') hlt e' (Nat.le_refl _)
    have ihArgs : ∀ (xs : List Expr), sizeOf xs < sz →
        exprOpaqueSafeList specs xs = true →
        ∀ {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          EnvOpaqueRel specs rel hOpt hOrig locOpt locOrig →
          EvalArgsN wOpt depth [] locOpt ((rewriteOpaqueExprList specs xs).map (qualifyExprF F)) hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgs wOrig [] locOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (OpaqueValRel specs rel hOpt' hOrig') vsOpt vsOrig := by
      intro xs
      induction xs with
      | nil =>
        intro _ _ _ _ _ hOrig _ _ _ ea
        cases ea
        exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil⟩
      | cons x xs ihxs =>
        intro hlt hsafe _ _ _ _ _ _ hEnv ea
        simp only [exprOpaqueSafeList, Bool.and_eq_true] at hsafe
        cases ea with
        | cons evHd eaTl =>
          obtain ⟨vOrig, hOrig1, evHdOrig, extOpt1, extOrig1, hvRel⟩ :=
            ihE x (by simp only [List.cons.sizeOf_spec] at hlt; omega) hsafe.1 hEnv evHd
          have hEnv1 := envOpaqueRel_mono hBridge.rel_mono extOpt1 extOrig1 hEnv
          obtain ⟨vsOrig, hOrig2, eaTlOrig, extOpt2, extOrig2, hvsRel⟩ :=
            ihxs (by simp only [List.cons.sizeOf_spec] at hlt; omega) hsafe.2 hEnv1 eaTl
          exact ⟨vOrig :: vsOrig, hOrig2, .cons evHdOrig eaTlOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2,
            .cons (hvRel.mono hBridge.rel_mono extOpt2 extOrig2) hvsRel⟩
    intro e hsz hsafe _ _ _ hOrig rOpt hOpt' hEnv ev
    cases e with
    | literal n =>
      simp only [rewriteOpaqueExpr, qualifyExprF_literal] at ev ⊢
      cases ev
      exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _, .field _⟩
    | var x =>
      simp only [rewriteOpaqueExpr, qualifyExprF_var] at ev ⊢
      cases ev with
      | var hfound =>
        obtain ⟨vOrig, hfOrig, hval⟩ := envOpaqueRel_find? hEnv hfound
        exact ⟨vOrig, hOrig, .var hfOrig, Heap.Extends.refl _, Heap.Extends.refl _, hval⟩
    | neg e =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_neg] at ev ⊢
      cases ev with
      | neg ev1 hop =>
        obtain ⟨vOrig, hOrig1, evOrig, ext1, ext2, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.neg.sizeOf_spec] at hsz; omega) hsafe hEnv ev1
        cases hval with
        | field x =>
          simp only [evalNeg, Except.ok.injEq] at hop
          subst hop
          exact ⟨.field (-x), hOrig1, .neg evOrig rfl, ext1, ext2, .field (-x)⟩
        | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [evalNeg] at hop
        | opaqueVal _ _ _ _ ht1 _ _ =>
          exact False.elim (evalNeg_enum_false ht1 hop)
    | binary op l r =>
      simp only [exprOpaqueSafe, Bool.and_eq_true] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_binary] at ev ⊢
      cases ev with
      | binary evL evR hop =>
        obtain ⟨xOrig, hOrig1, evLOrig, extOpt1, extOrig1, hx⟩ :=
          ihE l (by simp only [Aiur.Generic.Expr.binary.sizeOf_spec] at hsz; omega) hsafe.1 hEnv evL
        have hEnv1 := envOpaqueRel_mono hBridge.rel_mono extOpt1 extOrig1 hEnv
        obtain ⟨yOrig, hOrig2, evROrig, extOpt2, extOrig2, hy⟩ :=
          ihE r (by simp only [Aiur.Generic.Expr.binary.sizeOf_spec] at hsz; omega) hsafe.2 hEnv1 evR
        have hx' := hx.mono hBridge.rel_mono extOpt2 extOrig2
        cases hx' with
        | field xv =>
          cases hy with
          | field yv =>
            have hopField : ∃ rv : F, rOpt = .field rv := by
              cases op <;> simp only [evalBinOp, Except.ok.injEq] at hop
              · exact ⟨_, hop.symm⟩
              · exact ⟨_, hop.symm⟩
              · exact ⟨_, hop.symm⟩
              · split at hop
                · cases hop
                · injection hop with hEq; exact ⟨_, hEq.symm⟩
            obtain ⟨rv, rfl⟩ := hopField
            exact ⟨.field rv, hOrig2, .binary evLOrig evROrig hop,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field rv⟩
          | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
            simp [evalBinOp] at hop
          | opaqueVal _ _ _ _ ht1 _ _ =>
            exact False.elim (evalBinOp_enum_right_false ht1 hop)
        | tuple _ _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [evalBinOp] at hop
        | opaqueVal _ _ _ _ ht1 _ _ =>
          exact False.elim (evalBinOp_enum_left_false ht1 hop)
    | tuple xs =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_tuple] at ev ⊢
      cases ev with
      | tuple ea =>
        obtain ⟨vsOrig, hOrig', eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.tuple.sizeOf_spec] at hsz; omega) hsafe hEnv ea
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp hvs
        exact ⟨.tuple vsOrig, hOrig', .tuple eaOrig, extOpt, extOrig, .tuple hlen hall⟩
    | array xs =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_array] at ev ⊢
      cases ev with
      | array ea =>
        obtain ⟨vsOrig, hOrig', eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.array.sizeOf_spec] at hsz; omega) hsafe hEnv ea
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp hvs
        exact ⟨.tuple vsOrig, hOrig', .array eaOrig, extOpt, extOrig, .tuple hlen hall⟩
    | «repeat» e n =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_repeat] at ev ⊢
      cases ev with
      | «repeat» ev1 =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp at hsz; omega) hsafe hEnv ev1
        refine ⟨.tuple (List.replicate n vOrig), hOrig1, .«repeat» evOrig, extOpt, extOrig,
          .tuple (by simp) (fun i hi => ?_)⟩
        simp only [List.getElem_replicate]
        exact hval
    | index e i =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_index] at ev ⊢
      cases ev with
      | index ev1 hpr =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.index.sizeOf_spec] at hsz; omega) hsafe hEnv ev1
        cases hval with
        | @tuple vs1 vs2 hlen hvs =>
          simp only [projectValue, pure, Except.pure] at hpr
          cases hget : vs1[i]? with
          | none => simp [hget] at hpr
          | some v =>
            simp only [hget, Except.ok.injEq] at hpr
            have hi : i < vs1.length := (List.getElem?_eq_some_iff.mp hget).1
            have hveq : vs1[i]'hi = rOpt := (List.getElem?_eq_some_iff.mp hget).2.trans hpr
            have hgetOrig : vs2[i]? = some (vs2[i]'(hlen ▸ hi)) := List.getElem?_eq_getElem (hlen ▸ hi)
            refine ⟨vs2[i]'(hlen ▸ hi), hOrig1, .index evOrig (by simp [projectValue, hgetOrig, pure, Except.pure]),
              extOpt, extOrig, hveq ▸ hvs i hi⟩
        | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [projectValue] at hpr
        | opaqueVal _ _ _ _ ht1 _ _ =>
          exact False.elim (projectValue_enum_false ht1 hpr)
    | project e i =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_project] at ev ⊢
      cases ev with
      | project ev1 hpr =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.project.sizeOf_spec] at hsz; omega) hsafe hEnv ev1
        cases hval with
        | @tuple vs1 vs2 hlen hvs =>
          simp only [projectValue, pure, Except.pure] at hpr
          cases hget : vs1[i]? with
          | none => simp [hget] at hpr
          | some v =>
            simp only [hget, Except.ok.injEq] at hpr
            have hi : i < vs1.length := (List.getElem?_eq_some_iff.mp hget).1
            have hveq : vs1[i]'hi = rOpt := (List.getElem?_eq_some_iff.mp hget).2.trans hpr
            have hgetOrig : vs2[i]? = some (vs2[i]'(hlen ▸ hi)) := List.getElem?_eq_getElem (hlen ▸ hi)
            refine ⟨vs2[i]'(hlen ▸ hi), hOrig1, .project evOrig (by simp [projectValue, hgetOrig, pure, Except.pure]),
              extOpt, extOrig, hveq ▸ hvs i hi⟩
        | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [projectValue] at hpr
        | opaqueVal _ _ _ _ ht1 _ _ =>
          exact False.elim (projectValue_enum_false ht1 hpr)
    | slice e a b =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_slice] at ev ⊢
      cases ev with
      | slice ev1 hsl =>
        obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.slice.sizeOf_spec] at hsz; omega) hsafe hEnv ev1
        cases hval with
        | @tuple vs1 vs2 hlen hvs =>
          simp only [sliceValue, pure, Except.pure] at hsl
          split at hsl
          · cases hsl
          · next hcond =>
            injection hsl with hEq; subst hEq
            have hcond' : ¬ (a > b.getD vs2.length || b.getD vs2.length > vs2.length) := by
              simpa [hlen] using hcond
            refine ⟨.tuple ((vs2.drop a).take (b.getD vs2.length - a)), hOrig1,
              .slice evOrig (by simp [sliceValue, hcond', bind, Except.bind, pure, Except.pure]),
              extOpt, extOrig, .tuple (by simp [hlen]) (fun i hi => ?_)⟩
            simp only [List.getElem_take, List.getElem_drop]
            have hi1 : a + i < vs1.length := by simp at hi; omega
            exact hvs (a + i) hi1
        | field _ | construct _ _ _ _ | ptr _ _ _ _ _ _ | opaquePtr _ _ _ _ _ _ _ =>
          simp [sliceValue] at hsl
        | opaqueVal _ _ _ _ ht1 _ _ =>
          exact False.elim (sliceValue_enum_false ht1 hsl)
    | construct nm targs ctor xs =>
      simp only [exprOpaqueSafe, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_construct] at ev ⊢
      cases ev with
      | construct ea =>
        obtain ⟨vsOrig, hOrig', eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.construct.sizeOf_spec] at hsz; omega) hsafe.2 hEnv ea
        obtain ⟨hlen, hall⟩ := list_forall2_iff_getElem.mp hvs
        have hInstEq : instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy)) =
            constructorName [] (qualifyTy (.named nm (targs.getD []))) := by
          cases targs <;> simp [instanceName, constructorName, qualifyTy,
            Aiur.Generic.Ty.subst_nil, Generic.Ty.toCore, Function.comp_def]
        have hNotOp := constructorName_not_opaque (specs := specs) (targs := targs.getD []) hsafe.1
        rw [← hInstEq] at hNotOp
        exact ⟨.construct _ ctor vsOrig, hOrig', .construct eaOrig, extOpt, extOrig,
          .construct (fun s hs => (hNotOp s hs).1) (fun s hs => (hNotOp s hs).2) hlen hall⟩
    | store e =>
      by_cases hEmp : ∃ nm targs ctor xs s, e = .construct nm targs ctor xs ∧
          specs.find? (·.enumName == nm) = some s
      · obtain ⟨nm, targs, ctor, xs, s, rfl, hfind⟩ := hEmp
        unfold exprOpaqueSafe at hsafe
        unfold rewriteOpaqueExpr at ev
        rw [hfind] at hsafe ev
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hsafe
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsafe
        have hsMem : s ∈ specs := List.mem_of_find?_eq_some hfind
        have hNmEq : s.enumName = nm := by
          have := List.find?_some hfind; simpa [beq_iff_eq] using this
        subst hNmEq
        simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at ev
        exact evalStoreEmpty_rewriteOpaque_backward hBridge hsMem ev
      · have hne : ∀ nm targs ctor xs s, e = .construct nm targs ctor xs →
            specs.find? (·.enumName == nm) = some s → False :=
          fun nm targs ctor xs s heq hf => hEmp ⟨nm, targs, ctor, xs, s, heq, hf⟩
        obtain ⟨hrew, hsEq⟩ := rewriteOpaqueExpr_store_of_not_empty hne
        rw [hrew, qualifyExprF_store] at ev
        rw [hsEq] at hsafe
        rw [qualifyExprF_store]
        cases ev with
        | store ev1 =>
          obtain ⟨vOrig, hOrig1, evOrig, extOpt, extOrig, hval⟩ :=
            ihE e (by simp only [Aiur.Generic.Expr.store.sizeOf_spec] at hsz; omega) hsafe hEnv ev1
          refine ⟨_, _, .store evOrig, ?_, ?_, store_opaqueValRel hBridge hval⟩
          · exact extOpt.trans (Heap.Extends.snoc _ _)
          · exact extOrig.trans (Heap.Extends.snoc hOrig1 vOrig)
    | load e =>
      simp [exprOpaqueSafe] at hsafe
    | hint t e ch =>
      simp only [exprOpaqueSafe, Bool.and_eq_true] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_hint] at ev ⊢
      cases ev with
      | hint evK hty =>
        obtain ⟨_, hOrig1, evOrig, extOpt, extOrig, _⟩ :=
          ihE e (by simp only [Aiur.Generic.Expr.hint.sizeOf_spec] at hsz; omega) hsafe.2 hEnv evK
        simp only [Aiur.Generic.Ty.subst_nil] at hty
        have ⟨htyOrig, hConstRel⟩ := hBridge.hint_typed t _ hsafe.1 hty
        exact ⟨_, hOrig1, .hint evOrig (by simpa only [Aiur.Generic.Ty.subst_nil] using htyOrig),
          extOpt, extOrig, hConstRel hOpt' hOrig1⟩
    | builtin op xs =>
      have hSafeList : exprOpaqueSafeList specs xs = true := by
        cases op <;> simp [exprOpaqueSafe] at hsafe <;> exact hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_builtin] at ev ⊢
      cases ev with
      | builtin ea happ =>
        obtain ⟨vsOrig, hOrig1, eaOrig, extOpt, extOrig, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.builtin.sizeOf_spec] at hsz; omega) hSafeList hEnv ea
        obtain ⟨rOrig, happOrig, hrRel⟩ := evalBuiltin_rewriteOpaque_backward hBridge hvs happ
        exact ⟨rOrig, hOrig1, .builtin eaOrig happOrig, extOpt, extOrig, hrRel⟩
    | letValue p val body =>
      rcases exprOpaqueSafe_letValue_inv hsafe with
        ⟨hpSafe, hValSafe, hBodySafe⟩ | ⟨x, e, arms, rfl, rfl, rfl, heSafe, hLoadArms⟩
      · simp only [rewriteOpaqueExpr, qualifyExprF_letValue] at ev ⊢
        cases ev with
        | letValue evVal hm evBody =>
          obtain ⟨vOrig, hOrig1, evValOrig, extOpt1, extOrig1, hvRel⟩ :=
            ihE val (by simp only [Aiur.Generic.Expr.letValue.sizeOf_spec] at hsz; omega) hValSafe hEnv evVal
          obtain ⟨bsOrig, hmOrig, hBsRel⟩ :=
            matchPattern_opaque_backward (wOrig := wOrig) p hpSafe hvRel hm
          have hEnv1 := envOpaqueRel_append hBsRel (envOpaqueRel_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
          obtain ⟨rOrig, hOrig2, evBodyOrig, extOpt2, extOrig2, hrRel⟩ :=
            ihE body (by simp only [Aiur.Generic.Expr.letValue.sizeOf_spec] at hsz; omega) hBodySafe hEnv1 evBody
          exact ⟨rOrig, hOrig2, .letValue evValOrig hmOrig evBodyOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
      · simp only [rewriteOpaqueExpr, qualifyExprF_letValue, qualifyExprF_load,
          qualifyExprF_matchValue, qualifyExprF_var] at ev ⊢
        cases ev with
        | letValue evVal hm evBody =>
          cases evVal with
          | load evPtr hld =>
            obtain ⟨pOrig, hOrig1, evPtrOrig, extOpt1, extOrig1, hpRel⟩ :=
              ihE e (by
                simp only [Aiur.Generic.Expr.letValue.sizeOf_spec,
                  Aiur.Generic.Expr.load.sizeOf_spec] at hsz; omega) heSafe hEnv evPtr
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            cases evBody with
            | matchValue evVar hsel evArm =>
              cases evVar with
              | var hfind =>
                simp only [List.cons_append, List.find?_cons, beq_self_eq_true,
                  Option.some.injEq, Prod.mk.injEq] at hfind
                obtain ⟨_, rfl⟩ := hfind
                cases hpRel with
                | @ptr _ tyOrig1 _ aOrig1 _ vOrig1 _ hOptAt hOrigAt hOptTy hOrigTy hv =>
                  obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
                  have hldOrig : loadValue hOrig1 (.ptr tyOrig1 aOrig1) = .ok vOrig1 := by
                    simp [loadValue, hOrigAt, hOrigTy]
                  have hArmsSafe := exprOpaqueSafeArms_of_loadArms hLoadArms
                  obtain ⟨b, bsOrig, hszArm, hbSafe, rfl, hselOrig, hBsRel⟩ :=
                    selectArm_opaque_backward (wOrig := wOrig) hv hArmsSafe hsel
                  have hPair := (fun {v1} (h1 : OpaqueValRel specs rel _ hOrig1 v1 vOrig1) =>
                    (⟨rfl, h1⟩ : (x, v1).1 = (x, vOrig1).1 ∧
                      OpaqueValRel specs rel _ hOrig1 (x, v1).2 (x, vOrig1).2)) hv
                  have hEnv1 : EnvOpaqueRel specs rel _ hOrig1 _ _ :=
                    List.Forall₂.cons hPair
                      (envOpaqueRel_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
                  have hEnv2 := envOpaqueRel_append hBsRel hEnv1
                  obtain ⟨rOrig, hOrig2, evArmOrig, extOpt2, extOrig2, hrRel⟩ :=
                    ihE b (by
                      simp only [Aiur.Generic.Expr.letValue.sizeOf_spec,
                        Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hbSafe hEnv2 evArm
                  have hmOrig : wOrig.matchPattern [] hOrig1 (qualifyPatF F (.bind x)) vOrig1 =
                      .ok (some [(x, vOrig1)]) := by
                    simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith]
                  exact ⟨rOrig, hOrig2,
                    .letValue (.load evPtrOrig hldOrig) hmOrig
                      (.matchValue (.var (by simp)) hselOrig evArmOrig),
                    extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
                | @opaquePtr s hs _ _ _ _ hOptAt _ hOptTy _ _ =>
                  obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
                  exact False.elim (selectArm_loadArms_opaque_false hs hOptTy hLoadArms hsel)
                | field _ | tuple _ _ | construct _ _ _ _ => simp [loadValue] at hld
                | opaqueVal _ _ _ _ ht1 _ _ =>
                  exact False.elim (loadValue_enum_false ht1 hld)
    | matchValue scrut arms =>
      rcases exprOpaqueSafe_matchValue_inv hsafe with
        ⟨hScrSafe, hArmsSafe⟩ | ⟨e, rfl, heSafe, hLoadArms⟩
      · simp only [rewriteOpaqueExpr, qualifyExprF_matchValue] at ev ⊢
        cases ev with
        | matchValue evScr hsel evArm =>
          obtain ⟨vOrig, hOrig1, evScrOrig, extOpt1, extOrig1, hvRel⟩ :=
            ihE scrut (by simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hScrSafe hEnv evScr
          obtain ⟨b, bsOrig, hszArm, hbSafe, rfl, hselOrig, hBsRel⟩ :=
            selectArm_opaque_backward (wOrig := wOrig) hvRel hArmsSafe hsel
          have hEnv1 := envOpaqueRel_append hBsRel (envOpaqueRel_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
          obtain ⟨rOrig, hOrig2, evArmOrig, extOpt2, extOrig2, hrRel⟩ :=
            ihE b (by simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hbSafe hEnv1 evArm
          exact ⟨rOrig, hOrig2, .matchValue evScrOrig hselOrig evArmOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
      · simp only [rewriteOpaqueExpr, qualifyExprF_matchValue, qualifyExprF_load] at ev ⊢
        cases ev with
        | matchValue evScr hsel evArm =>
          cases evScr with
          | load evPtr hld =>
            obtain ⟨pOrig, hOrig1, evPtrOrig, extOpt1, extOrig1, hpRel⟩ :=
              ihE e (by
                simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec,
                  Aiur.Generic.Expr.load.sizeOf_spec] at hsz; omega) heSafe hEnv evPtr
            cases hpRel with
            | @ptr _ tyOrig1 _ aOrig1 _ vOrig1 _ hOptAt hOrigAt hOptTy hOrigTy hv =>
              obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
              have hldOrig : loadValue hOrig1 (.ptr tyOrig1 aOrig1) = .ok vOrig1 := by
                simp [loadValue, hOrigAt, hOrigTy]
              have hArmsSafe := exprOpaqueSafeArms_of_loadArms hLoadArms
              obtain ⟨b, bsOrig, hszArm, hbSafe, rfl, hselOrig, hBsRel⟩ :=
                selectArm_opaque_backward (wOrig := wOrig) hv hArmsSafe hsel
              have hEnv1 := envOpaqueRel_append hBsRel (envOpaqueRel_mono hBridge.rel_mono extOpt1 extOrig1 hEnv)
              obtain ⟨rOrig, hOrig2, evArmOrig, extOpt2, extOrig2, hrRel⟩ :=
                ihE b (by simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hsz; omega) hbSafe hEnv1 evArm
              exact ⟨rOrig, hOrig2, .matchValue (.load evPtrOrig hldOrig) hselOrig evArmOrig,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
            | @opaquePtr s hs _ _ _ _ hOptAt _ hOptTy _ _ =>
              obtain rfl := loadValue_ptr_eq hOptAt hOptTy hld
              exact False.elim (selectArm_loadArms_opaque_false hs hOptTy hLoadArms hsel)
            | field _ | tuple _ _ | construct _ _ _ _ => simp [loadValue] at hld
            | opaqueVal _ _ _ _ ht1 _ _ =>
              exact False.elim (loadValue_enum_false ht1 hld)
    | call nm targs xs =>
      simp only [exprOpaqueSafe] at hsafe
      simp only [rewriteOpaqueExpr, qualifyExprF_call] at ev ⊢
      cases ev with
      | call hlt ea cal =>
        obtain ⟨vsOrig, hOrig1, eaOrig, extOpt1, extOrig1, hvs⟩ :=
          ihArgs xs (by simp only [Aiur.Generic.Expr.call.sizeOf_spec] at hsz; omega) hsafe hEnv ea
        set sym := instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy))
        cases hfind : prog.functions.find? (fun f => qualified f.name == sym) with
        | some f =>
          have hfMem : f ∈ prog.functions := List.mem_of_find?_eq_some hfind
          have hfSym : qualified f.name = sym := by
            have := List.find?_some hfind; simpa [beq_iff_eq] using this
          rw [← hfSym] at cal
          by_cases hb : boundNames.contains f.name
          · obtain ⟨rOrig, hOrig2, calOrig, extOpt2, extOrig2, hrRel⟩ :=
              hBridge.bound_backward f hfMem hb _ vsOrig _ hOrig1 rOpt hOpt' hvs cal.toEvalFn
            rw [hfSym] at calOrig
            exact ⟨rOrig, hOrig2, .call eaOrig calOrig,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
          · obtain ⟨rOrig, hOrig2, calOrig, extOpt2, extOrig2, hrRel⟩ :=
              ihCall _ hlt f hfMem hb _ vsOrig _ hOrig1 rOpt hOpt' hvs cal
            rw [hfSym] at calOrig
            exact ⟨rOrig, hOrig2, .call eaOrig calOrig,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
        | none =>
          have hNotProg : ∀ f ∈ prog.functions, qualified f.name ≠ sym := by
            intro f hf heq
            have hfalse := List.find?_eq_none.mp hfind f hf
            simp [heq] at hfalse
          obtain ⟨rOrig, hOrig2, calOrig, extOpt2, extOrig2, hrRel⟩ :=
            hBridge.ext_backward sym hNotProg _ vsOrig _ hOrig1 rOpt hOpt' hvs cal.toEvalFn
          exact ⟨rOrig, hOrig2, .call eaOrig calOrig,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, hrRel⟩
    | constructAs _ _ _ _ | record _ _ | update _ _ | member _ _ | global _ _ | control _ _ =>
      simp [exprOpaqueSafe] at hsafe

private theorem evalExprN_rewriteOpaque_backward {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    (depth : Nat)
    (ihCall : ∀ (d' : Nat), d' < depth → ∀ (f : Fn), f ∈ prog.functions →
      ¬ boundNames.contains f.name →
      ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
        List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) argsOpt argsOrig →
        EvalFnN wOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig)
    (e : Expr) (hsafe : exprOpaqueSafe specs e = true)
    {locOpt locOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hEnv : EnvOpaqueRel specs rel hOpt hOrig locOpt locOrig)
    (ev : EvalExprN wOpt depth [] locOpt (qualifyExprF F (rewriteOpaqueExpr specs e)) hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalExpr wOrig [] locOrig (qualifyExprF F e) hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig :=
  evalExprN_rewriteOpaque_backward_aux hBridge depth ihCall (sizeOf e) e (Nat.le_refl _) hsafe hEnv ev

/-- **Whole-Program Backward Simulation for Opaque Container Type Elimination
(`rewriteContainerTypesProgram`)**: any `EvalFn` derivation in `wOpt` for any function
`f ∈ prog.functions` on `OpaqueValRel`-related arguments simulates back to an `EvalFn`
derivation of `f` in `wOrig` producing `OpaqueValRel`-related results. -/
theorem rewriteContainerTypesProgram_backward {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    {f : Fn} (hf : f ∈ prog.functions)
    {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) argsOpt argsOrig)
    (ev : EvalFn wOpt (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn wOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig := by
  have hMain : ∀ (depth : Nat) (g : Fn), g ∈ prog.functions → ¬ boundNames.contains g.name →
      ∀ argsOpt argsOrig hOpt hOrig rOpt hOpt',
        List.Forall₂ (OpaqueValRel specs rel hOpt hOrig) argsOpt argsOrig →
        EvalFnN wOpt depth (qualified g.name) argsOpt hOpt rOpt hOpt' →
        ∃ rOrig hOrig',
          EvalFn wOrig (qualified g.name) argsOrig hOrig rOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
          OpaqueValRel specs rel hOpt' hOrig' rOpt rOrig := by
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ih =>
      intro g hg hnb argsOpt argsOrig hOpt hOrig rOpt hOpt' hArgs evN
      obtain ⟨_, hPlain, hSafe, hOptHas, hOrigHas⟩ := hBridge.nonbound_safe g hg hnb
      have hPlainOpt : isPlainExpr (qualifyExprF F (rewriteOpaqueFn specs g).body) = true := by
        rw [isPlainExpr_qualifyExprF]
        exact rewriteOpaqueExpr_plain specs g.body hPlain
      obtain ⟨hlenOpt, evBody⟩ := evalFnN_plain_inv hOptHas hPlainOpt evN
      have hEnv : EnvOpaqueRel specs rel hOpt hOrig
          ((g.params.map Prod.fst).zip argsOpt) ((g.params.map Prod.fst).zip argsOrig) :=
        envOpaqueRel_zip hArgs
      obtain ⟨rOrig, hOrig', evBodyOrig, extOpt, extOrig, hrRel⟩ :=
        evalExprN_rewriteOpaque_backward hBridge depth ih g.body hSafe hEnv evBody
      have hlenOrig : argsOrig.length = (g.params.map Prod.fst).length := by
        simpa [hArgs.length_eq] using hlenOpt
      exact ⟨rOrig, hOrig', .intro (hOrigHas argsOrig hlenOrig) evBodyOrig,
        extOpt, extOrig, hrRel⟩
  by_cases hb : boundNames.contains f.name
  · exact hBridge.bound_backward f hf hb argsOpt argsOrig hOpt hOrig rOpt hOpt' hRelArgs ev
  · obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    exact hMain depth f hf hb argsOpt argsOrig hOpt hOrig rOpt hOpt' hRelArgs evN

/-- **Certified public-entrypoint specialization of `rewriteContainerTypesProgram_backward`**:
for any field-input, field-output entrypoint `f ∈ prog.functions` (such as `main0`),
every `EvalFn` derivation on `wOpt` produces the **bit-exact same field result** in `wOrig`. -/
theorem rewriteContainerTypesProgram_backward_fields {prog : Aiur.Generic.Program Nat}
    {specs : List OpaqueContainerSpec} {boundNames : List String}
    {wOpt wOrig : World F}
    {rel : (s : OpaqueContainerSpec) → s ∈ specs →
      Heap F → Heap F → SourceValue F → SourceValue F → Prop}
    (hBridge : OpaqueContainerWorldBridge prog specs boundNames wOpt wOrig rel)
    {f : Fn} (hf : f ∈ prog.functions)
    {xs : List F} {hOpt hOrig : Heap F} {y : F} {hOpt' : Heap F}
    (ev : EvalFn wOpt (qualified f.name) (xs.map Value.field) hOpt (.field y) hOpt') :
    ∃ hOrig',
      EvalFn wOrig (qualified f.name) (xs.map Value.field) hOrig (.field y) hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' := by
  have hArgs : ∀ (ys : List F),
      List.Forall₂ (OpaqueValRel specs rel hOpt hOrig)
        (ys.map Value.field) (ys.map Value.field) := by
    intro ys
    induction ys with
    | nil => exact .nil
    | cons x _ ih => exact .cons (.field x) ih
  obtain ⟨rOrig, hOrig', evO, extOpt, extOrig, hrRel⟩ :=
    rewriteContainerTypesProgram_backward hBridge hf (hArgs xs) ev
  obtain rfl := hrRel.field_inv
  exact ⟨hOrig', evO, extOpt, extOrig⟩

end OpaqueContainerBackward

/-! ## Section 7: Linker Elaboration Smoke Check & Kernel-Checked Axiom Fences -/

/-- Goldilocks smoke test exercising `lowerContainerPrimProgram` across:
- fail-closed rejection of `Obj` / `&Obj` / `&Prog::Obj`,
- unboxed (`MyList`) and pointer-boxed (`&MyBoxList`) monomorphic value lists with both `(xs, i)`
  and `(i, xs)` argument orders (`idxLookup`),
- opaque boxed `&MyAddrNatTrie → &ContainerPrim::RadixNode<Field>` (2-arg `addrFindOrDefault`,
  `addrInsert`, `.empty` allocation rewrite, and pruning of dead pattern-matching `*Aux` helper),
- opaque boxed `&MyIdxBoxTree → &ContainerPrim::Idx16Node<&Box>` (`idx16Get` / `idx16Set`),
- opaque boxed `&MyIdxBoolTree → &ContainerPrim::Idx16Node<Field>` (2-arg `idx16Set` + 2-ctor `MyBool`),
- fail-closed rejection of value reps mentioning the opaque `UInt8::U8` (`Bytes::Stream`,
  `Bytes::AddressRef`, `&[UInt8::U8; 32]`),
verified end-to-end through `Aiur.Modules.prepare`, `World.checkFunctions`, and
`checkContainerPrimBaseFns` / `Functions`. -/
def smokeCheckContainerPrimLink : String :=
  if isMonoValTy (.named "Obj" []) || isMonoValTy (.ptr (.named "Obj" [])) ||
      isMonoValTy (.ptr (.named "Prog::Obj" [])) then
    "fail: Obj not rejected"
  else if isMonoValTy (.named "Bytes::Stream" []) || isMonoValTy (.named "Bytes::AddressRef" []) ||
      isMonoValTy (.ptr (.array (.named "UInt8::U8" []) 32)) then
    "fail: UInt8::U8 value rep not rejected"
  else
    let boxPtrTy : Lower.Ty := .ptr (.named "Box" [])
    let antPtrTy : Lower.Ty := .ptr (.named "MyAddrNatTrie" [])
    let ixbPtrTy : Lower.Ty := .ptr (.named "MyIdxBoxTree" [])
    let ixfPtrTy : Lower.Ty := .ptr (.named "MyIdxBoolTree" [])
    let enums : List Aiur.Generic.EnumDecl :=
      [ { name := "Box", typeParams := []
          constructors := [{ name := "Mk", fields := [.field] }] }
      , { name := "MyBool", typeParams := []
          constructors :=
            [ { name := "False", fields := [] }
            , { name := "True", fields := [] } ] }
      , { name := "MyList", typeParams := []
          constructors :=
            [ { name := "Nil", fields := [] }
            , { name := "Cons", fields := [boxPtrTy, .ptr (.named "MyList" [])] } ] }
      , { name := "MyBoxList", typeParams := []
          constructors :=
            [ { name := "Nil", fields := [] }
            , { name := "Cons", fields := [boxPtrTy, .ptr (.named "MyBoxList" [])] } ] }
      , { name := "MyOpt", typeParams := []
          constructors :=
            [ { name := "None", fields := [] }
            , { name := "Some", fields := [boxPtrTy] } ] }
      , { name := "Digest8", typeParams := []
          constructors := [{ name := "Mk", fields := List.replicate 8 .field }] }
      , { name := "MyAddrNatTrie", typeParams := []
          constructors :=
            [ { name := "Empty", fields := [] }
            , { name := "Leaf", fields := [.named "Digest8" [], .field] } ] }
      , { name := "MyIdxBoxTree", typeParams := []
          constructors :=
            [ { name := "Empty", fields := [] }
            , { name := "Node", fields := [.named "MyOpt" [], ixbPtrTy] } ] }
      , { name := "MyIdxBoolTree", typeParams := []
          constructors :=
            [ { name := "Empty", fields := [] }
            , { name := "Node", fields := [.named "MyBool" [], ixfPtrTy] } ] } ]
    let rawFns : List Fn :=
      [ { name := "t_lookup", params := [("xs", .named "MyList" []), ("i", .field)]
          result := .named "MyOpt" [], isInline := false
          body := .construct "MyOpt" (some []) "None" [] }
      , { name := "tb_lookup", params := [("i", .field), ("xs", .ptr (.named "MyBoxList" []))]
          result := .named "MyOpt" [], isInline := false
          body := .construct "MyOpt" (some []) "None" [] }
      , { name := "ant_lookup_aux", params := [("t", antPtrTy)]
          result := .field, isInline := false
          body := matchE (.load (vE "t"))
            [ (.construct (.named "MyAddrNatTrie" []) "Empty" [], litE 0)
            , (.construct (.named "MyAddrNatTrie" []) "Leaf" [.wildcard, .bind "v"], vE "v") ] }
      , { name := "ant_lookup", params := [("t", antPtrTy), ("k", .named "Digest8" [])]
          result := .field, isInline := false
          body := callE "ant_lookup_aux" [vE "t"] }
      , { name := "ant_insert", params := [("t", antPtrTy), ("k", .named "Digest8" []), ("v", .field)]
          result := antPtrTy, isInline := false
          body := vE "t" }
      , { name := "ixb_lookup", params := [("t", ixbPtrTy), ("i", .field)]
          result := .ptr (.named "MyOpt" []), isInline := false
          body := .store (.construct "MyOpt" (some []) "None" []) }
      , { name := "ixb_insert", params := [("t", ixbPtrTy), ("i", .field), ("v", boxPtrTy)]
          result := ixbPtrTy, isInline := false
          body := vE "t" }
      , { name := "ixf_lookup", params := [("t", ixfPtrTy), ("i", .field)]
          result := .named "MyBool" [], isInline := false
          body := .construct "MyBool" (some []) "False" [] }
      , { name := "ixf_insert", params := [("t", ixfPtrTy), ("i", .field)]
          result := ixfPtrTy, isInline := false
          body := vE "t" }
      , { name := "main0"
          params := [("k0", .field), ("v", .field)]
          result := .field, isInline := false
          body :=
            letE "gh" (.hint (.named "Box" []) (vE "k0") "guess_box") <|
            letE "gv" (matchE (vE "gh")
              [ (.construct (.named "Box" []) "Mk" [.bind "x"], vE "x") ]) <|
            letE "b" (.store (.construct "Box" (some []) "Mk" [vE "v"])) <|
            letE "xs" (.construct "MyList" (some []) "Cons"
              [vE "b", .store (.construct "MyList" (some []) "Nil" [])]) <|
            letE "bxs" (.store (.construct "MyBoxList" (some []) "Cons"
              [vE "b", .store (.construct "MyBoxList" (some []) "Nil" [])])) <|
            letE "o1" (callE "t_lookup" [vE "xs", litE 0]) <|
            letE "o2" (callE "tb_lookup" [litE 0, vE "bxs"]) <|
            letE "b1" (matchE (vE "o1")
              [ (.construct (.named "MyOpt" []) "None" [], vE "b")
              , (.construct (.named "MyOpt" []) "Some" [.bind "z"], vE "z") ]) <|
            letE "b2" (matchE (vE "o2")
              [ (.construct (.named "MyOpt" []) "None" [], vE "b1")
              , (.construct (.named "MyOpt" []) "Some" [.bind "z"], vE "z") ]) <|
            letE "dg" (.construct "Digest8" (some []) "Mk"
              [vE "k0", litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]) <|
            letE "ant0" (.store (.construct "MyAddrNatTrie" (some []) "Empty" [])) <|
            letE "ant1" (callE "ant_insert" [vE "ant0", vE "dg", vE "v"]) <|
            letE "r1" (callE "ant_lookup" [vE "ant1", vE "dg"]) <|
            letE "ixb0" (.store (.construct "MyIdxBoxTree" (some []) "Empty" [])) <|
            letE "ixb1" (callE "ixb_insert" [vE "ixb0", litE 7, vE "b2"]) <|
            letE "r3" (matchE (.load (callE "ixb_lookup" [vE "ixb1", litE 7]))
              [ (.construct (.named "MyOpt" []) "None" [], litE 0)
              , (.construct (.named "MyOpt" []) "Some" [.bind "p"],
                 matchE (.load (vE "p"))
                   [ (.construct (.named "Box" []) "Mk" [.bind "out"], vE "out") ]) ]) <|
            letE "ixf0" (.store (.construct "MyIdxBoolTree" (some []) "Empty" [])) <|
            letE "ixf1" (callE "ixf_insert" [vE "ixf0", litE 3]) <|
            letE "r4" (matchE (callE "ixf_lookup" [vE "ixf1", litE 3])
              [ (.construct (.named "MyBool" []) "False" [], litE 0)
              , (.construct (.named "MyBool" []) "True" [], litE 1) ]) <|
            .binary .add
              (.binary .add (vE "gv") (vE "r1"))
              (.binary .add (vE "r3") (vE "r4")) } ]
    let lp0 : LoweredProgram :=
      { program := { enums, functions := rawFns }
        tier := FieldLower.computeTier rawFns
        exportReps := [.nat natLimit]
        demand := {}
        cert := {} }
    let cfg : ContainerPrimConfig :=
      { bindings :=
          [ { fnName := "t_lookup", op := .idxLookup, valTy := boxPtrTy, canInline := false }
          , { fnName := "tb_lookup", op := .idxLookup, valTy := boxPtrTy, canInline := false }
          , { fnName := "ant_lookup", op := .addrFindOrDefault, valTy := .field, canInline := false }
          , { fnName := "ant_insert", op := .addrInsert, valTy := .field, canInline := false }
          , { fnName := "ixb_lookup", op := .idx16Get, valTy := boxPtrTy, canInline := false }
          , { fnName := "ixb_insert", op := .idx16Set, valTy := boxPtrTy, canInline := false }
          , { fnName := "ixf_lookup", op := .idx16Get, valTy := .field, canInline := false }
          , { fnName := "ixf_insert", op := .idx16Set, valTy := .field, canInline := false } ]
        enums := enums }
    let lp' := lowerContainerPrimProgram cfg lp0
    let fns' := lp'.program.functions
    let enums' := lp'.program.enums
    if enums'.any (fun e => e.name == "MyAddrNatTrie" ||
        e.name == "MyIdxBoxTree" || e.name == "MyIdxBoolTree") then
      "fail: opaque enums not eliminated"
    else if fns'.any (fun f => f.name == "ant_lookup_aux") then
      "fail: dead aux not pruned"
    else if !usesContainerPrimLibrary fns' then "fail: usesContainerPrimLibrary"
    else if !fns'.all (fun f => isPlainExpr f.body) then "fail: not plain"
    else
      let progMod : Aiur.Modules.Program Nat :=
        { modules := [{ name := moduleName
                        body := .definitions { program := lp'.program } }] }
      let prog : Aiur.Modules.Program GLF :=
        (((((Aiur.Library.U8.templates.append Aiur.Library.Option.declarations).append
            Aiur.Library.List.declarations).append
            Aiur.Library.Bytes.declarations).append containerPrimModule).append progMod).toField _
      match Aiur.Modules.prepare prog ["Prog::main0"] with
      | .error e => s!"prepare_error: {e}"
      | .ok prep =>
        if !World.checkFunctions prep.environment.source lp'.program then
          s!"fail: checkFunctions {reprStr (World.failing prep.environment.source lp'.program)}"
        else if ContainerPrimSpec.checkContainerPrimBaseFns prep.environment.source &&
            ContainerPrimSpec.checkContainerPrimFunctions prep.environment.source then "ok"
        else "fail: world check"

#guard smokeCheckContainerPrimLink == "ok"

/-! ### Negative Controls for Opaque Container Safety (`S5-12`) -/

private def negCtrlSpecA : OpaqueContainerSpec :=
  { enumName := "TrieA", emptyCtor := "Empty", kind := .radixMap, valTy := .field }

private def negCtrlSpecB : OpaqueContainerSpec :=
  { enumName := "TrieB", emptyCtor := "Empty", kind := .radixMap, valTy := .field }

-- 1. Standalone `.load` on an opaque container variable is rejected.
#guard exprOpaqueSafe [negCtrlSpecA] (.load (vE "t")) == false

-- 2. `.load` matched by a wildcard or variable bind is rejected (would expose unboxed opaque value).
#guard exprOpaqueSafe [negCtrlSpecA]
  (matchE (.load (vE "t")) [(.wildcard, litE 0)]) == false
#guard exprOpaqueSafe [negCtrlSpecA]
  (matchE (.load (vE "t")) [(.bind "v", litE 0)]) == false
#guard exprOpaqueSafe [negCtrlSpecA]
  (letE "v" (.load (vE "t")) (matchE (vE "v") [(.wildcard, litE 0)])) == false

-- 3. `.builtin .ptrEq` and `.assertEq` over `.load` are rejected.
#guard exprOpaqueSafe [negCtrlSpecA]
  (.builtin .ptrEq [vE "t1", vE "t2"]) == false
#guard exprOpaqueSafe [negCtrlSpecA]
  (.builtin (.assertEq { message := some "eq" }) [.load (vE "t1"), .load (vE "t2")]) == false

-- 4. Guarded `.load` immediately destructured by non-opaque constructors stays accepted.
#guard exprOpaqueSafe [negCtrlSpecA]
  (matchE (.load (vE "p"))
    [(.construct (.named "Box" []) "Mk" [.bind "x"], vE "x")]) == true

-- 5. Duplicate `targetCoreEnum` (`TrieA` and `TrieB` both targeting `RadixNode<Field>`) is deduplicated.
#guard (dedupTargetCoreEnums [negCtrlSpecA, negCtrlSpecB]).length == 1
#guard ((dedupTargetCoreEnums [negCtrlSpecA, negCtrlSpecB]).map (·.targetCoreEnum)).Nodup

-- 6. Fixed-point preview filtering: dropping unsafe `TrieA` restores reachability of `helper`,
--    which performs `.ptrEq` on `TrieB`, so `filterGoodOpaqueSpecs` rejects BOTH `TrieA` and `TrieB`.
private def negCtrlFixpointRejected : Bool :=
  let trieATy : Lower.Ty := .ptr (.named "TrieA" [])
  let trieBTy : Lower.Ty := .ptr (.named "TrieB" [])
  let enums : List Aiur.Generic.EnumDecl :=
    [ { name := "Digest8", typeParams := []
        constructors := [{ name := "Mk", fields := List.replicate 8 .field }] }
    , { name := "TrieA", typeParams := []
        constructors :=
          [ { name := "Empty", fields := [] }
          , { name := "Leaf", fields := [.named "Digest8" [], .field] } ] }
    , { name := "TrieB", typeParams := []
        constructors :=
          [ { name := "Empty", fields := [] }
          , { name := "Node", fields := [.field, trieBTy] } ] } ]
  let fns : List Fn :=
    [ { name := "unsafe_helper", params := [("b", trieBTy)], result := .field, isInline := false
        body := .builtin .ptrEq [vE "b", vE "b"] }
    , { name := "a_lookup", params := [("a", trieATy), ("k", .named "Digest8" [])]
        result := .field, isInline := false
        body := callE "unsafe_helper" [.store (.construct "TrieB" (some []) "Empty" [])] }
    , { name := "b_get", params := [("b", trieBTy), ("i", .field)]
        result := .field, isInline := false
        body := litE 0 }
    , { name := "main0", params := [("a", trieATy), ("k", .named "Digest8" [])]
        result := .field, isInline := false
        body :=
          letE "b0" (.store (.construct "TrieB" (some []) "Empty" [])) <|
          .binary .add (callE "a_lookup" [vE "a", vE "k"]) (callE "b_get" [vE "b0", litE 0]) } ]
  let active : List ContainerPrimBinding :=
    [ { fnName := "a_lookup", op := .addrFindOrDefault, valTy := .field, canInline := false }
    , { fnName := "b_get", op := .idx16Get, valTy := .field, canInline := false } ]
  let prog : Aiur.Generic.Program Nat := { enums, functions := fns }
  let specA : OpaqueContainerSpec :=
    { enumName := "TrieA", emptyCtor := "Empty", kind := .radixMap, valTy := .field }
  let specB : OpaqueContainerSpec :=
    { enumName := "TrieB", emptyCtor := "Empty", kind := .idx16Table, valTy := .field }
  -- Under `[specA, specB]`, `a_lookup` is rewritten away so `unsafe_helper` is pruned and `specB`
  -- looks safe, while `specA` fails because `main0` takes `a : &TrieA`.
  -- Fixed-point re-filtering with `[specB]` restores `unsafe_helper`, catching `.ptrEq` on `TrieB`!
  (filterGoodOpaqueSpecs active false prog ["main0"] [specA, specB]).isEmpty

#guard negCtrlFixpointRejected == true

section AxiomFences

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.dedupTargetCoreEnums_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dedupTargetCoreEnums_nodup

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.filterGoodOpaqueSpecs_target_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filterGoodOpaqueSpecs_target_nodup

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.eval_dataValListToList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_dataValListToList_sound

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.eval_listToDataValList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_listToDataValList_sound

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.lowerContainerPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerContainerPrimOps_plain

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.rewriteContainerTypesProgram_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteContainerTypesProgram_plain

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.evalFn_containerPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_containerPrimOp_sound

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.lowerContainerPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerContainerPrimOps_backward

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.rewriteContainerTypesProgram_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteContainerTypesProgram_backward

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.rewriteContainerTypesProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteContainerTypesProgram_backward_fields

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

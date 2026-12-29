import IxCCAiur.Lower
import IxCCAiur.Schedule
import IxCCAiur.PolyShapeInfer
import IxCC.Fir.Shape
import IxCC.Fir.ShapeInfer

/-! # Typed Representations, Free-Variable Analysis & Demand Linking (`IxCCAiur.TypedRep`)

Maps a checked `IxCC.Fir.Shape.ShapeCert` to compact, unboxed Formal Aiur
representations (`Rep`), computes exact transitive free variables for join
points, classifies which library tiers (`none`, `byte256`, `u32`, `u64`) and
auxiliary enums (`Obj`, `Bytes`) a `Fir.Program` actually requires, and
decides sharing-aware `Function.isInline` flags from `CircuitSchedule`.

Nothing in this file is trusted: `TypedBackward` proves backward simulation for
every lowered program regardless of how `ShapeCert` or `CircuitSchedule` was
produced. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedRep

open IxCC.Fir
open IxCC.Key
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.AiurBackend.Lower (Ty natLimit natDigits ctorNameOf objName bytesName objTy bytesTy)
open IxCC.AiurBackend.Schedule (CircuitSchedule InlinePolicy RangeCheckMode)

/-! ## Concrete Aiur Representation per `Shape` -/

/-- The lowered Aiur representation of a `Fir` value. -/
inductive Rep where
  /-- Erased / irrelevant value: lowered to `()` (0 field columns). -/
  | irr
  /-- Small natural `< bound` (with `bound ≤ natLimit`): lowered to raw `Field` (1 column). -/
  | nat (bound : Nat)
  /-- 8-bit word `< 256`: lowered to raw `Field` (1 column). -/
  | w8
  /-- 16-bit word `< 65536`: lowered to raw `Field` (1 column). -/
  | w16
  /-- 32-bit word `< 2^32`: lowered to `UInt32::U32` (`[UInt8::U8; 4]`, 4 checked bytes). -/
  | w32
  /-- 64-bit word `< 2^64`: lowered to `UInt64::U64` (`[UInt8::U8; 8]`, 8 checked bytes). -/
  | w64
  /-- Dedicated nullary enumeration `E<ind>` (1 column tag, 0 payload). -/
  | enum (ind : Src.CId)
  /-- Dedicated per-inductive enum `D<d>` (unboxed non-recursive fields, `&D<d>` on cycles). -/
  | data (d : Nat)
  /-- Universal fallback `Obj` (for `.any`, closures `.fn`, strings, heterogeneous values). -/
  | obj
  deriving DecidableEq, Repr, Inhabited

/-- Dedicated Aiur enum name for a `ShapeCert` enumeration `ind`. -/
def enumName (ind : Src.CId) : String := String.ofList ('E' :: natDigits ind)

/-- Dedicated Aiur enum name for a `ShapeCert` data entry `d`. -/
def dataName (d : Nat) : String := String.ofList ('D' :: natDigits d)

def enumQName (ind : Src.CId) : String := Lower.qualified (enumName ind)
def dataQName (d : Nat) : String := Lower.qualified (dataName d)

def u8Ty : Ty := .named "UInt8::U8" []
def u32Ty : Ty := .named "UInt32::U32" []
def u64Ty : Ty := .named "UInt64::U64" []

/-- The Formal Aiur type of a `Rep`. -/
def Rep.aiurTy : Rep → Ty
  | .irr => .tuple []
  | .nat _ => .field
  | .w8 => .field
  | .w16 => .field
  | .w32 => u32Ty
  | .w64 => u64Ty
  | .enum ind => .named (enumName ind) []
  | .data d => .named (dataName d) []
  | .obj => objTy

/-- Whether `r` is stored as a single raw `Field` holding a `< natLimit` natural. -/
def Rep.isFieldNat : Rep → Bool
  | .nat _ | .w8 | .w16 => true
  | _ => false

/-- Upper bound `b ≤ natLimit` guaranteed for a field-natural `Rep`. -/
def Rep.fieldBound : Rep → Nat
  | .nat b => min b natLimit
  | .w8 => 256
  | .w16 => 65536
  | _ => natLimit

/-- Whether a `ShapeCert` enumeration `ind` is usable as a dedicated Aiur enum:
present, non-empty, and every listed key is in `P.ctors` with arity 0. -/
def validEnum (P : Program) (cert : ShapeCert) (ind : Src.CId) : Bool :=
  match cert.enum? ind with
  | some ks =>
    !ks.isEmpty && ks.all fun k =>
      match Lower.ctorEntry? P k with
      | some (_, e) => e.arity == 0
      | none => false
  | none => false

/-- Whether a `ShapeCert` data entry `d` is usable as a dedicated Aiur enum:
present, non-empty, and every listed constructor matches `P.ctors` in arity. -/
def validData (P : Program) (cert : ShapeCert) (d : Nat) : Bool :=
  match cert.data? d with
  | some D =>
    !D.ctors.isEmpty && D.ctors.all fun (k, fl) =>
      match Lower.ctorEntry? P k with
      | some (_, e) => e.arity == fl.length
      | none => false
  | none => false

/-- Program-level feature scan over a `Fir.Program` to drive demand-based library
linking, `UInt32` representation choice, and `Obj`/`Bytes` pruning. -/
structure Features where
  usesPrim : List Lam.Prim := []
  usesStr : Bool := false
  usesW8 : Bool := false
  usesW16 : Bool := false
  usesW32 : Bool := false
  usesW64 : Bool := false
  usesBitwiseNat : Bool := false
  usesDivMod : Bool := false
  usesMul : Bool := false
  usesSubCmp : Bool := false
  usesAdd : Bool := false
  deriving Repr, Inhabited

private def recordArg (a : Arg) (f : Features) : Features :=
  match a with
  | .lit (.str _) => { f with usesStr := true }
  | _ => f

private def recordArgs (as : List Arg) (f : Features) : Features :=
  as.foldl (fun acc a => recordArg a acc) f

private def recordPrim (op : Lam.Prim) (f : Features) : Features :=
  let f := if f.usesPrim.contains op then f else { f with usesPrim := op :: f.usesPrim }
  match op with
  | .natAdd => { f with usesAdd := true }
  | .natSub | .natBle | .natBlt => { f with usesSubCmp := true }
  | .natMul | .natPow => { f with usesMul := true }
  | .natDiv | .natMod | .natGcd | .natShl | .natShr => { f with usesDivMod := true }
  | .natLand | .natLor | .natXor => { f with usesBitwiseNat := true }
  | .word w _ =>
    match w with
    | .w8 => { f with usesW8 := true }
    | .w16 => { f with usesW16 := true }
    | .w32 => { f with usesW32 := true }
    | .w64 => { f with usesW64 := true }
  | _ => f

mutual

private def scanCode (f : Features) : Code → Features
  | .bind _ r k =>
    let f1 := match r with
      | .arg a => recordArg a f
      | .ctor _ as => recordArgs as f
      | .proj .. => f
      | .prim op as => recordPrim op (recordArgs as f)
      | .call _ as => recordArgs as f
    scanCode f1 k
  | .jp _ _ _ b k => scanCode (scanCode f b) k
  | .jmp _ as | .tcall _ as => recordArgs as f
  | .case _ alts d => scanOpt (scanAlts f alts) d
  | .ret a => recordArg a f
  | .trap => f

private def scanAlts (f : Features) : List Alt → Features
  | [] => f
  | .mk _ b :: rest => scanAlts (scanCode f b) rest

private def scanOpt (f : Features) : Option Code → Features
  | none => f
  | some c => scanCode f c

end

/-- Scan a complete `Fir.Program` for used primitives and literals. -/
def scanFeatures (P : Program) : Features :=
  P.funList.foldl (fun acc (_, fd) => scanCode acc fd.body) {}

/-- Choose the `Rep` for a `Shape` under `(P, cert, feat)`.
* `.irr` → `.irr` (`()`, 0 columns)
* `.word .w8/.w16/.w32/.w64` → `.w8/.w16/.w32/.w64`
* `.natLt b`:
  - `b == 2^32` when `feat.usesW32` → `.w32` (`UInt32::U32`, native BLAKE3 layout)
  - `b ≤ natLimit` → `.nat b` (1-column raw `Field`, interval-tracked!)
  - `b ≤ 2^64` → `.w64` (`UInt64::U64`, full 64-bit range!)
  - otherwise → `.nat natLimit`
* `.nat` → `.nat natLimit`
* `.enum ind` (valid) → `.enum ind` (1-column tag)
* `.data d` (valid) → `.data d` (unboxed non-recursive fields)
* everything else → `.obj`. -/
def repOf (P : Program) (cert : ShapeCert) (feat : Features) : Shape → Rep
  | .irr => .irr
  | .word .w8 => .w8
  | .word .w16 => .w16
  | .word .w32 => .w32
  | .word .w64 => .w64
  | .natLt b =>
    if feat.usesW32 && b == 2 ^ 32 then .w32
    else if feat.usesW64 && b == 2 ^ 64 then .w64
    else if b ≤ natLimit then .nat b
    else .nat natLimit
  | .nat => .nat natLimit
  | .enum ind => if validEnum P cert ind then .enum ind else .obj
  | .data d => if validData P cert d then .data d else .obj
  | _ => .obj

/-- Collect unvisited `.data` neighbors of `fl`, returning `none` immediately if
`target` is reached, or `some (visited', stack')` otherwise. -/
private def dataCanReachFields (cert : ShapeCert) (P : Program) (feat : Features)
    (target : Nat) :
    List Shape → IxCC.Src.NatSet → List Nat → Option (IxCC.Src.NatSet × List Nat)
  | [], visited, stack => some (visited, stack)
  | s :: rest, visited, stack =>
    match repOf P cert feat s with
    | .data next =>
      if next == target then none
      else if visited.contains next then
        dataCanReachFields cert P feat target rest visited stack
      else
        dataCanReachFields cert P feat target rest
          (IxCC.Src.NatSet.insert visited next) (next :: stack)
    | _ => dataCanReachFields cert P feat target rest visited stack

private def dataCanReachCtors (cert : ShapeCert) (P : Program) (feat : Features)
    (target : Nat) :
    List (CtorKey × List Shape) → IxCC.Src.NatSet → List Nat →
      Option (IxCC.Src.NatSet × List Nat)
  | [], visited, stack => some (visited, stack)
  | (_, fl) :: rest, visited, stack =>
    match dataCanReachFields cert P feat target fl visited stack with
    | none => none
    | some (visited', stack') => dataCanReachCtors cert P feat target rest visited' stack'

private def dataCanReachWork (cert : ShapeCert) (P : Program) (feat : Features)
    (target : Nat) : Nat → IxCC.Src.NatSet → List Nat → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, visited, cur :: rest =>
    match cert.data? cur with
    | none => dataCanReachWork cert P feat target fuel visited rest
    | some D =>
      match dataCanReachCtors cert P feat target D.ctors visited rest with
      | none => true
      | some (visited', stack') => dataCanReachWork cert P feat target fuel visited' stack'

/-- O(V + E) reachability between `DataDecl` entries in `cert.datas` for cycle breaking.
Uses pure structural recursion and `IxCC.Src.NatSet` (zero `Classical.choice`). -/
private def dataCanReach (cert : ShapeCert) (P : Program) (feat : Features)
    (start target : Nat) : Bool :=
  if start == target then true
  else
    dataCanReachWork cert P feat target (cert.datas.length + 1)
      (IxCC.Src.NatSet.insert .leaf start) [start]

/-- Number of constructors of `cert.datas[d]` (0 if absent). -/
private def dataCtorCount (cert : ShapeCert) (d : Nat) : Nat :=
  match cert.data? d with
  | some D => D.ctors.length
  | none => 0

/-- Whether `DataDecl` `d` lies on a ≥1-step directed cycle through `.data` fields. -/
def dataIsCyclic (P : Program) (cert : ShapeCert) (feat : Features) (d : Nat) : Bool :=
  match cert.data? d with
  | none => false
  | some D =>
    D.ctors.any fun (_, fl) =>
      fl.any fun sh =>
        match repOf P cert feat sh with
        | .data next => dataCanReach cert P feat next d
        | _ => false

private def isExportParamData (P : Program) (cert : ShapeCert) (feat : Features) (d : Nat) : Bool :=
  P.exports.any fun fid =>
    match P.fun? fid with
    | some fd => fd.params.any fun (v, _) => repOf P cert feat ((cert.fn fid).var v) == .data d
    | none => false

/-- Exclusion for 2-constructor byte/limb list data types (`ByteList`, `DataLimbList`)
matched as unboxed `.named nm []` by `CompressionIntrinsics` / `KernelPrimLink`.
Boxed `.obj` head/tail and `.w16` elements are only kept unboxed for direct export
parameters (required by `AggrEnvelope`), so internal `List Any` / `List UInt16` /
`List UInt64` lists in `IxVM` are pointer-boxed. -/
def isIntrinsicListDecl (P : Program) (cert : ShapeCert) (feat : Features)
    (d : Nat) (D : IxCC.Shape.DataDecl CtorKey) : Bool :=
  let allowObj := isExportParamData P cert feat d
  let isElem : Rep → Bool
    | .nat _ | .w8 => true
    | .w16 | .obj => allowObj
    | _ => false
  let isNil : List Shape → Bool
    | [] => true
    | _ => false
  let isCons (fl : List Shape) : Bool :=
    match fl with
    | [s0, s1] =>
      let r0 := repOf P cert feat s0
      let r1 := repOf P cert feat s1
      isElem r0 && (r1 == .data d || (allowObj && r1 == .obj))
    | _ => false
  match D.ctors with
  | [(_, fl0), (_, fl1)] => (isNil fl0 && isCons fl1) || (isNil fl1 && isCons fl0)
  | _ => false

/-- Exclusion for 1-constructor 8-word digest structs matched as unboxed `.named nm []` by
`CompressionIntrinsics.findDigestWordsSpec` (even if some fields widened to `Obj`). -/
def isIntrinsicDigestDecl (P : Program) (cert : ShapeCert) (feat : Features)
    (D : IxCC.Shape.DataDecl CtorKey) : Bool :=
  match D.ctors with
  | [(_, fl)] =>
    fl.length == 8 && fl.all fun sh =>
      match repOf P cert feat sh with
      | .nat _ | .w8 | .w16 | .obj => true
      | _ => false
  | _ => false

private def isExportData (P : Program) (cert : ShapeCert) (feat : Features) (d : Nat) : Bool :=
  P.exports.any fun fid => repOf P cert feat (cert.fn fid).ret == .data d

private def isCyclicPtrData (P : Program) (cert : ShapeCert) (feat : Features) (d : Nat) : Bool :=
  if !validData P cert d || isExportData P cert feat d then false
  else match cert.data? d with
  | none => false
  | some D => !isIntrinsicListDecl P cert feat d D && dataIsCyclic P cert feat d

/-- Word width of a validated enum type (`0` for 1-constructor unit enums, `1` otherwise). -/
private def enumWordWidth (cert : ShapeCert) (ind : IxCC.Src.CId) : Nat :=
  if ((cert.enum? ind).getD []).length ≤ 1 then 0 else 1

/-- Field-boxing width threshold for a multi-constructor data declaration with `nCtors` arms. -/
private def fieldBoxThresh (nCtors : Nat) : Nat :=
  if nCtors ≥ 6 then 1
  else if nCtors ≥ 4 then 2
  else if nCtors ≥ 2 then 4
  else 0

/-- Number of FIR functions taking `DataDecl` `d` as a parameter (using exact `.data d`
shape equality, equivalent to `repOf == .data d` whenever `validData P cert d`). -/
private def paramFunCount (P : Program) (cert : ShapeCert) (d : Nat) : Nat :=
  P.funList.foldl (init := 0) fun acc (fid, fd) =>
    if fd.params.any fun (v, _) => (cert.fn fid).var v == .data d then acc + 1 else acc

/-- Number of distinct other `DataDecl`s (`owner ≠ d`) that embed `DataDecl` `d` as a field. -/
private def dataOwnerCount (cert : ShapeCert) (d : Nat) : Nat :=
  (cert.datas.zipIdx).foldl (init := 0) fun acc (D, owner) =>
    if owner == d then acc
    else if D.ctors.any fun (_, fl) => fl.any fun sh => sh == .data d then acc + 1 else acc

/-- Whether `DataDecl` `d` transitively holds an `.obj` or pointer-boxed cyclic `.data` field
(provably `false` for pointer-free structs like `DigestWords`, `SplitQuad`, `QuotRem`). -/
private def dataHasPtrFieldAux (cert : ShapeCert) (P : Program) (feat : Features) :
    Nat → IxCC.Src.NatSet → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, seen, d =>
    if seen.contains d then false
    else match cert.data? d with
    | none => false
    | some D =>
      let seen' := IxCC.Src.NatSet.insert seen d
      D.ctors.any fun (_, fl) =>
        fl.any fun sh =>
          match repOf P cert feat sh with
          | .obj => true
          | .data d' => isCyclicPtrData P cert feat d' || dataHasPtrFieldAux cert P feat fuel seen' d'
          | _ => false

/-- Cycle-safe bottom-up `(isPtr, unboxedWidth)` layout for `DataDecl` `d`:
* Treats already-pointer-boxed non-cyclic children (`child.1 = true`), cyclic back-edges,
  and threshold-boxed fields as 1 word so small wrappers (`Option`, `SilentM`, `BinderMeta`,
  2-word pairs) around pointer-boxed types never suffer spurious `<ROM:1>` double-boxing.
* Treats 1-constructor unit enums as 0 words (matching `Aiur.Optimized.Layout.enumParts`).
* Keeps high-fan-in / embedded pointer-bearing 1-constructor structs (`FinalEnv`, `ConstantVal`,
  `ShareTables`, `RecRule`) boxed while unboxing return-only `w = 3..4` 1-constructor structs
  (`paramFunCount ≤ 8 && dataOwnerCount == 0`, e.g. `ParseWDef`, `ParseWExpr`, `ParseWUnivList`). -/
private def dataLayoutAux (cert : ShapeCert) (P : Program) (feat : Features) :
    Nat → IxCC.Src.NatSet → Nat → Bool × Nat
  | 0, _, _ => (false, 1)
  | fuel + 1, seen, d =>
    if !validData P cert d then (false, 1)
    else if isCyclicPtrData P cert feat d then (true, 1)
    else if seen.contains d then (false, 1)
    else match cert.data? d with
    | none => (false, 1)
    | some D =>
      let seen' := IxCC.Src.NatSet.insert seen d
      let nCtors := D.ctors.length
      let tagW := if nCtors ≤ 1 then 0 else 1
      let thresh := fieldBoxThresh nCtors
      let maxArm := D.ctors.foldl (init := 0) fun acc (_, fl) =>
        if acc > 12 then acc
        else
          let armW := fl.foldl (init := 0) fun s sh =>
            if s > 12 then s
            else
              let fw := match repOf P cert feat sh with
                | .irr => 0
                | .nat _ | .w8 | .w16 => 1
                | .enum ind => enumWordWidth cert ind
                | .obj => 13
                | .w32 => 4
                | .w64 => 8
                | .data d' =>
                  if dataCanReach cert P feat d' d then 1
                  else
                    let (cPtr, cW) := dataLayoutAux cert P feat fuel seen' d'
                    if cPtr || (thresh > 0 && cW > thresh) then 1 else cW
              s + fw
          max acc armW
      let w : Nat := tagW + maxArm
      let isPtr :=
        if isExportData P cert feat d || isIntrinsicListDecl P cert feat d D ||
            isIntrinsicDigestDecl P cert feat D then false
        else if dataIsCyclic P cert feat d then true
        else if nCtors ≥ 2 then decide (w > 3)
        else
          dataHasPtrFieldAux cert P feat 4 .leaf d &&
            (decide (w ≥ 5) ||
              (decide (w ≥ 3) &&
                (decide (paramFunCount P cert d > 8) ||
                  decide (dataOwnerCount cert d > 0))))
      (isPtr, w)

/-- Whether `DataDecl` `d` is passed by 1-column ROM pointer (`&D<d>`) everywhere rather than
by-value:
* Excludes export return types and 2-ctor byte/limb list shapes (`ByteList`, `DataLimbList`).
* Boxes all remaining cyclic ADTs (`Expr`, `Level`, `Key`, `List *`, `*Trie`, `WExpr`, etc.).
* Boxes non-cyclic multi-constructor sums whose true post-boxing width exceeds 3 words
  (`ConstantInfo`, `Declaration`), and pointer-bearing 1-constructor structs of width ≥ 5
  or high-fan-in / embedded width 3..4 (`FinalEnv`, `ConstantVal`, `ShareTables`, `RecRule`),
  while keeping pointer-free structs, small ≤3-word wrappers (`Option`, `SilentM`, pairs),
  and return-only 3..4-word parser structs unboxed. -/
def dataIsPtr (P : Program) (cert : ShapeCert) (feat : Features) (d : Nat) : Bool :=
  (dataLayoutAux cert P feat 6 .leaf d).1

/-- The Formal Aiur type of a `Rep` under `(P, cert, feat)` (using `&D<d>` when `dataIsPtr`). -/
def Rep.aiurTyOf (P : Program) (cert : ShapeCert) (feat : Features) : Rep → Ty
  | .data d =>
    if dataIsPtr P cert feat d then .ptr (.named (dataName d) [])
    else .named (dataName d) []
  | r => r.aiurTy

/-- Whether data entry `owner`'s field of representation `r` must be stored behind a
ROM pointer (`&D<d>`). Pointer-boxed types (`dataIsPtr d' = true`) are already 1-column
`&D<d'>` pointers so they never get double-boxed (`&&D<d'>`). For unboxed sub-data fields,
cyclic references always use pointer indirection, and multi-constructor sums use tiered
width thresholds with arm-headroom awareness (inlining `d'` for free whenever every arm
mentioning `d'` has `d'` as its sole threshold-boxed field and still fits within `owner`'s
existing widest arm). -/
def dataFieldNeedsPtr (P : Program) (cert : ShapeCert) (feat : Features)
    (owner : Nat) (r : Rep) : Bool :=
  match r with
  | .data d' =>
    if dataIsPtr P cert feat d' then false
    else if dataCanReach cert P feat d' owner then true
    else
      let nCtors := dataCtorCount cert owner
      let thresh := fieldBoxThresh nCtors
      if thresh == 0 then false
      else
        let w' := (dataLayoutAux cert P feat 6 .leaf d').2
        if w' ≤ thresh then false
        else
          match cert.data? owner with
          | none => true
          | some D =>
            let fieldBaseW (sh : Shape) : Nat × Bool :=
              match repOf P cert feat sh with
              | .irr => (0, false)
              | .nat _ | .w8 | .w16 => (1, false)
              | .enum ind => (enumWordWidth cert ind, false)
              | .obj => (13, false)
              | .w32 => (4, false)
              | .w64 => (8, false)
              | .data sub =>
                let (sPtr, sW) := dataLayoutAux cert P feat 6 .leaf sub
                if sPtr || dataCanReach cert P feat sub owner then (1, false)
                else if sW > thresh then (1, true)
                else (sW, false)
            let armStats := D.ctors.map fun (_, fl) =>
              fl.foldl (init := (0, 0, false)) fun (aw, boxedCnt, hasD') sh =>
                let (fw, isTBox) := fieldBaseW sh
                let isMatch := sh == .data d'
                (aw + fw, if isTBox then boxedCnt + 1 else boxedCnt, hasD' || isMatch)
            let baseMaxArm := armStats.foldl (init := 0) fun acc (aw, _, _) => max acc aw
            let fitsFree := armStats.all fun (aw, boxedCnt, hasD') =>
              !hasD' || (boxedCnt == 1 && aw + (w' - 1) ≤ baseMaxArm)
            !fitsFree
  | _ => false

/-! ## Library Linking Tiers -/

/-- Minimum Formal Aiur library tier required by a lowered program. -/
inductive TableTier where
  /-- Zero byte tables linked (only raw field ops, `natPred`, `natBeq`, enums, structs). -/
  | none
  /-- Slim 256-row `UInt8::byte_inputs` table only (`check_u56`, `sub_borrow_56`,
  `mul_56`, `divmod_56`, `UInt8`/`UInt16` range checks): 256× smaller than `U8.source`! -/
  | byte256
  /-- Full `UInt8` + `UInt32` library (needed when `UInt32` ops are used without `UInt64`). -/
  | u32
  /-- Full `UInt8` + `UInt32` + `UInt64` library (needed when `UInt64` or bitwise `Nat` ops are used). -/
  | u64
  deriving DecidableEq, Repr, Inhabited

/-- Determine the minimal `TableTier` for `(feat, sched, usesRangeCheck)`. -/
def tableTier (feat : Features) (sched : CircuitSchedule) (usesRangeCheck : Bool) : TableTier :=
  if feat.usesW64 || feat.usesBitwiseNat then .u64
  else if feat.usesW32 then .u32
  else if feat.usesW8 || feat.usesW16 || usesRangeCheck then
    match sched.rangeCheck with
    | .pairTable => .u64
    | .smallTable | .auto => .byte256
  else .none

/-! ## Exact Transitive Free-Variable Analysis for Join Points -/

private def insertVar (x : Var) (xs : List Var) : List Var :=
  if xs.contains x then xs else x :: xs

private def unionVars (a b : List Var) : List Var :=
  a.foldl (fun acc x => insertVar x acc) b

private def removeVars (bound xs : List Var) : List Var :=
  xs.filter fun x => !bound.contains x

private def argVars : Arg → List Var
  | .var x => [x]
  | _ => []

private def argsVars (as : List Arg) : List Var :=
  as.foldl (fun acc a => unionVars (argVars a) acc) []

private def rhsVars : Rhs → List Var
  | .arg a => argVars a
  | .ctor _ as | .prim _ as | .call _ as => argsVars as
  | .proj x _ _ => [x]

mutual

/-- Compute the exact free `Fir.Var`s of `c`, given a map `jcaps` from in-scope
`JoinId`s to their captured free variables. Used so lifted join points capture
ONLY the variables they (or join points they jump to) actually read! -/
def freeVarsCode (jcaps : List (JoinId × List Var)) : Code → List Var
  | .bind x r k =>
    unionVars (rhsVars r) (removeVars [x] (freeVarsCode jcaps k))
  | .jp j ps isRec body k =>
    let bodyFree := removeVars ps (freeVarsCode (if isRec then (j, []) :: jcaps else jcaps) body)
    unionVars bodyFree (freeVarsCode ((j, bodyFree) :: jcaps) k)
  | .jmp j as =>
    let cap := (jcaps.lookup j).getD []
    unionVars cap (argsVars as)
  | .case x alts d =>
    insertVar x (unionVars (freeVarsAlts jcaps alts) (freeVarsOpt jcaps d))
  | .ret a => argVars a
  | .tcall _ as => argsVars as
  | .trap => []

def freeVarsAlts (jcaps : List (JoinId × List Var)) : List Alt → List Var
  | [] => []
  | .mk _ b :: rest => unionVars (freeVarsCode jcaps b) (freeVarsAlts jcaps rest)

def freeVarsOpt (jcaps : List (JoinId × List Var)) : Option Code → List Var
  | none => []
  | some c => freeVarsCode jcaps c

end

/-! ## Sharing-Aware Inlining & Call-Graph Analysis -/

mutual

/-- Approximate AST size of a `Fir.Code` (for auto-inlining heuristics). -/
def codeSize : Code → Nat
  | .bind _ _ k => 1 + codeSize k
  | .jp _ _ _ b k => 1 + codeSize b + codeSize k
  | .case _ alts d => 1 + altsSize alts + optSize d
  | .jmp .. | .ret _ | .tcall .. | .trap => 1

def altsSize : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => codeSize b + altsSize rest

def optSize : Option Code → Nat
  | none => 0
  | some c => codeSize c

end

mutual

/-- Direct `Fir.FunId` callees of a `Fir.Code`. -/
def directCallees : Code → List FunId
  | .bind _ r k =>
    match r with
    | .call g _ => g :: directCallees k
    | _ => directCallees k
  | .jp _ _ _ b k => directCallees b ++ directCallees k
  | .case _ alts d => directCalleesAlts alts ++ directCalleesOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []

def directCalleesAlts : List Alt → List FunId
  | [] => []
  | .mk _ b :: rest => directCallees b ++ directCalleesAlts rest

def directCalleesOpt : Option Code → List FunId
  | none => []
  | some c => directCallees c

end

/-- Push unvisited function ids onto a DFS/BFS worklist, marking each in `seen`
immediately so every function id in `P` is enqueued at most once. -/
def pushUniqueFunIds (seen : IxCC.Src.NatSet) (work : List FunId) :
    List FunId → IxCC.Src.NatSet × List FunId
  | [] => (seen, work)
  | h :: hs =>
    if seen.contains h then pushUniqueFunIds seen work hs
    else pushUniqueFunIds (IxCC.Src.NatSet.insert seen h) (h :: work) hs

/-- Reachability from `work` to `target` in the call graph of `P` using a visited
set (`O(V + E)` in edges; never revisits a node across cycles or DAG diamonds). -/
def canCallWork (P : Program) (target : FunId) :
    Nat → IxCC.Src.NatSet → List FunId → Bool
  | 0, _, _ => true
  | _, _, [] => false
  | fuel + 1, seen, g :: rest =>
    if g == target then true
    else
      match P.fun? g with
      | none => canCallWork P target fuel seen rest
      | some fd =>
        let cs := directCallees fd.body
        if cs.contains target then true
        else
          let (seen', work') := pushUniqueFunIds seen rest cs
          canCallWork P target fuel seen' work'

/-- Whether `f` is recursive (directly or mutually) in `P`. -/
def isRecursiveFun (P : Program) (f : FunId) : Bool :=
  match P.fun? f with
  | none => false
  | some fd =>
    let cs := directCallees fd.body
    if cs.contains f then true
    else
      let (seen0, work0) := pushUniqueFunIds (IxCC.Src.NatSet.insert .leaf f) [] cs
      canCallWork P f (P.size + 1) seen0 work0

mutual

/-- Whether `c` contains no function calls, tail calls, or join points/jumps
(a depth-1 leaf that cannot trigger transitive exponential inlining). -/
def isLeafCode : Code → Bool
  | .bind _ r k =>
    (match r with | .call .. => false | _ => true) && isLeafCode k
  | .jp .. | .jmp .. | .tcall .. => false
  | .case _ alts d => isLeafAlts alts && isLeafOpt d
  | .ret _ | .trap => true

def isLeafAlts : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => isLeafCode b && isLeafAlts rest

def isLeafOpt : Option Code → Bool
  | none => true
  | some c => isLeafCode c

end

/-- Count total static direct/tail call sites to `target` across `P`. -/
def countFunCalls (P : Program) (target : FunId) : Nat :=
  P.funList.foldl (init := 0) fun acc (_, fd) =>
    (directCallees fd.body).foldl (init := acc) fun n g => if g == target then n + 1 else n

mutual

/-- Count static jumps to join point `j` inside `c` (respecting shadowing). -/
def countJumps (j : JoinId) : Code → Nat
  | .bind _ _ k => countJumps j k
  | .jp j' _ isRec b k =>
    (if j' == j && isRec then 0 else countJumps j b) +
    (if j' == j then 0 else countJumps j k)
  | .jmp j' _ => if j' == j then 1 else 0
  | .case _ alts d => countJumpsAlts j alts + countJumpsOpt j d
  | .ret _ | .tcall .. | .trap => 0

def countJumpsAlts (j : JoinId) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countJumps j b + countJumpsAlts j rest

def countJumpsOpt (j : JoinId) : Option Code → Nat
  | none => 0
  | some c => countJumps j c

end

/-- Decide `isInline` for a top-level `Fir` function `f` under `sched`.
Never inlines recursive functions or entry exports; under `.auto`, allows leaf bodies
up to `sched.inlineMaxNodes` and single-caller non-recursive helpers up to
`max (sched.inlineMaxNodes * 2 + 32) 128` (zero code duplication). -/
def shouldInlineFun (P : Program) (sched : CircuitSchedule) (f : FunId) (fd : Fun) : Bool :=
  let fs := sched.forFun f
  match fs.inline with
  | .never => false
  | .always => !isRecursiveFun P f
  | .auto =>
    if !sched.autoInline || isRecursiveFun P f || P.exports.contains f then false
    else
      let sz := codeSize fd.body
      if isLeafCode fd.body && sz ≤ sched.inlineMaxNodes then true
      else if countFunCalls P f ≤ 1 then
        let lim :=
          if fs.splitFastpath || fs.group.isSome then sched.inlineMaxNodes
          else max (sched.inlineMaxNodes * 2 + 32) 128
        sz ≤ lim
      else false

/-- Whether `(.jp j [] false body k)` is an explicit outlining wrapper (`k = .jmp j []`)
emitted by `SplitFastpath` to isolate a heavy arm, bind tail, or switch chunk. -/
private def isOutlinedJpWrap (j : JoinId) : Code → Bool
  | .jmp j' [] => j == j'
  | _ => false

mutual

/-- Whether `c` jumps to `j` from inside a nested `.jp`'s body (respecting shadowing).
When `false`, every jump to `j` in `c` lies directly in `c`'s mutually-exclusive
control-flow tree and cannot be multiplied by inlining an inner join point. -/
private def hasIndirectJump (j : JoinId) : Code → Bool
  | .bind _ _ k => hasIndirectJump j k
  | .jp j' _ isRec b k =>
    (!(j' == j && isRec) && countJumps j b != 0) ||
    (j' != j && hasIndirectJump j k)
  | .case _ alts d => hasIndirectJumpAlts j alts || hasIndirectJumpOpt j d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

private def hasIndirectJumpAlts (j : JoinId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasIndirectJump j b || hasIndirectJumpAlts j rest

private def hasIndirectJumpOpt (j : JoinId) : Option Code → Bool
  | none => false
  | some c => hasIndirectJump j c

end

mutual

/-- Whether `c` contains a `.jmp` to a join point not bound inside `c`. -/
private def hasFreeJmp (bound : List JoinId) : Code → Bool
  | .bind _ _ k => hasFreeJmp bound k
  | .jp j _ isRec b k =>
    hasFreeJmp (if isRec then j :: bound else bound) b ||
    hasFreeJmp (j :: bound) k
  | .jmp j _ => !bound.contains j
  | .case _ alts d => hasFreeJmpAlts bound alts || hasFreeJmpOpt bound d
  | .ret _ | .tcall .. | .trap => false

private def hasFreeJmpAlts (bound : List JoinId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasFreeJmp bound b || hasFreeJmpAlts bound rest

private def hasFreeJmpOpt (bound : List JoinId) : Option Code → Bool
  | none => false
  | some c => hasFreeJmp bound c

end

/-- Effective in-chip `Fir` AST metrics of a `Code` block after accounting for which
nested `.jp`s will be inlined vs lifted to dedicated non-inline chips. -/
private structure InChipStats where
  /-- Effective in-chip `Fir` AST nodes (non-inlined nested `.jp` bodies contribute 0). -/
  nodes : Nat
  /-- Effective in-chip external call sites (`.call`, `.tcall`, and jumps to non-inlined `.jp`s). -/
  calls : Nat
  /-- Effective in-chip `case` switches. -/
  cases : Nat
  /-- Maximum nesting depth of inlined inner `.jp`s inside this block. -/
  inlineDepth : Nat

/-- Decide `isInline` for a lifted join point `(j, isRec, body, k)` from its already-computed
effective in-chip body stats `sb` and jump count `jumps := countJumps j k`.

Design invariants (`Q2-B`, strictly P1 — zero new Lean proofs):
1. Recursive join points, `!sched.autoInline`, and explicit `SplitFastpath` outlining wrappers
   (`k = .jmp j []`) never inline.
2. `@[circuit_split_fastpath]` functions (`splitFastpath = true`) cap inlined join-point bodies
   at `sb.nodes ≤ 24` so fast-path dispatchers stay narrow.
3. Single-jump join points (`jumps ≤ 1`, zero duplication) inline using *effective* in-chip
   node counts (`sb.nodes ≤ singleCap`, `sb.inlineDepth ≤ 8`), automatically chunking long
   sequential chains into balanced `≤ singleCap` chips instead of either leaving 1-hop chains
   of tiny wrappers or collapsing a full chain into a wide `global=1` GPU `quotient_eval` chip.
4. Multi-jump join points (`jumps ≥ 2`) preserve the baseline leaf rule (`isLeafCode && sz ≤ 32`)
   and additionally inline small mutually-exclusive value-merge / tail-call continuations ONLY
   when they are strict depth-1 leaves in the inlined-jp graph (`!hasIndirectJump j k`,
   `!hasFreeJmp [] body`, `sb.inlineDepth == 0`) with bounded total duplicated work, preventing
   exponential transitive expansion and protecting GPU `quotient_eval` SMEM `mem_slots`. -/
private def decideInlineJpStats (sched : CircuitSchedule) (splitFastpath : Bool)
    (j : JoinId) (isRec : Bool) (body k : Code) (sb : InChipStats) (jumps : Nat) : Bool :=
  if isRec || !sched.autoInline then false
  else if isOutlinedJpWrap j k then false
  else if splitFastpath && sb.nodes > 24 then false
  else if jumps == 0 then true
  else
    let singleCap := if sched.inlineMaxNodes == 0 then 0 else 5 * sched.inlineMaxNodes
    let indirect := hasIndirectJump j k
    if jumps == 1 then
      if !indirect then
        sb.nodes ≤ singleCap && sb.inlineDepth ≤ 8
      else
        sb.nodes ≤ min singleCap 192 && sb.inlineDepth ≤ 4
    else
      (isLeafCode body && codeSize body ≤ 32) ||
      (!indirect && !hasFreeJmp [] body && sb.inlineDepth == 0 &&
        (
          (sb.calls == 0 && sb.cases ≤ 4 && jumps ≤ 4 &&
            sb.nodes ≤ 48 && jumps * sb.nodes ≤ 128) ||
          (sb.calls ≤ 1 && sb.cases ≤ 1 && jumps ≤ 6 &&
            sb.nodes ≤ 16 && jumps * sb.nodes ≤ 64) ||
          (jumps == 2 &&
            ((sb.calls ≤ 1 && sb.cases ≤ 3 && sb.nodes ≤ 48) ||
             (sb.calls ≤ 2 && sb.cases ≤ 2 && sb.nodes ≤ 32))) ||
          (jumps ≤ 4 && sb.calls ≤ 1 && sb.cases ≤ 2 &&
            sb.nodes ≤ 24 && jumps * sb.nodes ≤ 80)
        ))

mutual

private def evalInChipStats (sched : CircuitSchedule) (splitFastpath : Bool) :
    Code → InChipStats
  | .bind _ r k =>
    let sk := evalInChipStats sched splitFastpath k
    let isCall := match r with | .call .. => 1 | _ => 0
    { sk with nodes := 1 + sk.nodes, calls := isCall + sk.calls }
  | .jp j' _ isRec' b' k' =>
    let sk := evalInChipStats sched splitFastpath k'
    let jumps := countJumps j' k'
    if isRec' || !sched.autoInline || isOutlinedJpWrap j' k' then
      { sk with calls := sk.calls + jumps }
    else
      let sb := evalInChipStats sched splitFastpath b'
      if decideInlineJpStats sched splitFastpath j' isRec' b' k' sb jumps then
        if jumps == 0 then sk
        else
          { nodes := sk.nodes + jumps * sb.nodes
            calls := sk.calls + jumps * sb.calls
            cases := sk.cases + jumps * sb.cases
            inlineDepth := max sk.inlineDepth (sb.inlineDepth + 1) }
      else
        { sk with calls := sk.calls + jumps }
  | .case _ alts d =>
    let sa := evalInChipStatsAlts sched splitFastpath alts
    let sd := evalInChipStatsOpt sched splitFastpath d
    { nodes := 1 + sa.nodes + sd.nodes
      calls := sa.calls + sd.calls
      cases := 1 + sa.cases + sd.cases
      inlineDepth := max sa.inlineDepth sd.inlineDepth }
  | .tcall .. => { nodes := 1, calls := 1, cases := 0, inlineDepth := 0 }
  | .jmp .. | .ret _ | .trap => { nodes := 1, calls := 0, cases := 0, inlineDepth := 0 }

private def evalInChipStatsAlts (sched : CircuitSchedule) (splitFastpath : Bool) :
    List Alt → InChipStats
  | [] => { nodes := 0, calls := 0, cases := 0, inlineDepth := 0 }
  | .mk _ b :: rest =>
    let sb := evalInChipStats sched splitFastpath b
    let sr := evalInChipStatsAlts sched splitFastpath rest
    { nodes := sb.nodes + sr.nodes
      calls := sb.calls + sr.calls
      cases := sb.cases + sr.cases
      inlineDepth := max sb.inlineDepth sr.inlineDepth }

private def evalInChipStatsOpt (sched : CircuitSchedule) (splitFastpath : Bool) :
    Option Code → InChipStats
  | none => { nodes := 0, calls := 0, cases := 0, inlineDepth := 0 }
  | some c => evalInChipStats sched splitFastpath c

end

/-- Decide `isInline` for a lifted join point `(j, isRec, body, k)` under `sched`.
Uses effective in-chip AST metrics (`evalInChipStats`) so non-inlined inner join points
(such as recursive loops, `SplitFastpath` cold arms, or chunk breakpoints in long sequential
chains) count as single calls rather than inflating outer join points, while bounding multi-jump
inlining to strict depth-1 mutually-exclusive continuations with capped duplicated work. -/
def shouldInlineJp (sched : CircuitSchedule) (j : JoinId) (isRec : Bool)
    (body k : Code) (splitFastpath : Bool := false) : Bool :=
  if isRec || !sched.autoInline then false
  else if isOutlinedJpWrap j k then false
  else
    let sb := evalInChipStats sched splitFastpath body
    let jumps := countJumps j k
    decideInlineJpStats sched splitFastpath j isRec body k sb jumps

/-! ## `ShapeInfer` Helper for `IxCCAiur` -/

/-- Build `ShapeInfer.Config` from a `Src.Program`, assuming export parameters
are `< natLimit` (enforced by `main<i>`). -/
def shapeInferConfig (src : Src.Program) : Fir.ShapeInfer.Config :=
  { indOf := fun c =>
      match src.decl? c with
      | some (.ctor _ _ ind _ _ _ _) => some ind
      | _ => none
    rootParam := .natLt natLimit
    rounds := 384
    narrow := false }

/-- Infer and verify a polyvariant `ShapeCert` for `(src, P)` with diagnostic summary. -/
def inferCheckedShapesWithDiag (src : Src.Program) (P : Program) : ShapeCert × Bool × String :=
  PolyShapeInfer.runPolyWithDiag P (shapeInferConfig src)
    (PolyShapeInfer.isPolyIndOfSrc src) (PolyShapeInfer.ctorSelfRecFieldsOfSrc src)

/-- Infer and verify a polyvariant `ShapeCert` for `(src, P)` (splitting polluted
polymorphic containers like `Option`/`Prod`/`List`/`Except` via `PolyShapeInfer`),
falling back cleanly to monovariant `ShapeInfer.run` / `ShapeInfer.trivial` if
`Fir.Shape.check` refuses. -/
def inferCheckedShapes (src : Src.Program) (P : Program) : ShapeCert × Bool :=
  let (cert, ok, _) := inferCheckedShapesWithDiag src P
  (cert, ok)


end IxCC.AiurBackend.TypedRep

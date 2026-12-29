import IxDE.IxonData.Schema
import Ix.Address.Pure
import IxCK.Ixon.V6.Types
import IxCK.Ixon.V6.BigNatV6
import IxCK.Ixon.V6.CodecV6
import IxCK.Ixon.V6.WireCheckV6

/-!
# `IxDE.IxonData.Compile` — Canonical Closed `IxON v6` Compiler & `64 B` `B2M16` Addressing

Normalizes any canonical `DataVal` into a genuine closed `Ixon.V6.ConstantV6`
record (`0xD0` safe `defn`, sorted 64-byte `B2M16` tables, post-order `NodeV6`
DAG passing `Ixon.V6.WireCheck.checkConstantV6`), serializes it with
`Ixon.V6.Codec.encodeConstantV6`, and computes its universal `64 B` `B2M16`
`Address` via `Address.b2m16Pure`.

Also provides a tamper-evident binary decoder (`decodeCompiled`) that verifies
`Address.b2m16Pure wireBytes == address`, validates `WireCheck.checkConstantV6`,
re-verifies blob `B2M16` digests, and reconstructs the exact `DataVal` for
schema-aware pretty-printing.

Zero JSON, zero `partial`, zero `sorry`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxonData

open Ixon
open Ixon.V6
open Ixon.V6.Codec
open Ixon.V6.BigNat
open Ixon.V6.WireCheck

/-- Canonical deterministic `64 B` `B2M16` constant-symbol address for data constructors and types. -/
def constSymbolAddr (sym : String) : Addr64 :=
  Address.b2m16Pure ("IXDE.DATA.CONST.V1:" ++ sym).toUTF8

theorem constSymbolAddr_size (sym : String) : (constSymbolAddr sym).hash.size = 64 :=
  Address.b2m16Pure_size _

/-- Canonical compiled closed `IxON v6` artifact + detached blobs + `64 B` `B2M16` `Address`. -/
structure CompiledData where
  constant : ConstantV6
  wireBytes : ByteArray
  natBlobs : List (Addr64 × ByteArray)
  strBlobs : List (Addr64 × ByteArray)
  address : Address
  deriving BEq

/-! ## Pure Strictly-Ascending `Addr64` Insertion & Lookup (Zero `partial`) -/

private def insertSortedAddr (a : Addr64) : List Addr64 → List Addr64
  | [] => [a]
  | x :: xs =>
    match Addr64.cmpBytes a x with
    | .lt => a :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertSortedAddr a xs

private def insertSortedBlob (a : Addr64) (bs : ByteArray) :
    List (Addr64 × ByteArray) → List (Addr64 × ByteArray)
  | [] => [(a, bs)]
  | (x, xb) :: xs =>
    match Addr64.cmpBytes a x with
    | .lt => (a, bs) :: (x, xb) :: xs
    | .eq => (x, xb) :: xs
    | .gt => (x, xb) :: insertSortedBlob a bs xs

private def indexOfAddr (arr : Array Addr64) (target : Addr64) : Option UInt64 :=
  go 0
where
  go (i : Nat) : Option UInt64 :=
    if h : i < arr.size then
      if arr[i]'h == target then some i.toUInt64
      else go (i + 1)
    else none
  termination_by arr.size - i

private def lookupBlob (blobs : List (Addr64 × ByteArray)) (target : Addr64) : Option ByteArray :=
  (blobs.find? (fun p => p.1 == target)).map Prod.snd

/-! ## Table Collection Over `DataType` & `DataVal` -/

private structure TableAcc where
  constRefs : List Addr64 := []
  natBlobs : List (Addr64 × ByteArray) := []
  strBlobs : List (Addr64 × ByteArray) := []

private def TableAcc.addConst (acc : TableAcc) (sym : String) : TableAcc :=
  { acc with constRefs := insertSortedAddr (constSymbolAddr sym) acc.constRefs }

private def TableAcc.addStrBlob (acc : TableAcc) (bs : ByteArray) : TableAcc :=
  let a := Address.b2m16Pure bs
  { acc with strBlobs := insertSortedBlob a bs acc.strBlobs }

private def TableAcc.addNat (acc : TableAcc) (n : Nat) : Except IxonDataError TableAcc :=
  if n < twoPow64 then
    .ok acc
  else
    match serBigNatV6 n with
    | .ok blob =>
      let a := Address.b2m16Pure blob
      .ok { acc with natBlobs := insertSortedBlob a blob acc.natBlobs }
    | .error e => .error (.compileError e)

private def collectTypeTables : DataType → TableAcc → TableAcc
  | .nat, acc => acc.addConst "Nat"
  | .int, acc => acc.addConst "Int"
  | .bool, acc => acc.addConst "Bool"
  | .string, acc => acc.addConst "String"
  | .byteArray, acc => acc.addConst "ByteArray"
  | .address, acc => acc.addConst "Ix.Address"
  | .list e, acc => collectTypeTables e (acc.addConst "List")
  | .array e, acc => collectTypeTables e (acc.addConst "Array")
  | .option e, acc => collectTypeTables e (acc.addConst "Option")
  | .prod a b, acc => collectTypeTables b (collectTypeTables a (acc.addConst "Prod"))
  | .named tn, acc => acc.addConst tn

private def collectValTables (env : SchemaEnv) : Nat → DataVal → TableAcc → Except IxonDataError TableAcc
  | 0, _, _ => .error .fuelExhausted
  | fuel + 1, v, acc =>
    match v with
    | .nat n => acc.addNat n
    | .int (.ofNat n) => (acc.addConst "Int.ofNat").addNat n
    | .int (.negSucc n) => (acc.addConst "Int.negSucc").addNat n
    | .bool true => .ok (acc.addConst "Bool.true")
    | .bool false => .ok (acc.addConst "Bool.false")
    | .string s => .ok (acc.addStrBlob s.toUTF8)
    | .byteArray bs => .ok ((acc.addConst "ByteArray.ofBytes").addStrBlob bs)
    | .address a =>
      if a.hash.size == 64 then
        .ok ((acc.addConst "Ix.Address.ofBytes").addStrBlob a.hash)
      else
        .error (.compileError s!"Address width must be 64 bytes, got {a.hash.size}")
    | .list _ xs =>
      let acc1 := acc.addConst "List.nil"
      let acc2 := if xs.isEmpty then acc1 else acc1.addConst "List.cons"
      collectList env fuel xs acc2
    | .array _ xs =>
      let acc1 := (acc.addConst "Array.mk").addConst "List.nil"
      let acc2 := if xs.isEmpty then acc1 else acc1.addConst "List.cons"
      collectList env fuel xs acc2
    | .option _ none => .ok (acc.addConst "Option.none")
    | .option _ (some x) => collectValTables env fuel x (acc.addConst "Option.some")
    | .prod a b => do
      let acc1 ← collectValTables env fuel a (acc.addConst "Prod.mk")
      collectValTables env fuel b acc1
    | .structVal tn fs =>
      let ctorSym := match env.findStruct? tn with
        | some spec => s!"{spec.name}.{spec.ctorName}"
        | none => s!"{tn}.mk"
      collectFields env fuel fs (acc.addConst ctorSym)
    | .ctorVal tn cn args =>
      collectList env fuel args (acc.addConst s!"{tn}.{cn}")
where
  collectList (env : SchemaEnv) (fuel : Nat) : List DataVal → TableAcc → Except IxonDataError TableAcc
    | [], acc => .ok acc
    | x :: xs, acc => do
      let acc1 ← collectValTables env fuel x acc
      collectList env fuel xs acc1
  collectFields (env : SchemaEnv) (fuel : Nat) :
      List (String × DataVal) → TableAcc → Except IxonDataError TableAcc
    | [], acc => .ok acc
    | (_, x) :: xs, acc => do
      let acc1 ← collectValTables env fuel x acc
      collectFields env fuel xs acc1

/-! ## Lowering `DataType` & `DataVal` to Closed `Ixon.V6.V6Expr` -/

private def refSym (constRefs : Array Addr64) (sym : String) : Except IxonDataError V6Expr :=
  match indexOfAddr constRefs (constSymbolAddr sym) with
  | some idx => .ok (.ref idx #[])
  | none => .error (.compileError s!"missing constRef `{sym}`")

private def encodeNatExpr (natBlobs : Array Addr64) (n : Nat) : Except IxonDataError V6Expr :=
  if n < twoPow64 then
    .ok (.natImm n.toUInt64)
  else
    match serBigNatV6 n with
    | .ok blob =>
      match indexOfAddr natBlobs (Address.b2m16Pure blob) with
      | some idx => .ok (.natBlob idx)
      | none => .error (.compileError "missing natBlob table entry")
    | .error e => .error (.compileError e)

private def encodeStrBlobExpr (strBlobs : Array Addr64) (bs : ByteArray) :
    Except IxonDataError V6Expr :=
  match indexOfAddr strBlobs (Address.b2m16Pure bs) with
  | some idx => .ok (.str idx)
  | none => .error (.compileError "missing strBlob table entry")

def encodeDataTypeV6 (constRefs : Array Addr64) : DataType → Except IxonDataError V6Expr
  | .nat => refSym constRefs "Nat"
  | .int => refSym constRefs "Int"
  | .bool => refSym constRefs "Bool"
  | .string => refSym constRefs "String"
  | .byteArray => refSym constRefs "ByteArray"
  | .address => refSym constRefs "Ix.Address"
  | .list e => do
    let f ← refSym constRefs "List"
    let a ← encodeDataTypeV6 constRefs e
    return .app f a
  | .array e => do
    let f ← refSym constRefs "Array"
    let a ← encodeDataTypeV6 constRefs e
    return .app f a
  | .option e => do
    let f ← refSym constRefs "Option"
    let a ← encodeDataTypeV6 constRefs e
    return .app f a
  | .prod t1 t2 => do
    let f ← refSym constRefs "Prod"
    let a ← encodeDataTypeV6 constRefs t1
    let b ← encodeDataTypeV6 constRefs t2
    return .app (.app f a) b
  | .named tn => refSym constRefs tn

private def encodeValV6 (env : SchemaEnv) (constRefs natBlobs strBlobs : Array Addr64) :
    Nat → DataVal → Except IxonDataError V6Expr
  | 0, _ => .error .fuelExhausted
  | fuel + 1, v =>
    match v with
    | .nat n => encodeNatExpr natBlobs n
    | .int (.ofNat n) => do
      let f ← refSym constRefs "Int.ofNat"
      let a ← encodeNatExpr natBlobs n
      return .app f a
    | .int (.negSucc n) => do
      let f ← refSym constRefs "Int.negSucc"
      let a ← encodeNatExpr natBlobs n
      return .app f a
    | .bool true => refSym constRefs "Bool.true"
    | .bool false => refSym constRefs "Bool.false"
    | .string s => encodeStrBlobExpr strBlobs s.toUTF8
    | .byteArray bs => do
      let f ← refSym constRefs "ByteArray.ofBytes"
      let a ← encodeStrBlobExpr strBlobs bs
      return .app f a
    | .address a => do
      if a.hash.size != 64 then
        throw (.compileError s!"Address width must be 64 bytes, got {a.hash.size}")
      let f ← refSym constRefs "Ix.Address.ofBytes"
      let b ← encodeStrBlobExpr strBlobs a.hash
      return .app f b
    | .list _ xs => encodeListV6 env constRefs natBlobs strBlobs fuel xs
    | .array _ xs => do
      let f ← refSym constRefs "Array.mk"
      let l ← encodeListV6 env constRefs natBlobs strBlobs fuel xs
      return .app f l
    | .option _ none => refSym constRefs "Option.none"
    | .option _ (some x) => do
      let f ← refSym constRefs "Option.some"
      let a ← encodeValV6 env constRefs natBlobs strBlobs fuel x
      return .app f a
    | .prod a b => do
      let f ← refSym constRefs "Prod.mk"
      let va ← encodeValV6 env constRefs natBlobs strBlobs fuel a
      let vb ← encodeValV6 env constRefs natBlobs strBlobs fuel b
      return .app (.app f va) vb
    | .structVal tn fs => do
      let ctorSym := match env.findStruct? tn with
        | some spec => s!"{spec.name}.{spec.ctorName}"
        | none => s!"{tn}.mk"
      let head ← refSym constRefs ctorSym
      encodeAppFields env constRefs natBlobs strBlobs fuel head fs
    | .ctorVal tn cn args => do
      let head ← refSym constRefs s!"{tn}.{cn}"
      encodeAppList env constRefs natBlobs strBlobs fuel head args
where
  encodeListV6 (env : SchemaEnv) (constRefs natBlobs strBlobs : Array Addr64) (fuel : Nat) :
      List DataVal → Except IxonDataError V6Expr
    | [] => refSym constRefs "List.nil"
    | x :: xs => do
      let consRef ← refSym constRefs "List.cons"
      let vx ← encodeValV6 env constRefs natBlobs strBlobs fuel x
      let vxs ← encodeListV6 env constRefs natBlobs strBlobs fuel xs
      return .app (.app consRef vx) vxs
  encodeAppList (env : SchemaEnv) (constRefs natBlobs strBlobs : Array Addr64) (fuel : Nat)
      (acc : V6Expr) : List DataVal → Except IxonDataError V6Expr
    | [] => .ok acc
    | x :: xs => do
      let vx ← encodeValV6 env constRefs natBlobs strBlobs fuel x
      encodeAppList env constRefs natBlobs strBlobs fuel (.app acc vx) xs
  encodeAppFields (env : SchemaEnv) (constRefs natBlobs strBlobs : Array Addr64) (fuel : Nat)
      (acc : V6Expr) : List (String × DataVal) → Except IxonDataError V6Expr
    | [] => .ok acc
    | (_, x) :: xs => do
      let vx ← encodeValV6 env constRefs natBlobs strBlobs fuel x
      encodeAppFields env constRefs natBlobs strBlobs fuel (.app acc vx) xs

/-- Compile a canonical `DataVal` of schema type `ty` into a verified closed
`Ixon.V6.ConstantV6`, canonical `wireBytes`, detached blob tables, and its
exact `64 B` `B2M16` `Address`. -/
def compileData (env : SchemaEnv) (ty : DataType) (val : DataVal) (fuel : Nat := 1024) :
    Except IxonDataError CompiledData := do
  if !checkDataVal env fuel ty val then
    throw (.compileError s!"value does not conform to schema type `{ty.render}`")
  let acc0 := collectTypeTables ty {}
  let acc ← collectValTables env fuel val acc0
  let constRefs := acc.constRefs.toArray
  let natBlobsArr := (acc.natBlobs.map Prod.fst).toArray
  let strBlobsArr := (acc.strBlobs.map Prod.fst).toArray
  let tyExpr ← encodeDataTypeV6 constRefs ty
  let valExpr ← encodeValV6 env constRefs natBlobsArr strBlobsArr fuel val
  let hdr : VariantHdr := .defn .defn .safe {} 0
  let constant := buildConstantV6 hdr constRefs natBlobsArr strBlobsArr #[] #[tyExpr, valExpr]
  match checkConstantV6 constant with
  | .error e => throw (.compileError s!"WireCheckV6 failed: {e}")
  | .ok () => pure ()
  let wireBytes ← match encodeConstantV6 constant with
    | .ok bs => pure bs
    | .error e => throw (.compileError e)
  let address := Address.b2m16Pure wireBytes
  return {
    constant
    wireBytes
    natBlobs := acc.natBlobs
    strBlobs := acc.strBlobs
    address
  }

/-! ## Binary `IxON v6` Decoder Back to Canonical `DataVal` -/

/-- Reconstruct root `V6Expr` trees from a validated post-order `ConstantV6` DAG. -/
def decodeDagV6 (c : ConstantV6) : Except String (Array V6Expr) := do
  let n := c.nodes.size
  if n == 0 then throw "decodeDagV6: empty node array"
  let mut lo : Array Nat := Array.replicate n 0
  let mut exprs : Array V6Expr := Array.mkEmpty n
  for i in [0:n] do
    let nd := c.nodes[i]!
    let slots := nd.childSlots
    let mut cids := Array.replicate slots.size 0
    let mut top := i
    let mut s := slots.size
    while s > 0 do
      s := s - 1
      match slots[s]! with
      | .implicit =>
        if top == 0 then throw s!"decodeDagV6: implicit slot underflow at node {i}"
        cids := cids.set! s (top - 1)
        top := lo[top - 1]!
      | .explicit d =>
        if d.toNat ≥ i then throw s!"decodeDagV6: explicit delta out of bounds at node {i}"
        cids := cids.set! s (i - 1 - d.toNat)
    lo := lo.set! i top
    let e : V6Expr ← match nd with
      | .sort u => pure (.sort u)
      | .var b => pure (.var b)
      | .ref r us => pure (.ref r us)
      | .recur r us => pure (.recur r us)
      | .prj r f _ => pure (.prj r f exprs[cids[0]!]!)
      | .str idx => pure (.str idx)
      | .natImm v => pure (.natImm v)
      | .natBlob idx => pure (.natBlob idx)
      | .app _ =>
        if cids.size < 2 then throw s!"decodeDagV6: app arity < 2 at node {i}"
        let mut cur := exprs[cids[0]!]!
        for k in [1:cids.size] do
          cur := .app cur exprs[cids[k]!]!
        pure cur
      | .lam _ =>
        if cids.size < 2 then throw s!"decodeDagV6: lam arity < 2 at node {i}"
        let mut cur := exprs[cids[cids.size - 1]!]!
        let mut k := cids.size - 1
        while k > 0 do
          k := k - 1
          cur := .lam {} exprs[cids[k]!]! cur
        pure cur
      | .lamModed _ ms =>
        if cids.size != ms.size + 1 then throw s!"decodeDagV6: lamModed arity mismatch at node {i}"
        let mut cur := exprs[cids[cids.size - 1]!]!
        let mut k := ms.size
        while k > 0 do
          k := k - 1
          cur := .lam ms[k]! exprs[cids[k]!]! cur
        pure cur
      | .all _ =>
        if cids.size < 2 then throw s!"decodeDagV6: all arity < 2 at node {i}"
        let mut cur := exprs[cids[cids.size - 1]!]!
        let mut k := cids.size - 1
        while k > 0 do
          k := k - 1
          cur := .all {} exprs[cids[k]!]! cur
        pure cur
      | .allModed _ ms =>
        if cids.size != ms.size + 1 then throw s!"decodeDagV6: allModed arity mismatch at node {i}"
        let mut cur := exprs[cids[cids.size - 1]!]!
        let mut k := ms.size
        while k > 0 do
          k := k - 1
          cur := .all ms[k]! exprs[cids[k]!]! cur
        pure cur
      | .letE nonDep _ _ _ =>
        pure (.letE nonDep (.value .many) exprs[cids[0]!]! exprs[cids[1]!]! exprs[cids[2]!]!)
      | .letModed nonDep mode _ _ _ =>
        pure (.letE nonDep mode exprs[cids[0]!]! exprs[cids[1]!]! exprs[cids[2]!]!)
    exprs := exprs.push e
  let mut roots := Array.mkEmpty c.roots.size
  for d in c.roots do
    if d.toNat ≥ n then throw s!"decodeDagV6: root delta {d} out of bounds"
    roots := roots.push exprs[n - 1 - d.toNat]!
  return roots

private def unfoldV6AppAux : Nat → V6Expr → List V6Expr → V6Expr × List V6Expr
  | 0, e, acc => (e, acc)
  | fuel + 1, .app f a, acc => unfoldV6AppAux fuel f (a :: acc)
  | _ + 1, e, acc => (e, acc)

private def unfoldV6App (e : V6Expr) : V6Expr × List V6Expr :=
  unfoldV6AppAux 512 e []

private def expectRefSym (constRefs : Array Addr64) (e : V6Expr) (sym : String) : Bool :=
  match e with
  | .ref idx us =>
    us.isEmpty &&
    match constRefs[idx.toNat]? with
    | some a => a == constSymbolAddr sym
    | none => false
  | _ => false

private def decodeNatV6 (natTable : Array Addr64) (natBlobs : List (Addr64 × ByteArray)) :
    V6Expr → Except IxonDataError Nat
  | .natImm v => .ok v.toNat
  | .natBlob idx =>
    match natTable[idx.toNat]? with
    | none => .error (.decodeError s!"natBlob index {idx} out of bounds")
    | some addr =>
      match lookupBlob natBlobs addr with
      | none => .error (.decodeError "missing natBlob payload")
      | some blob =>
        if Address.b2m16Pure blob != addr then
          .error (.decodeError "natBlob B2M16 digest mismatch")
        else
          match deBigNatV6 blob with
          | .ok n => .ok n
          | .error e => .error (.decodeError e)
  | _ => .error (.decodeError "expected Nat V6Expr")

private def decodeStrBlobV6 (strTable : Array Addr64) (strBlobs : List (Addr64 × ByteArray)) :
    V6Expr → Except IxonDataError ByteArray
  | .str idx =>
    match strTable[idx.toNat]? with
    | none => .error (.decodeError s!"strBlob index {idx} out of bounds")
    | some addr =>
      match lookupBlob strBlobs addr with
      | none => .error (.decodeError "missing strBlob payload")
      | some blob =>
        if Address.b2m16Pure blob != addr then
          .error (.decodeError "strBlob B2M16 digest mismatch")
        else
          .ok blob
  | _ => .error (.decodeError "expected strBlob V6Expr")

private def decodeValV6 (env : SchemaEnv) (c : ConstantV6)
    (natBlobs strBlobs : List (Addr64 × ByteArray)) :
    Nat → DataType → V6Expr → Except IxonDataError DataVal
  | 0, _, _ => .error .fuelExhausted
  | fuel + 1, ty, e =>
    match ty with
    | .nat => .nat <$> decodeNatV6 c.natBlobs natBlobs e
    | .int =>
      match e with
      | .app head arg =>
        if expectRefSym c.constRefs head "Int.ofNat" then
          (.int ∘ Int.ofNat) <$> decodeNatV6 c.natBlobs natBlobs arg
        else if expectRefSym c.constRefs head "Int.negSucc" then
          (.int ∘ Int.negSucc) <$> decodeNatV6 c.natBlobs natBlobs arg
        else
          .error (.decodeError "invalid Int constructor in V6Expr")
      | _ => .error (.decodeError "expected Int application in V6Expr")
    | .bool =>
      if expectRefSym c.constRefs e "Bool.true" then .ok (.bool true)
      else if expectRefSym c.constRefs e "Bool.false" then .ok (.bool false)
      else .error (.decodeError "expected Bool.true or Bool.false in V6Expr")
    | .string => do
      let bs ← decodeStrBlobV6 c.strBlobs strBlobs e
      match String.fromUTF8? bs with
      | some s => return .string s
      | none => throw (.decodeError "invalid UTF-8 string blob")
    | .byteArray =>
      match e with
      | .app head arg =>
        if expectRefSym c.constRefs head "ByteArray.ofBytes" then
          .byteArray <$> decodeStrBlobV6 c.strBlobs strBlobs arg
        else
          .error (.decodeError "expected ByteArray.ofBytes in V6Expr")
      | _ => .error (.decodeError "expected ByteArray application in V6Expr")
    | .address =>
      match e with
      | .app head arg =>
        if expectRefSym c.constRefs head "Ix.Address.ofBytes" then do
          let bs ← decodeStrBlobV6 c.strBlobs strBlobs arg
          if bs.size != 64 then
            throw (.decodeError s!"Address blob width {bs.size} != 64")
          return .address ⟨bs⟩
        else
          .error (.decodeError "expected Ix.Address.ofBytes in V6Expr")
      | _ => .error (.decodeError "expected Address application in V6Expr")
    | .list eTy => do
      let xs ← decodeListV6 env c natBlobs strBlobs fuel eTy e
      return .list eTy xs
    | .array eTy =>
      match e with
      | .app head arg =>
        if expectRefSym c.constRefs head "Array.mk" then do
          let xs ← decodeListV6 env c natBlobs strBlobs fuel eTy arg
          return .array eTy xs
        else
          .error (.decodeError "expected Array.mk in V6Expr")
      | _ => .error (.decodeError "expected Array.mk application in V6Expr")
    | .option eTy =>
      if expectRefSym c.constRefs e "Option.none" then
        .ok (.option eTy none)
      else match e with
      | .app head arg =>
        if expectRefSym c.constRefs head "Option.some" then
          (.option eTy ∘ some) <$> decodeValV6 env c natBlobs strBlobs fuel eTy arg
        else
          .error (.decodeError "expected Option.some in V6Expr")
      | _ => .error (.decodeError "expected Option V6Expr")
    | .prod t1 t2 =>
      match e with
      | .app (.app head a) b =>
        if expectRefSym c.constRefs head "Prod.mk" then do
          let v1 ← decodeValV6 env c natBlobs strBlobs fuel t1 a
          let v2 ← decodeValV6 env c natBlobs strBlobs fuel t2 b
          return .prod v1 v2
        else
          .error (.decodeError "expected Prod.mk in V6Expr")
      | _ => .error (.decodeError "expected Prod.mk application in V6Expr")
    | .named tn =>
      match env.resolveDecl? tn with
      | some (.structDecl spec) =>
        let (head, args) := unfoldV6App e
        let ctorSym := s!"{spec.name}.{spec.ctorName}"
        if !expectRefSym c.constRefs head ctorSym then
          .error (.decodeError s!"expected structure constructor `{ctorSym}`")
        else if args.length != spec.fields.length then
          .error (.decodeError s!"structure `{spec.name}` arity mismatch")
        else do
          let fvals ← decodeFields env c natBlobs strBlobs fuel spec.fields args
          return .structVal spec.name fvals
      | some (.inductDecl ind) =>
        let (head, args) := unfoldV6App e
        match ind.ctors.find? (fun cs => expectRefSym c.constRefs head s!"{ind.name}.{cs.name}") with
        | none => .error (.decodeError s!"unrecognized constructor for `{ind.name}`")
        | some cs =>
          if args.length != cs.argTys.length then
            .error (.decodeError s!"constructor `{ind.name}.{cs.name}` arity mismatch")
          else do
            let avals ← decodeArgs env c natBlobs strBlobs fuel cs.argTys args
            return .ctorVal ind.name cs.name avals
      | none => .error (.unknownSchema tn)
where
  decodeListV6 (env : SchemaEnv) (c : ConstantV6) (natBlobs strBlobs : List (Addr64 × ByteArray)) :
      Nat → DataType → V6Expr → Except IxonDataError (List DataVal)
    | 0, _, _ => .error .fuelExhausted
    | fuel + 1, eTy, e =>
      if expectRefSym c.constRefs e "List.nil" then
        .ok []
      else match e with
      | .app (.app head x) xs =>
        if expectRefSym c.constRefs head "List.cons" then do
          let vx ← decodeValV6 env c natBlobs strBlobs fuel eTy x
          let vxs ← decodeListV6 env c natBlobs strBlobs fuel eTy xs
          return vx :: vxs
        else
          .error (.decodeError "expected List.cons in V6Expr")
      | _ => .error (.decodeError "expected List.nil or List.cons in V6Expr")
  decodeFields (env : SchemaEnv) (c : ConstantV6) (natBlobs strBlobs : List (Addr64 × ByteArray))
      (fuel : Nat) : List FieldSpec → List V6Expr → Except IxonDataError (List (String × DataVal))
    | [], [] => .ok []
    | f :: fs, e :: es => do
      let v ← decodeValV6 env c natBlobs strBlobs fuel f.ty e
      let rest ← decodeFields env c natBlobs strBlobs fuel fs es
      return (f.name, v) :: rest
    | _, _ => .error (.decodeError "structure field count mismatch")
  decodeArgs (env : SchemaEnv) (c : ConstantV6) (natBlobs strBlobs : List (Addr64 × ByteArray))
      (fuel : Nat) : List DataType → List V6Expr → Except IxonDataError (List DataVal)
    | [], [] => .ok []
    | t :: ts, e :: es => do
      let v ← decodeValV6 env c natBlobs strBlobs fuel t e
      let rest ← decodeArgs env c natBlobs strBlobs fuel ts es
      return v :: rest
    | _, _ => .error (.decodeError "constructor argument count mismatch")

/-- Tamper-evident decoder from canonical `IxON v6` `CompiledData` back to `DataVal`.
Verifies `B2M16` address, `decodeConstantV6`, `WireCheck.checkConstantV6`, schema type root,
and every blob's `B2M16` digest fail-closed. -/
def decodeCompiled (env : SchemaEnv) (ty : DataType) (comp : CompiledData)
    (fuel : Nat := 1024) : Except IxonDataError DataVal :=
  if Address.b2m16Pure comp.wireBytes ≠ comp.address then
    .error (.decodeError "B2M16 address mismatch against wireBytes (tampered artifact)")
  else do
  let c ← match decodeConstantV6 comp.wireBytes with
    | .ok c => pure c
    | .error e => throw (.decodeError e)
  match checkConstantV6 c with
  | .error e => throw (.decodeError s!"WireCheckV6 failed: {e}")
  | .ok () => pure ()
  let roots ← match decodeDagV6 c with
    | .ok rs => pure rs
    | .error e => throw (.decodeError e)
  if roots.size != 2 then
    throw (.decodeError s!"expected 2 roots (type + value), got {roots.size}")
  let expectedTyExpr ← encodeDataTypeV6 c.constRefs ty
  if roots[0]! != expectedTyExpr then
    throw (.decodeError s!"schema type root mismatch for `{ty.render}`")
  decodeValV6 env c comp.natBlobs comp.strBlobs fuel ty roots[1]!

/-! ## Kernel-Checked Soundness & Determinism Theorems (Standard Axioms Only) -/

/-- Every successfully compiled `CompiledData` carries an exact `64 B` `B2M16` `Address`. -/
theorem compileData_address_size {env : SchemaEnv} {ty : DataType} {val : DataVal}
    {fuel : Nat} {comp : CompiledData}
    (h : compileData env ty val fuel = .ok comp) :
    comp.address.hash.size = 64 := by
  unfold compileData at h
  split at h
  · cases h
  · cases hcol : collectValTables env fuel val (collectTypeTables ty {}) with
    | error e => simp [hcol, bind, Except.bind] at h
    | ok acc =>
      simp only [hcol, bind, Except.bind] at h
      cases hty : encodeDataTypeV6 acc.constRefs.toArray ty with
      | error e => simp [hty] at h
      | ok tyExpr =>
        simp only [hty] at h
        cases hval : encodeValV6 env acc.constRefs.toArray
            (acc.natBlobs.map Prod.fst).toArray (acc.strBlobs.map Prod.fst).toArray fuel val with
        | error e => simp [hval] at h
        | ok valExpr =>
          simp only [hval] at h
          cases hchk : checkConstantV6 (buildConstantV6 (.defn .defn .safe {} 0)
              acc.constRefs.toArray (acc.natBlobs.map Prod.fst).toArray
              (acc.strBlobs.map Prod.fst).toArray #[] #[tyExpr, valExpr]) with
          | error e => simp [hchk] at h
          | ok _ =>
            simp only [hchk] at h
            cases henc : encodeConstantV6 (buildConstantV6 (.defn .defn .safe {} 0)
                acc.constRefs.toArray (acc.natBlobs.map Prod.fst).toArray
                (acc.strBlobs.map Prod.fst).toArray #[] #[tyExpr, valExpr]) with
            | error e => simp [henc] at h
            | ok wb =>
              simp only [henc, pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact Address.b2m16Pure_size wb

/-- Canonical determinism: identical `(env, ty, val)` always yields bit-identical
`IxON v6` `wireBytes` and identical `64 B` `B2M16` `Address`. -/
theorem compileData_deterministic {env : SchemaEnv} {ty : DataType} {v1 v2 : DataVal}
    {fuel : Nat} {c1 c2 : CompiledData}
    (hv : v1 = v2)
    (h1 : compileData env ty v1 fuel = .ok c1)
    (h2 : compileData env ty v2 fuel = .ok c2) :
    c1.wireBytes = c2.wireBytes ∧ c1.address = c2.address := by
  subst hv
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- Fail-closed tamper detection: `decodeCompiled` ALWAYS rejects any `CompiledData`
whose `address` does not match `Address.b2m16Pure wireBytes`. -/
theorem decodeCompiled_rejects_tampered_address {env : SchemaEnv} {ty : DataType}
    {comp : CompiledData} {fuel : Nat}
    (hne : Address.b2m16Pure comp.wireBytes ≠ comp.address) :
    ∃ err, decodeCompiled env ty comp fuel = .error err := by
  exact ⟨.decodeError "B2M16 address mismatch against wireBytes (tampered artifact)", by
    simp [decodeCompiled, hne]⟩

end IxDE.IxonData

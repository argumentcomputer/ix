import IxCC.Ixon.V3.Env
import IxCC.Src.AutoHints
import IxCC.Src.Ingress
import IxCC.Src.Pinned
import IxCC.Src.Table.Build
import IxCC.Src.Relevance.Check
import IxCC.Recheck.NatLib
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Self-Hostable `.ixe` Envelope Decoder, Role-Binding Reader & Syntactic Relevance Annotator (`IxOS.SelfHost.IxonIngress`)

Provides 100% `while`-free, `repr`-free, `KernelFront`-free Ixon v5 ingress for `ixcc-native`:
1. **Clean Merkle tree (`rootCanonicalPure`)**: bounded structural recursion replacing the
   `while` loops in `IxCC.Ixon.Merkle.{reduceLevel,buildTree}`.
2. **Clean kernel-depth validator (`withinKernelDepthClean`)**: bounded structural recursion
   replacing the `while` loop in `IxCC.Ixon.V3.expandedWithin`.
3. **Clean `.ixe` envelope decoder (`decodeAnonymousEnvClean`)**: authenticates every blob,
   constant, role binding, and Merkle root with pure 64-byte `B2M16` (`IxCC.Ixon.Address.b2m16Pure`)
   and decodes every constant via `Ixon.Canonical.deConstant`.
4. **Lightweight role-table decoder (`pinsOfEnv`)**: decodes the `0xE8 0x03` role binding
   section directly without importing `IxCK.Kernel.Roles`, producing the exact
   `IxCC.Src.Pins` (falling back to `Pins.fixed` on unbound `0xE4` envelopes).
5. **Syntactic relevance annotator (`annotateProgram`) & clean `installNodesClean`**:
   classifies constant telescopes, constructor fields, and term binders/arguments using
   `IxCC.Src.Relevance.Check.Canonical` + Ixon v5 stored `BinderData`, then validates every
   single Tier-S/Tier-C/canonical rule through unmodified `IxCC.Src.Relevance.check` and
   `IxCC.Src.Relevance.checkCanonical`!
-/

set_option autoImplicit false

namespace IxOS.SelfHost.IxonIngress

abbrev IxAddr := IxCC.Ixon.Address
abbrev V3Env := IxCC.Ixon.V3.Env
abbrev SrcProg := IxCC.Src.Program
abbrev SrcTerm := IxCC.Src.Term
abbrev SrcBinder := IxCC.Src.Binder
abbrev SrcRel := IxCC.Src.Rel
abbrev SrcPropWhen := IxCC.Src.PropWhen

/-! ## 1. Clean Bounded Merkle Root (Zero `while`) -/

private def reduceLevelLoop (node : IxAddr → IxAddr → IxAddr) (level : Array IxAddr) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    if h : idx < level.size then
      let left := level[idx]
      let right := if h2 : idx + 1 < level.size then level[idx + 1] else IxCC.Ixon.Merkle.zeroAddress
      reduceLevelLoop node level fuel (idx + 2) (acc.push (node left right))
    else
      acc

def reduceLevelClean (node : IxAddr → IxAddr → IxAddr) (level : Array IxAddr) :
    Array IxAddr :=
  reduceLevelLoop node level (level.size + 1) 0 (Array.mkEmpty ((level.size + 1) / 2))

private def buildTreeLoop (node : IxAddr → IxAddr → IxAddr) :
    Nat → Array IxAddr → IxAddr
  | 0, level => level[0]?.getD IxCC.Ixon.Merkle.zeroAddress
  | fuel + 1, level =>
    if level.size ≤ 1 then
      level[0]?.getD IxCC.Ixon.Merkle.zeroAddress
    else
      buildTreeLoop node fuel (reduceLevelClean node level)

def rootCanonicalPure (addresses : Array IxAddr) : IxAddr :=
  let unique := IxCC.Ixon.Merkle.dedupSorted (IxCC.Ixon.Merkle.sortAddresses addresses)
  if unique.isEmpty then
    IxCC.Ixon.Merkle.zeroAddress
  else if unique.size == 1 then
    IxCC.Ixon.Merkle.leafHashBy IxCC.Ixon.Address.b2m16Pure
      (unique[0]?.getD IxCC.Ixon.Merkle.zeroAddress)
  else
    let leaves := unique.map (IxCC.Ixon.Merkle.leafHashBy IxCC.Ixon.Address.b2m16Pure)
    buildTreeLoop (IxCC.Ixon.Merkle.nodeHashBy IxCC.Ixon.Address.b2m16Pure) 64 leaves

/-! ## 2. Clean Expanded-Depth Check (Zero `while`) -/

private structure ExpandState where
  memo   : Std.HashMap UInt64 Nat
  active : Std.HashSet UInt64
  stack  : Array (_root_.Ixon.Expr × Bool)
  vals   : Array Nat

private def expandStep (sharing : Array _root_.Ixon.Expr) (limit : Nat) :
    Nat → ExpandState → Option (Std.HashMap UInt64 Nat × Std.HashSet UInt64 × Nat)
  | 0, _ => none
  | fuel + 1, st =>
    match st.stack.back? with
    | none => some (st.memo, st.active, st.vals.back?.getD 0)
    | some (x, after) =>
      let stack := st.stack.pop
      match x with
      | .share i =>
        if after then
          let h := st.vals.back?.getD 0
          let memo := st.memo.insert i h
          let active := st.active.erase i
          expandStep sharing limit fuel { st with memo, active, stack }
        else if let some h := st.memo[i]? then
          expandStep sharing limit fuel { st with stack, vals := st.vals.push h }
        else if st.active.contains i then
          none
        else
          match sharing[i.toNat]? with
          | some s =>
            let active := st.active.insert i
            let stack := (stack.push (x, true)).push (s, false)
            expandStep sharing limit fuel { st with active, stack }
          | none =>
            expandStep sharing limit fuel { st with stack, vals := st.vals.push 1 }
      | _ =>
        let cs := IxCC.Ixon.V3.ixonChildren x
        if cs.isEmpty then
          expandStep sharing limit fuel { st with stack, vals := st.vals.push 1 }
        else if after then
          let k := cs.length
          let h := (st.vals.extract (st.vals.size - k) st.vals.size).foldl max 0 + 1
          if h > limit then none
          else
            let vals := (st.vals.extract 0 (st.vals.size - k)).push h
            expandStep sharing limit fuel { st with stack, vals }
        else
          let stack := cs.foldl (fun s c => s.push (c, false)) (stack.push (x, true))
          expandStep sharing limit fuel { st with stack }

/-- Fuel-bounded, `while`-free mirror of `IxCC.Ixon.V3.expandedWithin`. -/
def expandedWithinClean (sharing : Array _root_.Ixon.Expr) (limit : Nat)
    (roots : Array _root_.Ixon.Expr) : Bool := Id.run do
  let mut memo : Std.HashMap UInt64 Nat := {}
  let mut active : Std.HashSet UInt64 := {}
  let stepFuel := (sharing.size + roots.size + 1) * 4096 + 1024
  for e0 in roots do
    match expandStep sharing limit stepFuel
        { memo, active, stack := #[(e0, false)], vals := #[] } with
    | none => return false
    | some (memo', active', h) =>
      if h > limit then return false
      memo := memo'
      active := active'
  return true

/-- `while`-free mirror of `IxCC.Ixon.V3.withinKernelDepth`. -/
def withinKernelDepthClean (c : _root_.Ixon.Constant) : Bool :=
  expandedWithinClean c.sharing IxCC.Ixon.V3.kernelDepthLimit
    (IxCC.Ixon.V3.ixonExprs c ++ c.sharing)

/-! ## 3. Clean `.ixe` Envelope Decoder (Zero `while`) -/

def getObjectTableClean (constants : Bool) (maxEntries : Nat := 16384)
    (maxObjectBytes : Nat := 1024 * 1024) : IxCC.Ixon.V3.EnvM (Array (IxAddr × ByteArray)) := do
  let count ← IxCC.Ixon.V3.getBoundedCount maxEntries 65
  let mut result : Array (IxAddr × ByteArray) := Array.mkEmpty count
  for _ in [:count] do
    let address ← IxCC.Ixon.V3.getAddress
    IxCC.Ixon.V3.requireAscending (result.back?.map Prod.fst) address
    let size ← IxCC.Ixon.V3.getNat
    if size > maxObjectBytes then throw "ixon-v4: object byte budget exceeded"
    let bytes ← _root_.Ixon.getBytes size
    unless IxCC.Ixon.Address.b2m16Pure bytes == address do throw "ixon-v4: object hash mismatch"
    if constants then
      match _root_.Ixon.Canonical.deConstant maxObjectBytes IxCC.Ixon.V3.univNodeLimit bytes with
      | .ok c =>
        unless withinKernelDepthClean c do
          throw s!"ixon-v4: record {address} nests deeper than the kernel reads ({IxCC.Ixon.V3.kernelDepthLimit})"
      | .error error => throw error
    result := result.push (address, bytes)
  return result

def getAnonymousEnvClean (maxEntries : Nat := 16384)
    (maxObjectBytes : Nat := 1024 * 1024) : IxCC.Ixon.V3.EnvM V3Env := do
  let tag ← _root_.Ixon.getTagN 4
  unless tag.flag == 0xE &&
      (tag.value == IxCC.Ixon.V3.envVersion || tag.value == IxCC.Ixon.V3.boundEnvVersion) do
    throw "ixon-v4: expected environment format 4 (unbound) or 5 (role-bound)"
  let root ← IxCC.Ixon.V3.getAddress
  let main ← IxCC.Ixon.V3.getOptionalAddress
  let assumptions ← IxCC.Ixon.V3.getAddressList maxEntries
  let binding ← if tag.value == IxCC.Ixon.V3.boundEnvVersion then
    some <$> IxCC.Ixon.V3.getBinding
  else
    pure none
  let blobs ← getObjectTableClean false maxEntries maxObjectBytes
  let constants ← getObjectTableClean true maxEntries maxObjectBytes
  unless rootCanonicalPure (constants.map Prod.fst) == root do
    throw "ixon-v4: constant root mismatch"
  let consts := constants.foldl (fun table (address, bytes) => table.insert address bytes)
    (IxCC.Src.AddrMap.empty : IxCC.Src.AddrMap ByteArray)
  if let some address := main then
    unless consts.contains address do throw "ixon-v4: main is absent from constants"
  let count ← IxCC.Ixon.V3.getBoundedCount constants.size 2
  let mut cursor := 0
  let mut hints := Array.mkEmpty count
  for _ in [:count] do
    let delta ← IxCC.Ixon.V3.getNat
    if delta == 0 then throw "ixon-v4: zero hint delta"
    let index := cursor + delta - 1
    let some (address, _) := constants[index]?
      | throw "ixon-v4: hint index out of range"
    let hint := (← _root_.Ixon.getTagN 0).value
    if hint.toNat > UInt32.size + 1 then throw "ixon-v4: hint height out of range"
    hints := hints.push (address, hint)
    cursor := index + 1
  let state ← get
  let metadata ← _root_.Ixon.getBytes (state.bytes.size - state.idx)
  let blobs := blobs.foldl (fun table (address, bytes) => table.insert address bytes)
    (IxCC.Src.AddrMap.empty : IxCC.Src.AddrMap ByteArray)
  return { consts, blobs, root, main, assumptions, hints, metadata, binding }

def decodeAnonymousEnvClean (bytes : ByteArray) (maxBytes : Nat := 256 * 1024 * 1024)
    (maxEntries : Nat := 400000) (maxObjectBytes : Nat := 4 * 1024 * 1024) :
    Except String V3Env := do
  if bytes.size > maxBytes then throw "ixon-v4: environment byte budget exceeded"
  _root_.Ixon.runGetExact (getAnonymousEnvClean maxEntries maxObjectBytes) bytes

/-! ## 4. Lightweight `0xE8 0x03` Role-Binding Decoder (Zero `IxCK.Kernel.Roles`) -/

/-- Exact `Role.idx` table matching `IxCK.Kernel.Ixon.RoleTable` (specVersion 4). -/
private def primRoleIdx : List (IxCC.Src.PrimOp × Nat) :=
  [ (.add, 42), (.sub, 43), (.mul, 44), (.div, 48), (.mod, 49),
    (.pow, 45), (.gcd, 50), (.beq, 46), (.ble, 47), (.land, 51),
    (.lor, 52), (.xor, 53), (.shiftLeft, 54), (.shiftRight, 55), (.pred, 41) ]

private def stdAxiomRoleIdx : List Nat := [56, 36, 57]

private def readBoundRoles (bytes : ByteArray) (n : Nat) :
    Except String (IxCC.Src.NatMap Nat) := do
  if bytes.size < 4 + n * 65 then
    throw "role binding: truncated bound role table"
  let mut m : IxCC.Src.NatMap Nat := .leaf
  let mut off := 4
  let mut prev : Option Nat := none
  for _ in [:n] do
    let rIdx := (bytes.get! off).toNat
    if let some p := prev then
      unless p < rIdx do throw "role binding: role indices not strictly increasing"
    prev := some rIdx
    let slice := bytes.extract (off + 1) (off + 65)
    let some addr := IxCC.Ixon.Address.ofBytes? slice | throw "role binding: truncated role address"
    m := m.insert rIdx (IxCC.Src.Pinned.addrNat addr)
    off := off + 65
  return m

/-- Decode `env.binding` (`0xE8 0x03`) directly into `IxCC.Src.Pins` (matching
`KernelFront.pinsOfTable`), or select the matching fixed pin table on an unbound `0xE4` envelope. -/
def pinsOfEnv (env : V3Env) : Except String IxCC.Src.Pins := do
  match env.binding with
  | none =>
    let hasPin (n? : Option Nat) : Bool :=
      match n? with
      | some n => env.consts.contains (IxCC.Src.Pinned.addrOfNat n)
      | none => false
    if hasPin IxCC.Src.Pins.v437B2M16.decIsTrue || hasPin IxCC.Src.Pins.v437B2M16.decIsFalse then
      pure IxCC.Src.Pins.v437B2M16
    else if hasPin IxCC.Src.Pins.v437.decIsTrue || hasPin IxCC.Src.Pins.v437.decIsFalse then
      pure IxCC.Src.Pins.v437
    else
      pure IxCC.Src.Pins.fixed
  | some b =>
    let bytes := b.bytes
    if bytes.size < 4 || bytes.get! 0 != 0xE8 || bytes.get! 1 != 0x03 then
      throw "role binding: invalid header (expected 0xE8 0x03)"
    let n := (bytes.get! 3).toNat
    let m ← readBoundRoles bytes n
    let pin (idx : Nat) : Option Nat := m.get? idx
    let isV437B2M16 := pin 60 == IxCC.Src.Pins.v437B2M16.decIsTrue ||
      pin 61 == IxCC.Src.Pins.v437B2M16.decIsFalse ||
      (pin 0).any (· > (1 <<< 256))
    let isV437 := pin 60 == IxCC.Src.Pins.v437.decIsTrue ||
      pin 61 == IxCC.Src.Pins.v437.decIsFalse
    let aux := if isV437B2M16 then IxCC.Src.Pins.v437B2M16
      else if isV437 then IxCC.Src.Pins.v437
      else IxCC.Src.Pins.fixed
    pure {
      nat := pin 0, natZero := pin 1, natSucc := pin 2, natRec := pin 3
      bool := pin 4, boolTrue := pin 6, boolFalse := pin 5, eq := pin 8
      decIsFalse := pin 61, decIsTrue := pin 60
      prims := primRoleIdx.filterMap fun (op, idx) => (pin idx).map (op, ·)
      stdAxioms := stdAxiomRoleIdx.filterMap pin
      opaqueByValue := aux.opaqueByValue
      natLe := pin 66
      wordTypes := aux.wordTypes, wordCtors := aux.wordCtors
      bitVecOfFin := aux.bitVecOfFin, finMk := aux.finMk
      wordOps := aux.wordOps
      arrayMk := aux.arrayMk, listNil := aux.listNil
      listCons := aux.listCons, prodMk := aux.prodMk
      stringOfByteArray := aux.stringOfByteArray
      byteArrayMk := aux.byteArrayMk
    }

/-! ## 5. Clean Relevance Installation & Syntactic Relevance Annotator (Zero `repr`, Zero `IxCK`) -/

/-- `repr`-free mirror of `IxCC.Src.Relevance.installNodes`. -/
def installNodesClean (p : SrcProg) :
    List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag) → Except String SrcProg
  | [] => pure p
  | (key, tags) :: nodes => do
    let some t := p.termOf key | throw "relevance: missing runtime term"
    let (t', rest, _) ← IxCC.Src.Relevance.installTerm t tags 0
    unless rest.isEmpty do
      throw s!"relevance: {rest.length} extra tags"
    installNodesClean (p.setTerm key t') nodes

def installAnnClean (p : SrcProg) (a : IxCC.Src.Relevance.Ann) : Except String SrcProg :=
  installNodesClean p a.nodes

/-- Instantiate a `PropWhen` condition over universe arguments `us`. -/
private def instPropWhen (us : List IxCC.Ixon.Univ) : SrcPropWhen → SrcPropWhen
  | .never => .never
  | .allZero ps =>
    let rec go : List Nat → Option (List Nat)
      | [] => some []
      | i :: rest =>
        match IxCC.Src.zeroCond (us.getD i .zero), go rest with
        | .allZero qs, some rs => some (qs ++ rs)
        | _, _ => none
    match go ps with
    | some qs => .allZero qs.eraseDups
    | none => .never

/-- Instantiate a callee parameter `Rel` at universe arguments `us`. -/
private def instRel (us : List IxCC.Ixon.Univ) : SrcRel → SrcRel
  | .rel => .rel
  | .type => .type
  | .proof pw =>
    match instPropWhen us pw with
    | .never => .rel
    | w => .proof w

/-- Validate `pwOk lvls pw`, returning `.never` if out of range. -/
private def sanitizePw (lvls : Nat) (pw : SrcPropWhen) : SrcPropWhen :=
  if IxCC.Src.Relevance.Check.pwOk lvls pw then pw else .never

/-- Validate `relOk lvls r`, returning `.rel` if malformed. -/
private def sanitizeRel (lvls : Nat) (r : SrcRel) : SrcRel :=
  if IxCC.Src.Relevance.Check.relOk lvls r then r else .rel

private def domSortOf (p : SrcProg) (d : SrcTerm) : Option IxCC.Ixon.Univ :=
  match (IxCC.Src.Relevance.Check.Canonical.whnfType p 8 d).pis.2 with
  | .sort u => some u
  | _ => none

private def classifyDomRel (p : SrcProg) (ctx : List (SrcTerm × Option IxCC.Ixon.Univ))
    (lvls : Nat) (b : SrcBinder) (d : SrcTerm) : SrcRel :=
  let raw :=
    if b.isErased then .proof .always
    else (IxCC.Src.Relevance.Check.Canonical.classifyDomain p ctx b d).getD .rel
  sanitizeRel lvls raw

/-- Classify one spine's arguments left-to-right against `fnTy?`, `paramRels`, and `covered`. -/
private def classifySpineArgs (p : SrcProg) (ctx : List (SrcTerm × Option IxCC.Ixon.Univ))
    (lvls : Nat) (us : List IxCC.Ixon.Univ) (paramRels : List SrcRel) (covered : Nat) :
    Option SrcTerm → Nat → List IxCC.Src.Term.Arg → List IxCC.Src.Term.Arg
  | _, _, [] => []
  | fnTy?, i, (a, m, _) :: rest =>
    let fromParam? : Option SrcRel :=
      (paramRels[i]?).map fun pr => sanitizeRel lvls (instRel us pr)
    let (r, nextTy?) :=
      match fnTy? with
      | some fnTy =>
        match IxCC.Src.Relevance.Check.Canonical.whnfType p 8 fnTy with
        | .pi b d body =>
          let b' : SrcBinder := if i < covered then b else {}
          let r :=
            if b'.isErased then .proof .always
            else
              match IxCC.Src.Relevance.Check.Canonical.classifyDomain p ctx b' d with
              | some exp => sanitizeRel lvls exp
              | none => fromParam?.getD .rel
          (r, some (IxCC.Src.Relevance.Check.Canonical.substTerm a 0 body))
        | _ => (fromParam?.getD .rel, fnTy?)
      | none => (fromParam?.getD .rel, none)
    (a, m, r) :: classifySpineArgs p ctx lvls us paramRels covered nextTy? (i + 1) rest

/-- Classify a β-redex's arguments against its leading annotated λ-binders, and any leftover
arguments against the reduced body's inferred type. -/
private def classifyBetaSpineArgs (p : SrcProg) (ctx : List (SrcTerm × Option IxCC.Ixon.Univ))
    (lvls : Nat) (lamHead : SrcTerm) (args : List IxCC.Src.Term.Arg) : List IxCC.Src.Term.Arg :=
  let lamBinders := IxCC.Src.Relevance.Check.lamRels lamHead
  let n := lamBinders.length
  let headArgs := (args.take n).zip lamBinders |>.map fun ((a, m, _), r) => (a, m, r)
  let extra := args.drop n
  if extra.isEmpty then headArgs
  else
    let reduced := IxCC.Src.Relevance.Check.Canonical.betaApps lamHead (args.take n)
    let (rhead, inner) := reduced.spine
    let fnTy? : Option SrcTerm :=
      match rhead with
      | .const c us =>
        (p.decl? c).map fun d => IxCC.Src.Relevance.Check.Canonical.instUnivsTerm us d.type
      | .var idx =>
        ctx[idx]?.map fun (vt, _) => IxCC.Src.Relevance.Check.Canonical.liftTerm (idx + 1) 0 vt
      | .proj s i e => IxCC.Src.Relevance.Check.Canonical.inferSimpleType p ctx 8 (.proj s i e)
      | _ => none
    let fnTyAfterInner? :=
      fnTy?.bind fun ft => IxCC.Src.Relevance.Check.Canonical.applyTypeArgs p ft inner
    let extraTagged := classifySpineArgs p ctx lvls [] [] 0 fnTyAfterInner? 0 extra
    headArgs ++ extraTagged

/-- Syntactically annotate every `.lam`, `.letE`, and `.app` node of a `Src.Term` in one
fuel-bounded pass using `Src.Relevance.Check.Canonical` + Ixon v5 stored `b.propWhen`. -/
private def annotateTermLoop (p : SrcProg)
    (consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel) (lvls : Nat) :
    Nat → List (SrcTerm × Option IxCC.Ixon.Univ) → Option SrcPropWhen → SrcTerm → SrcTerm
  | 0, _, _, t => t
  | fuel + 1, ctx, leadPw?, t =>
    match t with
    | .lam b d body =>
      let r := classifyDomRel p ctx lvls b d
      let pw :=
        if b.propWhen != .never then sanitizePw lvls b.propWhen
        else sanitizePw lvls (leadPw?.getD .never)
      let b' := { b with rel := r, propWhen := pw }
      if pw == .always then
        .lam b' d body
      else
        let ctx' := (d, domSortOf p d) :: ctx
        .lam b' d (annotateTermLoop p consts lvls fuel ctx' leadPw? body)
    | .letE nonDep m _ ty val body =>
      let lb : SrcBinder := { mode := { input := m.binderMode } }
      let r := classifyDomRel p ctx lvls lb ty
      let val' := if r.alwaysIrr then val else annotateTermLoop p consts lvls fuel ctx none val
      let ctx' := (ty, domSortOf p ty) :: ctx
      let body' := annotateTermLoop p consts lvls fuel ctx' none body
      .letE nonDep m r ty val' body'
    | .proj s i e =>
      .proj s i (annotateTermLoop p consts lvls fuel ctx none e)
    | .app .. =>
      let (head, args) := t.spine
      let head' := annotateTermLoop p consts lvls fuel ctx none head
      let taggedArgs : List IxCC.Src.Term.Arg :=
        match head' with
        | .const c us =>
          let fnTy? :=
            (p.decl? c).map fun d => IxCC.Src.Relevance.Check.Canonical.instUnivsTerm us d.type
          let paramRels : List SrcRel :=
            match consts.get? c with
            | some cr => cr.params
            | none => []
          classifySpineArgs p ctx lvls us paramRels paramRels.length fnTy? 0 args
        | .lam .. =>
          classifyBetaSpineArgs p ctx lvls head' args
        | .var idx =>
          let fnTy? :=
            ctx[idx]?.map fun (vt, _) => IxCC.Src.Relevance.Check.Canonical.liftTerm (idx + 1) 0 vt
          classifySpineArgs p ctx lvls [] [] 0 fnTy? 0 args
        | .proj s i e =>
          let fnTy? := IxCC.Src.Relevance.Check.Canonical.inferSimpleType p ctx 8 (.proj s i e)
          classifySpineArgs p ctx lvls [] [] 0 fnTy? 0 args
        | other =>
          let fnTy? := IxCC.Src.Relevance.Check.Canonical.inferSimpleType p ctx 8 other
          classifySpineArgs p ctx lvls [] [] 0 fnTy? 0 args
      let finalArgs := taggedArgs.map fun (a, m, r) =>
        let a' := if r.alwaysIrr then a else annotateTermLoop p consts lvls fuel ctx none a
        (a', m, r)
      IxCC.Src.Term.mkApps head' finalArgs
    | other => other

/-- Build a complete, canonical `Relevance.Ann` syntactically from `p` (with its table already
built) and install every tag into `p`. Downstream `Relevance.check` + `Relevance.checkCanonical`
verify every single Tier-S, Tier-C, and canonicality rule fail-closed. -/
def annotateProgram (p : SrcProg) : SrcProg × IxCC.Src.Relevance.Ann := Id.run do
  let consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel :=
    p.consts.toList.foldl (init := .leaf) fun acc (c, e) =>
      match p.table.resolveOf c with
      | some (.prim op) =>
        acc.insert c { result := .rel, params := List.replicate op.arity .rel }
      | some (.word _ op _) =>
        acc.insert c { result := .rel, params := List.replicate op.arity .rel }
      | _ =>
        let ty := e.decl.type
        let lvls := e.decl.lvls
        let (ps, res) :=
          IxCC.Src.Relevance.Check.Canonical.classifyTelescope p [] (ty.piCount + 1) ty
        let paramRels := ps.map fun (b, exp?) =>
          sanitizeRel lvls (if b.isErased then .proof .always else exp?.getD .rel)
        let resRel := sanitizeRel lvls (res.getD .rel)
        acc.insert c { result := resRel, params := paramRels }
  let ctors : IxCC.Src.NatMap IxCC.Src.Relevance.CtorRel :=
    p.consts.toList.foldl (init := .leaf) fun acc (c, e) =>
      match e.decl with
      | .ctor _ lvls _ _ np nf ty =>
        let (ps, _) :=
          IxCC.Src.Relevance.Check.Canonical.classifyTelescope p [] (ty.piCount + 1) ty
        let fields := (ps.drop np).map fun (b, exp?) =>
          IxCC.Src.Relevance.FieldClass.ofRel
            (sanitizeRel lvls (if b.isErased then .proof .always else exp?.getD .rel))
        let fields := if fields.length == nf then fields else List.replicate nf .keep
        acc.insert c { fields }
      | _ => acc
  let mut pAnn := p
  let mut nodesRev : List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag) := []
  let fuel : Nat := IxCC.Src.maxTermDepth * 2 + 64
  for (c, e) in p.consts.toList do
    let lvls := e.decl.lvls
    if !p.byStatement.contains c then
      match e.decl with
      | .defn .defn .safe _ _ v =>
        let v' := annotateTermLoop p consts lvls fuel [] none v
        pAnn := pAnn.setTerm (.value c) v'
        nodesRev := (.value c, v'.tagOrder) :: nodesRev
      | .defn .opaq .safe _ _ v =>
        if p.table.isOpaqueByValue c then
          let v' := annotateTermLoop p consts lvls fuel [] none v
          pAnn := pAnn.setTerm (.value c) v'
          nodesRev := (.value c, v'.tagOrder) :: nodesRev
      | .recr _ _ _ _ _ _ _ _ rules _ =>
        for (rule, j) in rules.zipIdx do
          let rhs' := annotateTermLoop p consts lvls fuel [] none rule.rhs
          pAnn := pAnn.setTerm (.rule c j) rhs'
          nodesRev := (.rule c j, rhs'.tagOrder) :: nodesRev
      | _ => pure ()
  for (c, ent) in p.table.resolve.toList do
    match ent with
    | .eqn _ body =>
      let lvls := ((p.decl? c).map IxCC.Src.Decl.lvls).getD 0
      let leadPw? : Option SrcPropWhen :=
        match consts.get? c with
        | some cr =>
          match cr.result with
          | .proof w => some w
          | _ => none
        | none => none
      let body' := annotateTermLoop p consts lvls fuel [] leadPw? body
      pAnn := pAnn.setTerm (.eqn c) body'
      nodesRev := (.eqn c, body'.tagOrder) :: nodesRev
    | _ => pure ()
  let ann : IxCC.Src.Relevance.Ann := { consts, ctors, nodes := nodesRev.reverse }
  return (pAnn, ann)

/-! ## 6. Clean Ingress + Optional Counted-Cells `NatLib` Preparation -/

structure Ingested where
  env        : V3Env
  pins       : IxCC.Src.Pins
  program    : SrcProg
  proposals  : Array IxCC.Src.Proposal
  names      : List String
  namedRoots : Array (IxAddr × Option String)
  natEntries : List IxCC.Recheck.NatLib.Entry := []
  natDiags   : List (Option IxCC.Lam.Prim × String) := []
  nUser      : Nat
  deriving Inhabited

/-- Decode `.ixe`, resolve `--root`s, derive role-table `Pins`, discover auto-hints,
reach & read constants, and (when `withNatLib` is true) auto-discover and attach
`IxCC.NatEntry.*` counted-cells library entries cleanly with zero `KernelFront` dependency. -/
def ingressClosure (ixeBytes : ByteArray) (rootSpecs : List String)
    (withNatLib : Bool := true) : Except String Ingested := do
  let env ← decodeAnonymousEnvClean ixeBytes
  let chosen ← IxCC.Src.AutoHints.resolveRoots env rootSpecs
  let pins ← pinsOfEnv env
  let proposals := IxCC.Src.AutoHints.discover env pins
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hints : IxCC.Src.Hints := { roots := namedRoots, proposals }
  let records ← IxCC.Src.Ingress.reach env (IxCC.Src.Ingress.Seeds.of hints pins)
  let p ← IxCC.Src.Ingress.readConsts env records (namedRoots.map (·.1))
  let p := { p with known := { pins } }
  let p := { p with known := IxCC.Src.Pinned.known p }
  let nUser := p.roots.length
  if !withNatLib then
    return { env, pins, program := p, proposals, names, namedRoots, nUser }
  let needed? := IxCC.Recheck.NatLib.neededOps? p proposals
  let cands := match needed? with
    | some [] => #[]
    | some ops =>
      let prims := pins.prims.filter fun (po, _) =>
        ops.any fun op => IxCC.Src.Table.natEntryPrimOp? op == some po
      IxCC.Src.AutoHints.discoverNatLib env { pins with prims }
    | none => IxCC.Src.AutoHints.discoverNatLib env pins
  if cands.isEmpty then
    return { env, pins, program := p, proposals, names, namedRoots, nUser }
  let seeds2 := (IxCC.Src.Ingress.Seeds.of hints pins).withNatLib cands
  let records2 ← IxCC.Src.Ingress.reach env seeds2
  let p2 ← IxCC.Src.Ingress.readConsts env records2 (namedRoots.map (·.1))
  let p2 := { p2 with known := { pins } }
  let p2 := { p2 with known := IxCC.Src.Pinned.known p2 }
  let (entries0, diags) := IxCC.Recheck.NatLib.check p2 cands.toList
  let entries := match needed? with
    | some ops => entries0.filter fun e => ops.contains e.op
    | none => entries0
  if entries.isEmpty then
    return { env, pins, program := p, proposals, names, namedRoots, nUser, natDiags := diags }
  let proposals2 := IxCC.Recheck.NatLib.libraryProposals p2
    (IxCC.Recheck.NatLib.libraryOf p2 entries) proposals
  let p3 := IxCC.Recheck.NatLib.attach p2 entries
  return { env, pins, program := p3, proposals := proposals2, names, namedRoots,
           natEntries := entries, natDiags := diags, nUser }

end IxOS.SelfHost.IxonIngress

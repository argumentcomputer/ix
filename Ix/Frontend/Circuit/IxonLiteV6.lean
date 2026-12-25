/-
  Ix.Frontend.Circuit.IxonLiteV6: Exact `64 B` `B2M16` `ConstantV6` Compiler &
  Hash-Parity Verifier (retiring `FLAG_FULL_COMPILER`).

  Capabilities beyond v5 `IxonLite`:
  - Exact `64 B` `B2M16` `ConstantV6` wire bytes via `Ixon.V6.Codec.encodeDagV6` /
    `encodeConstantV6`, admitted by `O(N)` `Ixon.V6.WireCheck.checkConstantV6` and
    expanded by `Ixon.V6.Bijectivity.expandDagV6`.
  - Mutual SCCs (`Ix.Frontend.Canon.{canonicalizeInductiveBlock, canonicalizeElaboratedDefs}`)
    emitting `.muts` blocks with `.iPrj`, `.cPrj`, `.rPrj`, `.dPrj` projections.
  - Nested & reflexive inductives (`numNested > 0`, `isReflexive = true`).
  - Advice `canonUniv` validated against `Ix.CompileCert.CanonUnivEmit.canonUniv_eval`
    and `Ix.CompileCert.univEval` (exact canonical form + valuation equivalence).
  - Full `.lam` / `.all` / `.letE` / `.field` / `.defAsserts` contracts (`AllMode`,
    `LetMode`, `FieldModes`, `DefAsserts`), enforcing `.thm` mode/asserts bans.
  - `RoleTableV6` (`0xE8 0x0C`) binding and demand-gated `STR` Tier 1A validation.
  - Canonical `MerkleV1` root over claimable `64 B` `AddressV1` constant addresses.
  - Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
-/
import Ix.Address.Pure
import Ix.Merkle
import Ix.IxonUniv
import Ix.IxonV6.RoleTableV6
import Ix.Frontend.CanonBlock
import IxCK.Ixon.V6.Types
import IxCK.Ixon.V6.BigNatV6
import IxCK.Ixon.V6.CodecV6
import IxCK.Ixon.V6.WireCheckV6
import IxCK.Ixon.V6.Bijectivity
import Ix.CompileCert.UniverseEval
import Ix.CompileCert.CanonUnivEmit

set_option autoImplicit false

namespace Ix.Frontend.Circuit.IxonLiteV6

open _root_.Ix
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.Canon
open _root_.Ix.IxonV6.RoleTableV6
open _root_.Ixon
open _root_.Ixon.V6
open _root_.Ixon.V6.BigNat
open _root_.Ixon.V6.Codec
open _root_.Ixon.V6.WireCheck
open _root_.Ixon.V6.Bijectivity

/-! ## Section 1: `FLAG_FULL_COMPILER` Retirement & `64 B` `B2M16` Address Helpers -/

/-- Retired `FLAG_FULL_COMPILER` bit (`0x10`); strictly forbidden under `IxonLiteV6`. -/
def FLAG_FULL_COMPILER_RETIRED : UInt8 := 0x10

def rejectFullCompilerFlags (flags : UInt8) : Except String Unit := do
  if (flags &&& FLAG_FULL_COMPILER_RETIRED) != 0 then
    throw "IxonLiteV6: FLAG_FULL_COMPILER (0x10) is retired and rejected"
  if (flags &&& 0xF0) != 0 then
    throw s!"IxonLiteV6: reserved flag bits set in {flags}"
  pure ()

def addr64OfV1 (a : AddressV1) : Addr64 := ⟨a.hash⟩
def addrV1Of64 (a : Addr64) : AddressV1 := ⟨a.hash⟩

def hashBytesV6 (bytes : ByteArray) : Addr64 :=
  addr64OfV1 (AddressV1.b2m16Pure bytes)

def hashNatBlobV6 (n : Nat) : Except String (Addr64 × ByteArray) := do
  let bs ← serBigNatV6 n
  pure (hashBytesV6 bs, bs)

def hashStrBlobV6 (s : String) : Addr64 × ByteArray :=
  let bs := s.toUTF8
  (hashBytesV6 bs, bs)

/-- Compute exact `64 B` `B2M16` content address of a `WireCheckV6`-checked `ConstantV6`. -/
def constantV6AddrChecked (c : ConstantV6) : Except String (Addr64 × ByteArray) := do
  checkConstantV6 c
  let bytes ← encodeConstantV6 c
  -- Confirm `decodeConstantV6Checked` round-trips identically (hash parity guarantee).
  let decoded ← decodeConstantV6Checked bytes
  unless decoded == c do
    throw "IxonLiteV6: ConstantV6 encode/decode parity mismatch"
  pure (hashBytesV6 bytes, bytes)

/-! ## Section 2: Advice `canonUniv` Validation Against `CanonUnivMeaning` -/

/-- Convert `Ix.Level` directly into raw `Ixon.Univ` relative to `lvlParams`. -/
def levelToRawUniv (lvlParams : List Ix.Name) : Ix.Level → Except String Ixon.Univ
  | .zero _     => .ok .zero
  | .succ u _   => return .succ (← levelToRawUniv lvlParams u)
  | .max a b _  => return .max (← levelToRawUniv lvlParams a) (← levelToRawUniv lvlParams b)
  | .imax a b _ => return .imax (← levelToRawUniv lvlParams a) (← levelToRawUniv lvlParams b)
  | .param nm _ =>
    match lvlParams.idxOf? nm with
    | some i => .ok (.var i.toUInt64)
    | none   => .error s!"IxonLiteV6: unbound universe parameter '{nm}'"
  | .mvar _ _   => .error "IxonLiteV6: universe metavariable in constant"

/-- Verify an untrusted advice `canonUniv` candidate against the exact canonicalizer
    `Ixon.canonUniv` (proved value-preserving by `CanonUnivEmit.canonUniv_eval`). -/
def checkAdviceCanonUniv (raw : Ixon.Univ) (advice : Ixon.Univ) : Except String Ixon.Univ := do
  let expected := Ixon.canonUniv raw
  unless advice == expected do
    throw "IxonLiteV6: advice canonUniv does not match canonical Ixon.canonUniv output"
  pure expected

/-- Semantic soundness theorem tying `checkAdviceCanonUniv` directly to `CanonUnivEmit.canonUniv_eval`
    (under `CanonUnivMeaning`'s `univEval`). -/
theorem checkAdviceCanonUniv_eval {raw advice out : Ixon.Univ}
    (h : checkAdviceCanonUniv raw advice = .ok out) (ρ : UInt64 → Nat) :
    Ix.CompileCert.univEval ρ out = Ix.CompileCert.univEval ρ raw := by
  unfold checkAdviceCanonUniv at h
  simp only [bind, Except.bind] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Ix.CompileCert.CanonUnivEmit.canonUniv_eval ρ raw
  · cases h

/-! ## Section 3: Full Contract Decoder (`.lam`, `.all`, `.letE`, `.field`, `.defAsserts`) -/

def ixContractKey : Ix.Name := Name.mkStr2 "ix" "contract"
def ixContractKindKey : Ix.Name := Name.mkStr ixContractKey "kind"
def ixContractCodeKey : Ix.Name := Name.mkStr ixContractKey "code"

def nameHasContractPrefix : Ix.Name → Bool
  | .anonymous _ => false
  | n@(.str pre _ _) => if n == ixContractKey then true else nameHasContractPrefix pre
  | .num pre _ _ => nameHasContractPrefix pre

def hasContractMeta (data : Array (Ix.Name × Ix.DataValue)) : Bool :=
  data.any fun (nm, _) => nameHasContractPrefix nm

/-- Decode a v4 `ix.contract` metadata frame into `(kind, code)`. -/
def decodeContractFrame (data : Array (Ix.Name × Ix.DataValue)) : Except String (Nat × Nat) := do
  unless data.size == 3 do
    throw "IxonLiteV6: malformed ix.contract metadata frame"
  let mut ver? : Option Nat := none
  let mut kind? : Option Nat := none
  let mut code? : Option Nat := none
  for (nm, val) in data do
    match val with
    | .ofNat n =>
      if nm == ixContractKey && ver?.isNone then ver? := some n
      else if nm == ixContractKindKey && kind?.isNone then kind? := some n
      else if nm == ixContractCodeKey && code?.isNone then code? := some n
      else throw "IxonLiteV6: duplicate or unknown ix.contract field"
    | _ => throw "IxonLiteV6: ix.contract field must be a Nat"
  match ver?, kind?, code? with
  | some 4, some k, some c =>
    unless c < 256 do throw "IxonLiteV6: reserved contract code bits"
    pure (k, c)
  | _, _, _ => throw "IxonLiteV6: unsupported or incomplete ix.contract frame"

def decodeAllModeV6 (code : Nat) : Except String AllMode :=
  match AllMode.ofCode? code.toUInt8 with
  | some m => .ok m
  | none   => .error s!"IxonLiteV6: invalid AllMode code {code}"

def decodeLetModeV6 (code : Nat) : Except String LetMode :=
  match LetMode.ofCode? code.toUInt8 with
  | some m => .ok m
  | none   => .error s!"IxonLiteV6: invalid LetMode code {code}"

def decodeDefAssertsV6 (code : Nat) : Except String DefAsserts :=
  let low := (code % 16).toUInt8
  let ext := (code / 16).toUInt8
  match DefAsserts.ofCodes? low ext with
  | some a => .ok a
  | none   => .error s!"IxonLiteV6: invalid DefAsserts code {code}"

/-- Decode constructor `FieldModes` from an `Array Ixon.BinderContract` of length `numFields`. -/
def fieldModesOfContracts (bcs : Array Ixon.BinderContract) (numParams numFields : Nat) :
    Except String (FieldModes numFields) := do
  let mut arr : Array FieldMode := Array.mkEmpty numFields
  for i in [0:numFields] do
    let bc := bcs.getD (numParams + i) default
    let fm : FieldMode :=
      if bc.value == .shared || bc.uses == .many then .inherited
      else .shared
    arr := arr.push fm
  if arr.all (· == .inherited) then
    pure .inherited
  else
    match FieldModes.listed? arr with
    | some fms => pure fms
    | none     => pure .inherited

/-! ## Section 4: Table Collection & `Ix.Expr → V6Expr` Lowering -/

structure V6Tables where
  constRefs : Array Addr64 := #[]
  natBlobs  : Array Addr64 := #[]
  strBlobs  : Array Addr64 := #[]
  univs     : Array Ixon.Univ := #[]
  blobs     : Array (Addr64 × ByteArray) := #[]
  usesStr   : Bool := false

def insertAddr64Sorted (xs : Array Addr64) (a : Addr64) : Array Addr64 :=
  if xs.contains a then xs
  else (xs.push a).qsort fun x y => x.cmpBytes y == .lt

def insertUnivSorted (xs : Array Ixon.Univ) (u : Ixon.Univ) : Array Ixon.Univ :=
  if xs.any (fun x => x == u) then xs
  else (xs.push u).qsort fun x y => Ixon.V6.Codec.bytesCmp (univBytes x) (univBytes y) == .lt

def insertBlobV6 (bs : Array (Addr64 × ByteArray)) (a : Addr64) (data : ByteArray) :
    Array (Addr64 × ByteArray) :=
  if bs.any (·.1 == a) then bs else bs.push (a, data)

def idxOfAddr64? (xs : Array Addr64) (a : Addr64) : Option UInt64 :=
  (xs.findIdx? (· == a)).map Nat.toUInt64

def idxOfUniv? (xs : Array Ixon.Univ) (u : Ixon.Univ) : Option UInt64 :=
  (xs.findIdx? (· == u)).map Nat.toUInt64

def addUnivListV6 (adviceMap : List (Ixon.Univ × Ixon.Univ)) (lvlParams : List Ix.Name)
    (lvls : List Ix.Level) (tbl : V6Tables) : Except String V6Tables := do
  let mut t := tbl
  for l in lvls do
    let raw ← levelToRawUniv lvlParams l
    let cu ← match adviceMap.find? (·.1 == raw) with
      | some (_, adv) => checkAdviceCanonUniv raw adv
      | none          => pure (Ixon.canonUniv raw)
    t := { t with univs := insertUnivSorted t.univs cu }
  pure t

def collectExprTablesV6 (addrEnv : NameMap Addr64) (mutCtx : NameMap Nat)
    (adviceMap : List (Ixon.Univ × Ixon.Univ)) (lvlParams : List Ix.Name)
    (e : Ix.Expr) (tbl : V6Tables) : Except String V6Tables := do
  match e with
  | .bvar _ _ => pure tbl
  | .sort lvl _ => addUnivListV6 adviceMap lvlParams [lvl] tbl
  | .const nm lvls _ =>
    let t1 ← addUnivListV6 adviceMap lvlParams lvls.toList tbl
    if mutCtx.contains nm then pure t1
    else
      match addrEnv.get? nm with
      | some a => pure { t1 with constRefs := insertAddr64Sorted t1.constRefs a }
      | none   => throw s!"IxonLiteV6: unresolved constant reference '{nm}'"
  | .app fn arg _ =>
    let t1 ← collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams fn tbl
    collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams arg t1
  | .lam _ ty body _ _ | .forallE _ ty body _ _ =>
    let t1 ← collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams ty tbl
    collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams body t1
  | .letE _ ty val body _ _ =>
    let t1 ← collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams ty tbl
    let t2 ← collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams val t1
    collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams body t2
  | .lit (.natVal n) _ =>
    if n < twoPow64 then
      pure tbl
    else
      let (a, bs) ← hashNatBlobV6 n
      pure { tbl with
        natBlobs := insertAddr64Sorted tbl.natBlobs a
        blobs := insertBlobV6 tbl.blobs a bs }
  | .lit (.strVal s) _ =>
    let (a, bs) := hashStrBlobV6 s
    pure { tbl with
      strBlobs := insertAddr64Sorted tbl.strBlobs a
      blobs := insertBlobV6 tbl.blobs a bs
      usesStr := true }
  | .proj typeName _ struct _ =>
    match addrEnv.get? typeName with
    | none => throw s!"IxonLiteV6: unresolved projection type '{typeName}'"
    | some a =>
      let t1 := { tbl with constRefs := insertAddr64Sorted tbl.constRefs a }
      collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams struct t1
  | .mdata kv inner _ =>
    if hasContractMeta kv then
      let _ ← decodeContractFrame kv
      collectExprTablesV6 addrEnv mutCtx adviceMap lvlParams inner tbl
    else
      throw "IxonLiteV6: non-contract metadata is rejected"
  | .fvar _ _ => throw "IxonLiteV6: free variable in constant"
  | .mvar _ _ => throw "IxonLiteV6: metavariable in constant"

def lowerLevelsV6 (tbl : V6Tables) (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (lvlParams : List Ix.Name) (lvls : Array Ix.Level) : Except String (Array UInt64) := do
  let mut out := Array.mkEmpty lvls.size
  for l in lvls do
    let raw ← levelToRawUniv lvlParams l
    let cu ← match adviceMap.find? (·.1 == raw) with
      | some (_, adv) => checkAdviceCanonUniv raw adv
      | none          => pure (Ixon.canonUniv raw)
    let some idx := idxOfUniv? tbl.univs cu
      | throw "IxonLiteV6: universe missing from sorted table"
    out := out.push idx
  pure out

def lowerExprV6 (addrEnv : NameMap Addr64) (mutCtx : NameMap Nat)
    (tbl : V6Tables) (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (lvlParams : List Ix.Name) (isThm : Bool) (e : Ix.Expr) : Except String V6Expr := do
  match e with
  | .bvar idx _ => pure (.var idx.toUInt64)
  | .sort lvl _ =>
    let us ← lowerLevelsV6 tbl adviceMap lvlParams #[lvl]
    pure (.sort us[0]!)
  | .const nm lvls _ =>
    let us ← lowerLevelsV6 tbl adviceMap lvlParams lvls
    match mutCtx.get? nm with
    | some midx => pure (.recur midx.toUInt64 us)
    | none =>
      let some a := addrEnv.get? nm
        | throw s!"IxonLiteV6: unresolved constant '{nm}'"
      let some ridx := idxOfAddr64? tbl.constRefs a
        | throw s!"IxonLiteV6: constRef missing for '{nm}'"
      pure (.ref ridx us)
  | .app fn arg _ =>
    let lf ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm fn
    let la ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm arg
    pure (.app lf la)
  | .lam _ ty body _ _ =>
    let lt ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm ty
    let lb ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm body
    pure (.lam {} lt lb)
  | .forallE _ ty body _ _ =>
    let lt ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm ty
    let lb ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm body
    pure (.all {} lt lb)
  | .letE _ ty val body nonDep _ =>
    let lt ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm ty
    let lv ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm val
    let lb ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm body
    pure (.letE nonDep (.value .many) lt lv lb)
  | .lit (.natVal n) _ =>
    if n < twoPow64 then
      pure (.natImm n.toUInt64)
    else
      let (a, _) ← hashNatBlobV6 n
      let some idx := idxOfAddr64? tbl.natBlobs a
        | throw "IxonLiteV6: natBlob missing from sorted table"
      pure (.natBlob idx)
  | .lit (.strVal s) _ =>
    let (a, _) := hashStrBlobV6 s
    let some idx := idxOfAddr64? tbl.strBlobs a
      | throw "IxonLiteV6: strBlob missing from sorted table"
    pure (.str idx)
  | .proj typeName fieldIdx struct _ =>
    let some a := addrEnv.get? typeName
      | throw s!"IxonLiteV6: unresolved projection type '{typeName}'"
    let some ridx := idxOfAddr64? tbl.constRefs a
      | throw s!"IxonLiteV6: missing projection type ref '{typeName}'"
    let ls ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm struct
    pure (.prj ridx fieldIdx.toUInt64 ls)
  | .mdata kv inner _ =>
    unless hasContractMeta kv do
      throw "IxonLiteV6: non-contract metadata rejected"
    let (cKind, cCode) ← decodeContractFrame kv
    let lowered ← lowerExprV6 addrEnv mutCtx tbl adviceMap lvlParams isThm inner
    match cKind with
    | 0 => -- lam contract (`AllMode`)
      let m ← decodeAllModeV6 cCode
      if isThm && !m.isDefault then
        throw "IxonLiteV6: theorem forbids non-default lam AllMode"
      match lowered with
      | .lam _ lt lb => pure (.lam m lt lb)
      | _ => throw "IxonLiteV6: lam contract on non-lambda"
    | 1 => -- all contract (`AllMode`)
      let m ← decodeAllModeV6 cCode
      if isThm && !m.isDefault then
        throw "IxonLiteV6: theorem forbids non-default all AllMode"
      match lowered with
      | .all _ lt lb => pure (.all m lt lb)
      | _ => throw "IxonLiteV6: all contract on non-forall"
    | 2 => -- letE contract (`LetMode`)
      let m ← decodeLetModeV6 cCode
      if isThm && m != .value .many then
        throw "IxonLiteV6: theorem forbids non-default letE LetMode"
      match lowered with
      | .letE nd _ lt lv lb => pure (.letE nd m lt lv lb)
      | _ => throw "IxonLiteV6: letE contract on non-let"
    | 3 => -- field contract (`AllMode` / `FieldMode`)
      let m ← decodeAllModeV6 cCode
      if isThm && !m.isDefault then
        throw "IxonLiteV6: theorem forbids non-default field contract"
      match lowered with
      | .all _ lt lb => pure (.all m lt lb)
      | _ => throw "IxonLiteV6: field contract on non-forall"
    | 4 => -- defAsserts wrapper handled at header level; validate code
      let a ← decodeDefAssertsV6 cCode
      if isThm && a != {} then
        throw "IxonLiteV6: theorem forbids non-empty DefAsserts"
      pure lowered
    | k => throw s!"IxonLiteV6: unknown semantic contract kind {k}"
  | .fvar _ _ => throw "IxonLiteV6: free variable in constant"
  | .mvar _ _ => throw "IxonLiteV6: metavariable in constant"

/-! ## Section 5: Complete `ConstantV6` Compilation (Singletons, Mutual SCCs, Nested/Reflexive Inductives) -/

structure IxonLiteV6Env where
  consts    : Array (Addr64 × ConstantV6 × ByteArray) := #[]
  claimable : Array Addr64 := #[]
  inert     : Array Addr64 := #[]
  named     : NameMap Addr64 := NameMap.empty
  blobs     : Array (Addr64 × ByteArray) := #[]
  usesStr   : Bool := false

def isInertName (nm : Ix.Name) : Bool :=
  nm == Name.simple "sorryAx" ||
  nm == Name.mkStr2 "Lean" "trustCompiler" ||
  nm == Name.mkStr2 "Lean" "ofReduceBool" ||
  nm == Name.mkStr2 "Lean" "ofReduceNat" ||
  nm == Name.mkStr2 "_Ix" "decideCert"

def defAssertsOfEnv (env : IxElabEnv) (nm : Ix.Name) : Except String DefAsserts := do
  match env.consts.get? nm with
  | some (.defnInfo d) =>
    match d.value with
    | .mdata kv _ _ =>
      if hasContractMeta kv then
        let (k, c) ← decodeContractFrame kv
        if k == 4 then decodeDefAssertsV6 c else pure {}
      else pure {}
    | _ => pure {}
  | _ => pure {}

def emitConstV6 (acc : IxonLiteV6Env) (nm : Ix.Name) (c : ConstantV6)
    (isSafe usesInert usesStr : Bool) (newBlobs : Array (Addr64 × ByteArray)) :
    Except String IxonLiteV6Env := do
  let (addr, bytes) ← constantV6AddrChecked c
  let mut blobs := acc.blobs
  for (ba, bb) in newBlobs do
    blobs := insertBlobV6 blobs ba bb
  pure {
    consts := acc.consts.push (addr, c, bytes)
    claimable := if isSafe && !usesInert then acc.claimable.push addr else acc.claimable
    inert := if usesInert then acc.inert.push addr else acc.inert
    named := acc.named.insert nm addr
    blobs
    usesStr := acc.usesStr || usesStr
  }

/-- Compile a mutual or singleton definition/theorem/opaque SCC (via `canonicalizeElaboratedDefs`). -/
def compileDefBlockV6 (env : IxElabEnv) (acc : IxonLiteV6Env)
    (adviceMap : List (Ixon.Univ × Ixon.Univ)) (defs : Array Ix.Def) :
    Except String IxonLiteV6Env := do
  let sccs := canonicalizeElaboratedDefs env.importMap defs
  let mut st := acc
  for scc in sccs do
    if scc.size == 1 then
      let d := scc[0]!
      let isThm := d.kind == .thm
      let asserts ← if isThm then pure {} else defAssertsOfEnv env d.name
      let lvls := d.levelParams.toList
      let mutCtx := NameMap.empty.insert d.name 0
      let tbl0 ← collectExprTablesV6 st.named mutCtx adviceMap lvls d.type {}
      let tbl ← collectExprTablesV6 st.named mutCtx adviceMap lvls d.value tbl0
      let lTy ← lowerExprV6 st.named mutCtx tbl adviceMap lvls isThm d.type
      let lVal ← lowerExprV6 st.named mutCtx tbl adviceMap lvls isThm d.value
      let hdr : VariantHdr := .defn d.kind d.safety asserts lvls.length.toUInt64
      let c := buildConstantV6 hdr tbl.constRefs tbl.natBlobs tbl.strBlobs tbl.univs #[lTy, lVal]
      let usesInert := tbl.constRefs.any (fun a => st.inert.contains a)
      let isSafe := d.safety == .safe || d.kind == .thm
      st ← emitConstV6 st d.name c isSafe usesInert tbl.usesStr tbl.blobs
    else
      -- Mutual SCC block (`0xC`) + `.dPrj` projections!
      let mut mutCtx := NameMap.empty
      for i in [0:scc.size] do
        mutCtx := mutCtx.insert scc[i]!.name i
      let mut tbl : V6Tables := {}
      for d in scc do
        let lvls := d.levelParams.toList
        tbl ← collectExprTablesV6 st.named mutCtx adviceMap lvls d.type tbl
        tbl ← collectExprTablesV6 st.named mutCtx adviceMap lvls d.value tbl
      let mut members : Array MemberHdr := #[]
      let mut roots : Array V6Expr := #[]
      let mut allSafe := true
      for d in scc do
        let isThm := d.kind == .thm
        let asserts ← if isThm then pure {} else defAssertsOfEnv env d.name
        let lvls := d.levelParams.toList
        let lTy ← lowerExprV6 st.named mutCtx tbl adviceMap lvls isThm d.type
        let lVal ← lowerExprV6 st.named mutCtx tbl adviceMap lvls isThm d.value
        members := members.push (.defn d.kind d.safety asserts lvls.length.toUInt64)
        roots := roots.push lTy |>.push lVal
        unless d.safety == .safe || isThm do allSafe := false
      let blockConst := buildConstantV6 (.muts members) tbl.constRefs tbl.natBlobs tbl.strBlobs tbl.univs roots
      let (blockAddr, blockBytes) ← constantV6AddrChecked blockConst
      let usesInert := tbl.constRefs.any (fun a => st.inert.contains a)
      let mut blobs := st.blobs
      for (ba, bb) in tbl.blobs do blobs := insertBlobV6 blobs ba bb
      st := {
        consts := st.consts.push (blockAddr, blockConst, blockBytes)
        claimable := if allSafe && !usesInert then st.claimable.push blockAddr else st.claimable
        inert := if usesInert then st.inert.push blockAddr else st.inert
        named := st.named
        blobs
        usesStr := st.usesStr || tbl.usesStr
      }
      for i in [0:scc.size] do
        let d := scc[i]!
        let dPrj := buildConstantV6 (.dPrj i.toUInt64 blockAddr) #[] #[] #[] #[] #[]
        st ← emitConstV6 st d.name dPrj (d.safety == .safe || d.kind == .thm) usesInert false #[]
  pure st

/-- Compile a mutual, nested, or reflexive inductive block (`0xC`) + `.iPrj` & `.cPrj` projections! -/
def compileInductiveBlockV6 (env : IxElabEnv) (acc : IxonLiteV6Env)
    (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (rawItems : Array (Ix.InductiveVal × Array Ix.ConstructorVal)) :
    Except String IxonLiteV6Env := do
  let items := canonicalizeInductiveBlock env.importMap rawItems
  let mut mutCtx := NameMap.empty
  let mut slot := 0
  for (iv, _) in items do
    mutCtx := mutCtx.insert iv.cnst.name slot
    slot := slot + 1
  for (_, ctors) in items do
    for cv in ctors do
      mutCtx := mutCtx.insert cv.cnst.name slot
      slot := slot + 1
  let mut tbl : V6Tables := {}
  for (iv, ctors) in items do
    let lvls := iv.cnst.levelParams.toList
    tbl ← collectExprTablesV6 acc.named mutCtx adviceMap lvls iv.cnst.type tbl
    for cv in ctors do
      tbl ← collectExprTablesV6 acc.named mutCtx adviceMap cv.cnst.levelParams.toList cv.cnst.type tbl
  let mut members : Array MemberHdr := #[]
  let mut roots : Array V6Expr := #[]
  let mut allSafe := true
  for (iv, ctors) in items do
    let lvls := iv.cnst.levelParams.toList
    let indTy ← lowerExprV6 acc.named mutCtx tbl adviceMap lvls false iv.cnst.type
    let mut ctorHdrs : Array CtorHdr := #[]
    roots := roots.push indTy
    for cv in ctors do
      let cLvls := cv.cnst.levelParams.toList
      let cTy ← lowerExprV6 acc.named mutCtx tbl adviceMap cLvls false cv.cnst.type
      let fms ← match env.binderContracts.get? cv.cnst.name with
        | some (bcs, _) => fieldModesOfContracts bcs cv.numParams cv.numFields.toUInt64.toNat
        | none          => pure .inherited
      ctorHdrs := ctorHdrs.push {
        isUnsafe := cv.isUnsafe
        lvls := cLvls.length.toUInt64
        cidx := cv.cidx.toUInt64
        params := cv.numParams.toUInt64
        fields := cv.numFields.toUInt64
        fieldModes := fms
      }
      roots := roots.push cTy
      if cv.isUnsafe then allSafe := false
    members := members.push (.indc iv.isUnsafe lvls.length.toUInt64
      iv.numParams.toUInt64 iv.numIndices.toUInt64 ctorHdrs)
    if iv.isUnsafe then allSafe := false
  let blockConst := buildConstantV6 (.muts members) tbl.constRefs tbl.natBlobs tbl.strBlobs tbl.univs roots
  let (blockAddr, blockBytes) ← constantV6AddrChecked blockConst
  let usesInert := tbl.constRefs.any (fun a => acc.inert.contains a)
  let mut blobs := acc.blobs
  for (ba, bb) in tbl.blobs do blobs := insertBlobV6 blobs ba bb
  let mut st : IxonLiteV6Env := {
    consts := acc.consts.push (blockAddr, blockConst, blockBytes)
    claimable := if allSafe && !usesInert then acc.claimable.push blockAddr else acc.claimable
    inert := if usesInert then acc.inert.push blockAddr else acc.inert
    named := acc.named
    blobs
    usesStr := acc.usesStr || tbl.usesStr
  }
  let mut idx := 0
  for (iv, ctors) in items do
    let iPrj := buildConstantV6 (.iPrj idx.toUInt64 blockAddr) #[] #[] #[] #[] #[]
    st ← emitConstV6 st iv.cnst.name iPrj (!iv.isUnsafe) usesInert false #[]
    for cv in ctors do
      let cPrj := buildConstantV6 (.cPrj idx.toUInt64 cv.cidx.toUInt64 blockAddr) #[] #[] #[] #[] #[]
      st ← emitConstV6 st cv.cnst.name cPrj (!iv.isUnsafe && !cv.isUnsafe) usesInert false #[]
    idx := idx + 1
  pure st

/-- Compile a standalone recursor constant (`ConstantV6.recr`, zero `k`, zero `fields`). -/
def compileRecursorV6 (acc : IxonLiteV6Env) (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (r : Ix.RecursorVal) : Except String IxonLiteV6Env := do
  let lvls := r.cnst.levelParams.toList
  let mutCtx := NameMap.empty.insert r.cnst.name 0
  let mut tbl ← collectExprTablesV6 acc.named mutCtx adviceMap lvls r.cnst.type {}
  for rule in r.rules do
    tbl ← collectExprTablesV6 acc.named mutCtx adviceMap lvls rule.rhs tbl
  let lTy ← lowerExprV6 acc.named mutCtx tbl adviceMap lvls false r.cnst.type
  let mut roots : Array V6Expr := #[lTy]
  for rule in r.rules do
    roots := roots.push (← lowerExprV6 acc.named mutCtx tbl adviceMap lvls false rule.rhs)
  let hdr : VariantHdr := .recr r.isUnsafe lvls.length.toUInt64
    r.numParams.toUInt64 r.numIndices.toUInt64 r.numMotives.toUInt64
    r.numMinors.toUInt64 r.rules.size.toUInt64
  let c := buildConstantV6 hdr tbl.constRefs tbl.natBlobs tbl.strBlobs tbl.univs roots
  let usesInert := tbl.constRefs.any (fun a => acc.inert.contains a)
  emitConstV6 acc r.cnst.name c (!r.isUnsafe) usesInert tbl.usesStr tbl.blobs

/-- Compile a closed `IxElabEnv` (supporting mutual SCCs, nested/reflexive inductives,
    moded contracts, and advice `canonUniv`) into `64 B` `B2M16` `ConstantV6` records,
    gated by `RoleTableV6` (`0xE8 0x0C`). -/
def compileClosedEnvV6 (env : IxElabEnv) (roleTable? : Option RoleTableV6 := none)
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := []) : Except String IxonLiteV6Env := do
  let mut st : IxonLiteV6Env := {}
  let order := env.constOrder.reverse
  let mut visited : NameSet := NameSet.empty
  for nm in order do
    if visited.contains nm || st.named.contains nm then continue
    match env.find? nm with
    | none => throw s!"IxonLiteV6: missing constant '{nm}' in constOrder"
    | some (.axiomInfo a) =>
      let lvls := a.cnst.levelParams.toList
      let mutCtx := NameMap.empty.insert nm 0
      let tbl ← collectExprTablesV6 st.named mutCtx adviceMap lvls a.cnst.type {}
      let lTy ← lowerExprV6 st.named mutCtx tbl adviceMap lvls false a.cnst.type
      let c := buildConstantV6 (.axio a.isUnsafe lvls.length.toUInt64) tbl.constRefs tbl.natBlobs tbl.strBlobs tbl.univs #[lTy]
      let usesInert := isInertName nm || tbl.constRefs.any (fun x => st.inert.contains x)
      st ← emitConstV6 st nm c (!a.isUnsafe) usesInert tbl.usesStr tbl.blobs
      visited := visited.insert nm
    | some (.quotInfo q) =>
      let lvls := q.cnst.levelParams.toList
      let mutCtx := NameMap.empty.insert nm 0
      let tbl ← collectExprTablesV6 st.named mutCtx adviceMap lvls q.cnst.type {}
      let lTy ← lowerExprV6 st.named mutCtx tbl adviceMap lvls false q.cnst.type
      let qk : Ix.QuotKind := match q.kind with
        | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
      let c := buildConstantV6 (.quot qk lvls.length.toUInt64) tbl.constRefs tbl.natBlobs tbl.strBlobs tbl.univs #[lTy]
      let usesInert := tbl.constRefs.any (fun x => st.inert.contains x)
      st ← emitConstV6 st nm c true usesInert tbl.usesStr tbl.blobs
      visited := visited.insert nm
    | some (.defnInfo d) =>
      let grpNames := if d.all.isEmpty then #[d.cnst.name] else d.all
      let mut defs : Array Ix.Def := #[]
      for gnm in grpNames do
        visited := visited.insert gnm
        match env.find? gnm with
        | some (.defnInfo gd) =>
          defs := defs.push {
            name := gd.cnst.name, levelParams := gd.cnst.levelParams, type := gd.cnst.type
            value := gd.value, kind := .defn,
            safety := match gd.safety with | .unsafe => .unsaf | .safe => .safe | .partial => .part
            hints := gd.hints, all := grpNames
          }
        | some (.thmInfo gt) =>
          defs := defs.push {
            name := gt.cnst.name, levelParams := gt.cnst.levelParams, type := gt.cnst.type
            value := gt.value, kind := .thm, safety := .safe, hints := .opaque, all := grpNames
          }
        | some (.opaqueInfo go) =>
          defs := defs.push {
            name := go.cnst.name, levelParams := go.cnst.levelParams, type := go.cnst.type
            value := go.value, kind := .opaq,
            safety := if go.isUnsafe then .unsaf else .safe, hints := .opaque, all := grpNames
          }
        | _ => throw s!"IxonLiteV6: missing mutual def member '{gnm}'"
      st ← compileDefBlockV6 env st adviceMap defs
    | some (.thmInfo t) =>
      visited := visited.insert nm
      let d : Ix.Def := {
        name := t.cnst.name, levelParams := t.cnst.levelParams, type := t.cnst.type
        value := t.value, kind := .thm, safety := .safe, hints := .opaque, all := t.all
      }
      st ← compileDefBlockV6 env st adviceMap #[d]
    | some (.opaqueInfo o) =>
      visited := visited.insert nm
      let d : Ix.Def := {
        name := o.cnst.name, levelParams := o.cnst.levelParams, type := o.cnst.type
        value := o.value, kind := .opaq, safety := if o.isUnsafe then .unsaf else .safe
        hints := .opaque, all := o.all
      }
      st ← compileDefBlockV6 env st adviceMap #[d]
    | some (.inductInfo ind) =>
      let allNames := if ind.all.isEmpty then #[ind.cnst.name] else ind.all
      let mut items : Array (Ix.InductiveVal × Array Ix.ConstructorVal) := #[]
      for inm in allNames do
        visited := visited.insert inm
        let some (.inductInfo iv) := env.find? inm
          | throw s!"IxonLiteV6: missing mutual inductive member '{inm}'"
        let mut ctors : Array Ix.ConstructorVal := #[]
        for cnm in iv.ctors do
          visited := visited.insert cnm
          let some (.ctorInfo cv) := env.find? cnm
            | throw s!"IxonLiteV6: missing constructor '{cnm}' of '{inm}'"
          ctors := ctors.push cv
        items := items.push (iv, ctors)
      st ← compileInductiveBlockV6 env st adviceMap items
    | some (.ctorInfo _) =>
      throw s!"IxonLiteV6: orphaned constructor '{nm}'"
    | some (.recInfo r) =>
      visited := visited.insert nm
      st ← compileRecursorV6 st adviceMap r
  -- Enforce RoleTableV6 (0xE8 0x0C) demand-gated Tier 1A STR literal support when provided.
  if let some rt := roleTable? then
    rt.check
    if st.usesStr then
      rt.requireStrLit
  pure st

/-- Canonical `MerkleV1` root over claimable `64 B` `AddressV1` constant addresses. -/
def canonicalMerkleRootV6 (env : IxonLiteV6Env) : Option AddressV1 :=
  Ix.Merkle.merkleRootCanonicalV1 (env.claimable.map addrV1Of64)

/-- Verify `ConstantV6` exact `64 B` `B2M16` hash parity and `expandDagV6` meaning recovery. -/
def verifyConstantV6Parity (expectedAddr : AddressV1) (wireBytes : ByteArray) :
    Except String (ConstantV6 × Array V6Expr) := do
  let actualAddr := AddressV1.b2m16Pure wireBytes
  unless actualAddr == expectedAddr do
    throw s!"IxonLiteV6: B2M16 hash mismatch (got {actualAddr}, expected {expectedAddr})"
  let c ← decodeConstantV6Checked wireBytes
  let roots ← expandDagV6 c
  pure (c, roots)

end Ix.Frontend.Circuit.IxonLiteV6

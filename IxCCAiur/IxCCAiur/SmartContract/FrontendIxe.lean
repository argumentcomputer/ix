import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.Blake3Prelude
import IxCCAiur.GroundCompose
import IxCC.Shape.Src.Produce
import Ix.Frontend
import Ix.IndFlags
import Ix.Compile.BinderData
import IxCK.Kernel.Ixon.Prelude

/-! # Certified Smart-Contract Frontend → Role-Bound `.ixe` → Grounded `FrontFir`

Implements the pure, deterministic, 0/0 TCB-clean front half of the smart-contract
compilation pipeline:

1. **Certified axiom-free prelude (`certifiedPreludeIxonEnv`, `certifiedPreludeElabEnv`)**:
   Hydrates the core `Nat`, `Nat.*`, `Bool`, `Bool.*`, `Eq`, `True`, `False`, `Unit`,
   `PUnit`, `Empty`, `And`, `Quot` environment directly from `Ix.Kernel.Reader.RoleData`
   and `Ix.Kernel.Reader.defaultTable` (decoding only the reachable support closure on
   demand) with zero non-standard axioms, recomputing canonical inductive flags via
   `Ix.IndFlags.computeLeanIndFlags` and generating `.casesOn`/`.recOn` via
   `Ix.Frontend.AuxDecls`.
2. **Source → role-bound `.ixe` (`compileStringToIxe`)**:
   Parses `.ix` source, computes pure-Lean BLAKE3 `sourceAddr` and `syntaxAddr`, elaborates
   with `seedPrelude := false` (so `seedCorePrimAxioms` never injects axioms), prunes
   unused prelude declarations before compiling via `Ix.Frontend.compileElabEnvCertified`
   (`Ix.Cert.compileReport`), aligns untouched prelude references to their committed
   `RoleData` addresses bottom-up, attaches a minimal `Role.block`/`Role.deps`-closed
   subtable of `Ix.Kernel.Reader.defaultTable` with only the reachable support records,
   serializes `Ixon.serEnv`, and validates canonical ingress via
   `IxCC.Ixon.V3.decodeAnonymousEnv`.
3. **`.ixe` → kernel-admitted grounded `FrontFir` (`ixeToGroundedFront`)**:
   Runs `Driver.frontAutoGrounded` (or `frontAutoCertified`), produces a source shape
   certificate via `IxCC.SrcShape.Produce.produce`, runs `GroundCompose.groundShapeCheckFir`,
   and bundles every kernel admission, reading, relevance, `runFir`, and grounding proof
   directly inside `GroundedFrontResult`.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero `bv_decide`.
Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract

/-! ## Internal Map Aliases & Proof Helpers -/

/-- `Std.HashMap` keyed by `Ix.Name` using root `Ix.Name.instBEq` and `Ix.Name.instHashable`,
matching `Ix.Environment.consts` even when `Ix.Frontend.Syntax` is imported. -/
private abbrev IxEnvMap :=
  @Std.HashMap Ix.Name Ix.ConstantInfo Ix.Name.instBEq Ix.Name.instHashable

/-- `Std.HashMap` keyed by `Ix.Name` using root `Ix.Name.instBEq` and `Ix.Name.instHashable`,
matching `Ixon.Env.named`. -/
private abbrev IxonNamedMap :=
  @Std.HashMap Ix.Name Ixon.Named Ix.Name.instBEq Ix.Name.instHashable

private def emptyIxEnvMap (cap : Nat := 64) : IxEnvMap :=
  @Std.HashMap.emptyWithCapacity Ix.Name Ix.ConstantInfo Ix.Name.instBEq Ix.Name.instHashable cap

private def emptyIxonNamedMap (cap : Nat := 64) : IxonNamedMap :=
  @Std.HashMap.emptyWithCapacity Ix.Name Ixon.Named Ix.Name.instBEq Ix.Name.instHashable cap

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Name & Address Helpers -/

/-- Split a dotted declaration name (e.g. `"Foo.Bar"`) into a canonically hashed `Ix.Name`. -/
def parseDeclName (s : String) : Ix.Name :=
  let parts := (s.splitOn ".").filter (fun p => !p.isEmpty)
  Ix.Frontend.Name.rehash (Ix.Frontend.Name.fromComponents parts)

/-- Convert an `Ix.Kernel.Name` to a canonically hashed `Ix.Name`. -/
private def kernelNameToIxName : Ix.Kernel.Name → Ix.Name
  | .anonymous => Ix.Frontend.Name.rehash Ix.Frontend.Name.mkAnon
  | .str p s => Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr (kernelNameToIxName p) s)
  | .num p n => Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkNat (kernelNameToIxName p) n)

/-- Insert `nm` and every parent prefix into an `Ixon.Env.names` table. -/
private def insertNamePrefixes (names : Std.HashMap _root_.Address Ix.Name) :
    Ix.Name → Std.HashMap _root_.Address Ix.Name
  | n@(.anonymous h) => names.insert h n
  | n@(.str p _ h) => (insertNamePrefixes names p).insert h n
  | n@(.num p _ h) => (insertNamePrefixes names p).insert h n

/-- Deterministic lowercase hex rendering of a `_root_.Address` for anonymous helper names. -/
private def rootAddrHex (a : _root_.Address) : String :=
  match ofRootAddr? a with
  | some b => IxCC.Ixon.Address.toHex b
  | none =>
    a.hash.data.foldl (fun acc byte =>
      acc ++ hexDigitRepr (byte.toNat / 16) ++ hexDigitRepr (byte.toNat % 16)) ""

/-- Content address of a standalone projection record (`iPrj`, `cPrj`, `rPrj`, `dPrj`). -/
private def projRecordAddr (info : Ixon.ConstantInfo) : _root_.Address :=
  _root_.Address.admissionHash (Ixon.serConstant ⟨info, #[], #[], #[], #[]⟩)

/-- Canonical level-parameter names `#[u_0, ..., u_{n-1}]`. -/
private def mkLevelParamNames (n : Nat) : Array Ix.Name :=
  (Array.range n).map fun i =>
    Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple s!"u_{i}")

/-- Mark the first `k` outer `.forallE` binders of `e` as `.implicit` (metadata-only;
preserves alpha-invariant Ixon content addresses while enabling ergonomic elaboration). -/
private def setLeadingImplicit : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | k + 1, .forallE n t b _ _ =>
    Ix.Frontend.Expr.mkForallE n t (setLeadingImplicit k b) .implicit
  | _, e => e

private def toLeanSafety : Ix.DefinitionSafety → Lean.DefinitionSafety
  | .unsaf => .unsafe
  | .safe => .safe
  | .part => .partial

private def toLeanQuotKind : Ix.QuotKind → Lean.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-! ## Core Certified Roles, Lazy Support Index & Minimal Role-Binding -/

private def mkProjWrapper (info : Ixon.ConstantInfo) :
    _root_.Address × ByteArray × Ixon.Constant :=
  let c : Ixon.Constant := ⟨info, #[], #[], #[], #[]⟩
  let bytes := Ixon.serConstant c
  (_root_.Address.admissionHash bytes, bytes, c)

private def strippedConstKey (c : Ixon.Constant) : _root_.Address :=
  _root_.Address.admissionHash (Ixon.serConstant { c with binders := #[] })

/-- Hex-indexed raw view over `Ix.Kernel.Reader.RoleData` so support records, blobs,
and reducibility hints are decoded lazily on demand rather than eagerly decoding all
4,250+ Init closure records. -/
private structure RawSupportIndex where
  records : Std.HashMap String String
  blobs : Std.HashMap String String
  hints : Std.HashMap String String
  /-- Exact map from each committed inductive `muts` block address to the address(es) of the
  recursor record(s) eliminating it (computed via `Ix.Kernel.Reader.buildIndex` over only the
  non-definition rows of `RoleData.prelude ++ RoleData.closure`). Ensures that any support
  inductive pulled into a minimal `.ixe` (e.g. `PProd` for `Nat.add`'s `brecOn`) always brings
  its recursor record(s) for `IxCK` inductive installation without pulling unrelated recursors. -/
  blockRecs : Std.HashMap _root_.Address (Array _root_.Address)
  /-- Map from `strippedConstKey` (constant modulo `binders` section) to committed address across
  all non-definition structural records (`RoleData.prelude ++ RoleData.closure`). Prevents
  duplicate unannotated recursors when a user inductive is alpha-identical to a committed
  inductive (e.g. a 2-ctor enum matching `Bool` or a 3-ctor enum matching `Ordering`). -/
  structuralByStripped : Std.HashMap _root_.Address _root_.Address

private def buildRawSupportIndex : RawSupportIndex := Id.run do
  let mut records : Std.HashMap String String := Std.HashMap.emptyWithCapacity 4400
  let addRows (m : Std.HashMap String String) (rows : Array (String × String)) :
      Std.HashMap String String :=
    rows.foldl (init := m) fun acc (hex, bs) =>
      if acc.contains hex then acc else acc.insert hex bs
  records := addRows records Ix.Kernel.Reader.RoleData.prelude
  records := addRows records Ix.Kernel.Reader.RoleData.evidence
  records := addRows records Ix.Kernel.Reader.RoleData.closure
  records := addRows records Ix.Kernel.Reader.RoleData.inert
  let mut blobs : Std.HashMap String String := Std.HashMap.emptyWithCapacity 64
  blobs := addRows blobs Ix.Kernel.Reader.RoleData.blobs
  blobs := addRows blobs Ix.Kernel.Reader.RoleData.closureBlobs
  let mut hints : Std.HashMap String String := Std.HashMap.emptyWithCapacity 512
  hints := addRows hints Ix.Kernel.Reader.RoleData.closureHints
  -- Decode only non-definition rows (`!bs.startsWith "d0"`) to build the exact recursor index
  -- and the structural-record deduplication map.
  let mut structuralRecs : Array (_root_.Address × Ixon.Constant) := #[]
  let mut structuralMap : Std.HashMap _root_.Address Ixon.Constant :=
    Std.HashMap.emptyWithCapacity 640
  let mut structuralByStripped : Std.HashMap _root_.Address _root_.Address :=
    Std.HashMap.emptyWithCapacity 1024
  for (hex, bs) in Ix.Kernel.Reader.RoleData.prelude ++ Ix.Kernel.Reader.RoleData.closure do
    if bs.startsWith "d0" then continue
    let some a := Ix.Kernel.Reader.addressOfHex hex | continue
    if structuralMap.contains a then continue
    let some b := bytesOfHex bs | continue
    match Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
        Ix.Kernel.Reader.preludeMaxUnivNodes b with
    | .ok c =>
      structuralMap := structuralMap.insert a c
      structuralRecs := structuralRecs.push (a, c)
      let sk := strippedConstKey c
      if !structuralByStripped.contains sk then
        structuralByStripped := structuralByStripped.insert sk a
      -- Also register projection wrappers for `muts` blocks so `analyseRecursor` resolves them.
      if let .muts members := c.info then
        for (m, i) in members.zipIdx do
          let iu := i.toUInt64
          match m with
          | .defn _ =>
            let (pa, _, pc) := mkProjWrapper (.dPrj ⟨iu, a⟩)
            if !structuralMap.contains pa then structuralMap := structuralMap.insert pa pc
          | .recr _ =>
            let (pa, _, pc) := mkProjWrapper (.rPrj ⟨iu, a⟩)
            if !structuralMap.contains pa then structuralMap := structuralMap.insert pa pc
          | .indc ind =>
            let (pa, _, pc) := mkProjWrapper (.iPrj ⟨iu, a⟩)
            if !structuralMap.contains pa then structuralMap := structuralMap.insert pa pc
            for (_, cidx) in ind.ctors.zipIdx do
              let (ca, _, cc) := mkProjWrapper (.cPrj ⟨iu, cidx.toUInt64, a⟩)
              if !structuralMap.contains ca then structuralMap := structuralMap.insert ca cc
    | .error _ => pure ()
  let recIdx := Ix.Kernel.Reader.buildIndex (structuralMap.get?) structuralRecs
  let blockRecs : Std.HashMap _root_.Address (Array _root_.Address) :=
    recIdx.blocks.fold (init := Std.HashMap.emptyWithCapacity recIdx.blocks.size) fun m blk shape =>
      let rbs := shape.recs.foldl (init := #[]) fun acc ref =>
        let rb := ref.block
        if rb == blk || acc.contains rb then acc else acc.push rb
      if rbs.isEmpty then m else m.insert blk rbs
  return { records, blobs, hints, blockRecs, structuralByStripped }

/-- Process-wide memoized hex index over `Ix.Kernel.Reader.RoleData` (pure CAF). -/
private def rawSupportIndex : RawSupportIndex := buildRawSupportIndex

private def decodeRawRecord (raw : RawSupportIndex) (hex : String) :
    Except String (Option (ByteArray × Ixon.Constant)) := do
  match raw.records.get? hex with
  | none => return none
  | some byteHex =>
    let some b := bytesOfHex byteHex
      | throw s!"support record: bad hex bytes at {hex}"
    let c ← (Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
      Ix.Kernel.Reader.preludeMaxUnivNodes b).mapError (s!"support record {hex}: " ++ ·)
    return some (b, c)

private def parseHintStr (hex s : String) : Except String Lean.ReducibilityHints :=
  match s with
  | "opaque" => .ok .opaque
  | "abbrev" => .ok .abbrev
  | n =>
    match n.toNat? with
    | some k => .ok (.regular k.toUInt32)
    | none => .error s!"support hint: bad hint '{n}' at {hex}"

private def constProjBlock? (c : Ixon.Constant) : Option _root_.Address :=
  match c.info with
  | .iPrj p => some p.block
  | .cPrj p => some p.block
  | .rPrj p => some p.block
  | .dPrj p => some p.block
  | _ => none

/-- Total fuel-bounded closure of a set of roles under `Role.block` and `Role.deps`. -/
private def closeRoleSet (seed : Std.HashSet Ix.Kernel.Role) :
    Std.HashSet Ix.Kernel.Role := Id.run do
  let mut cur := seed
  for _ in [:Ix.Kernel.Role.all.length + 1] do
    let mut added := false
    let snapshot := cur.toList
    for r in snapshot do
      for s in r.block do
        if !cur.contains s then
          cur := cur.insert s
          added := true
      for d in r.deps do
        if !cur.contains d then
          cur := cur.insert d
          added := true
    if !added then break
  return cur

/-- Attach a minimal, `Role.block`/`Role.deps`-closed subtable of `Ix.Kernel.Reader.defaultTable`
to `base`, loading on demand from `rawSupportIndex` ONLY the `Ix.Kernel.preludeShape` roles,
`extraRoles`, any bound roles and support records transitively reached from `base.consts` or
`extraAddrs`, their proof evidence records, blobs, and reducibility hints.

Because unrelated Init closure records (e.g. `Int`/`BitVec`/`String` models) are never pulled
in unless referenced, the resulting `.ixe` stays compact and passes `IxCC.Src.KernelFront.accept`
cleanly and quickly while remaining `RoleTable.PinnedTo defaultTable`. -/
private def loadMinimalSupportEnv (base : Ixon.Env)
    (extraRoles : List Ix.Kernel.Role)
    (extraAddrs : List _root_.Address := []) : Except String Ixon.Env := do
  let defaultTable ← Ix.Kernel.Reader.defaultTable
  let raw := rawSupportIndex
  let boundMap : Std.HashMap Ix.Kernel.Role _root_.Address :=
    defaultTable.bound.foldl (init := {}) fun m (r, a) => m.insert r a
  let evMap : Std.HashMap Ix.Kernel.Role (Array (Ix.Kernel.Evidence _root_.Address)) :=
    defaultTable.evidence.foldl (init := {}) fun m (r, es) => m.insert r es
  let addrToRole : Std.HashMap _root_.Address Ix.Kernel.Role :=
    defaultTable.bound.foldl (init := {}) fun m (r, a) => m.insert a r
  let baseRecords ← Ix.Compile.BinderData.recordsOf base
  let mut outConsts : Std.HashMap _root_.Address Ixon.LazyConstant := base.consts
  let mut decodedCache : Std.HashMap _root_.Address Ixon.Constant :=
    baseRecords.foldl (init := Std.HashMap.emptyWithCapacity (baseRecords.size + 64))
      fun m (a, c) => m.insert a c
  let mut outBlobs : Std.HashMap _root_.Address ByteArray := base.blobs
  let mut outHints : Std.HashMap _root_.Address Lean.ReducibilityHints := base.anonHints
  let mut wantedRoles : Std.HashSet Ix.Kernel.Role := {}
  for r in Ix.Kernel.preludeShape.flatten do
    wantedRoles := wantedRoles.insert r
  for r in extraRoles do
    wantedRoles := wantedRoles.insert r
  let mut work : Array _root_.Address := extraAddrs.toArray
  for a in extraAddrs do
    if let some r := addrToRole.get? a then
      wantedRoles := wantedRoles.insert r
  for (a, c) in baseRecords do
    if let some r := addrToRole.get? a then
      wantedRoles := wantedRoles.insert r
    for dep in c.refs do
      if let some r := addrToRole.get? dep then
        wantedRoles := wantedRoles.insert r
      if !outConsts.contains dep && !outBlobs.contains dep then
        work := work.push dep
    if let some blk := constProjBlock? c then
      if let some r := addrToRole.get? blk then
        wantedRoles := wantedRoles.insert r
      if !outConsts.contains blk then
        work := work.push blk
  let mut visited : Std.HashSet _root_.Address := {}
  let mut seededRoles : Std.HashSet Ix.Kernel.Role := {}
  let maxInnerRounds := raw.records.size + baseRecords.size + 64
  for _ in [:Ix.Kernel.Role.all.length + 2] do
    wantedRoles := closeRoleSet wantedRoles
    for r in wantedRoles.toList do
      if !seededRoles.contains r then
        seededRoles := seededRoles.insert r
        if let some a := boundMap.get? r then
          if !visited.contains a then
            work := work.push a
        if let some es := evMap.get? r then
          for e in es do
            if let .proof pa := e then
              if !visited.contains pa then
                work := work.push pa
    if work.isEmpty then break
    for _ in [:maxInnerRounds] do
      if work.isEmpty then break
      let mut nextWork : Array _root_.Address := #[]
      for a in work do
        if visited.contains a then continue
        visited := visited.insert a
        if let some r := addrToRole.get? a then
          wantedRoles := wantedRoles.insert r
        let mut c? : Option Ixon.Constant := decodedCache.get? a
        let mut fromRaw : Bool := false
        if c?.isNone then
          let hex := rootAddrHex a
          match ← decodeRawRecord raw hex with
          | some (bytes, c) =>
            fromRaw := true
            if !outConsts.contains a then
              outConsts := outConsts.insert a
                { buf := bytes, off := 0, len := bytes.size, cache := some c }
            decodedCache := decodedCache.insert a c
            if !outHints.contains a then
              if let some hs := raw.hints.get? hex then
                let h ← parseHintStr hex hs
                outHints := outHints.insert a h
            if let .muts members := c.info then
              let mut projs : Array (_root_.Address × ByteArray × Ixon.Constant) := #[]
              for (m, i) in members.zipIdx do
                let iu := i.toUInt64
                match m with
                | .defn _ => projs := projs.push (mkProjWrapper (.dPrj ⟨iu, a⟩))
                | .recr _ => projs := projs.push (mkProjWrapper (.rPrj ⟨iu, a⟩))
                | .indc ind =>
                  projs := projs.push (mkProjWrapper (.iPrj ⟨iu, a⟩))
                  for (_, cidx) in ind.ctors.zipIdx do
                    projs := projs.push (mkProjWrapper (.cPrj ⟨iu, cidx.toUInt64, a⟩))
              for (pa, pbytes, pc) in projs do
                if !outConsts.contains pa then
                  outConsts := outConsts.insert pa
                    { buf := pbytes, off := 0, len := pbytes.size, cache := some pc }
                if !decodedCache.contains pa then
                  decodedCache := decodedCache.insert pa pc
                if !outHints.contains pa then
                  let phex := rootAddrHex pa
                  if let some hs := raw.hints.get? phex then
                    let h ← parseHintStr phex hs
                    outHints := outHints.insert pa h
            c? := some c
          | none =>
            if let some bhex := raw.blobs.get? hex then
              if !outBlobs.contains a then
                let some b := bytesOfHex bhex
                  | throw s!"support blob: bad hex bytes at {hex}"
                outBlobs := outBlobs.insert a b
        if let some c := c? then
          for dep in c.refs do
            if let some r := addrToRole.get? dep then
              wantedRoles := wantedRoles.insert r
            if !visited.contains dep then
              nextWork := nextWork.push dep
          if let some blk := constProjBlock? c then
            if let some r := addrToRole.get? blk then
              wantedRoles := wantedRoles.insert r
            if !visited.contains blk then
              nextWork := nextWork.push blk
          if fromRaw then
            if let .muts _ := c.info then
              if let some rbs := raw.blockRecs.get? a then
                for rb in rbs do
                  if let some r := addrToRole.get? rb then
                    wantedRoles := wantedRoles.insert r
                  if !visited.contains rb then
                    nextWork := nextWork.push rb
      work := nextWork
  wantedRoles := closeRoleSet wantedRoles
  let minimalTable : Ix.Kernel.RoleTable := {
    version := defaultTable.version
    bound := defaultTable.bound.filter fun (r, _) => wantedRoles.contains r
    evidence := defaultTable.evidence.filter fun (r, _) => wantedRoles.contains r
  }
  let _ ← minimalTable.check.mapError fun e =>
    s!"loadMinimalSupportEnv: minimal role table check failed: {e}"
  let bindingBytes := minimalTable.toBytes
  let bindingAddr := _root_.Address.admissionHash bindingBytes
  let outNamed : IxonNamedMap :=
    base.named.fold (init := emptyIxonNamedMap base.named.size) fun m n entry =>
      if outConsts.contains entry.addr then m.insert n entry else m
  let outAddrToName : Std.HashMap _root_.Address Ix.Name :=
    base.addrToName.fold (init := {}) fun m a n =>
      if outConsts.contains a then m.insert a n else m
  let filteredHints : Std.HashMap _root_.Address Lean.ReducibilityHints :=
    outHints.fold (init := {}) fun m a h =>
      if outConsts.contains a then m.insert a h else m
  return {
    base.clearModels with
    consts := outConsts
    named := outNamed
    addrToName := outAddrToName
    blobs := outBlobs
    anonHints := filteredHints
    roleBinding := some { address := bindingAddr, bytes := bindingBytes }
  }

/-- Core axiom-free `Nat`/`Bool`/logic/quotient roles hydrated by `PreludeMode.certifiedNatBool`.
Every role here is backed by committed, kernel-checked records in `Ix.Kernel.Reader.RoleData`
and bound in `Ix.Kernel.Reader.defaultTable`. -/
def coreCertifiedRoles : List Ix.Kernel.Role :=
  [ .nat, .natZero, .natSucc, .natRec
  , .natPred, .natAdd, .natSub, .natMul, .natDiv, .natMod, .natPow
  , .natBeq, .natBle, .natGcd, .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight
  , .bool, .boolFalse, .boolTrue, .boolRec
  , .eq, .eqRefl, .eqRec
  , .true, .trueIntro
  , .false, .falseRec
  , .punit, .punitUnit, .punitRec
  , .empty, .emptyRec
  , .and, .andIntro, .andRec
  , .quot, .quotMk, .quotLift, .quotInd, .quotSound
  ]

/-- Build the certified minimal `Ixon.Env` hydrated from `Ix.Kernel.Reader.RoleData`
and `Ix.Kernel.Reader.defaultTable`, with canonical `named` / `names` / `addrToName` entries
registered for every role in `coreCertifiedRoles`. -/
def certifiedPreludeIxonEnv : Except String Ixon.Env := do
  let base ← loadMinimalSupportEnv {} coreCertifiedRoles
  let table ← Ix.Kernel.Reader.defaultTable
  let boundMap : Std.HashMap Ix.Kernel.Role _root_.Address :=
    table.bound.foldl (init := {}) fun m (r, a) => m.insert r a
  let mut env := base
  for r in coreCertifiedRoles do
    if let some addr := boundMap.get? r then
      if env.consts.contains addr then
        let nm := kernelNameToIxName r.leanName
        env := { env with names := insertNamePrefixes env.names nm }
        env := env.registerNameAddr nm addr
  return env

/-! ## Total, Pure Anonymous Ixon → `Ix.ConstantInfo` Decompiler -/

private def decompileUniv (lps : Array Ix.Name) : _root_.Ixon.Univ → Except String Ix.Level
  | .zero => .ok Ix.Frontend.Level.mkZero
  | .succ inner => do
    let u ← decompileUniv lps inner
    .ok (Ix.Frontend.Level.mkSucc u)
  | .max a b => do
    let ua ← decompileUniv lps a
    let ub ← decompileUniv lps b
    .ok (Ix.Frontend.Level.mkMax ua ub)
  | .imax a b => do
    let ua ← decompileUniv lps a
    let ub ← decompileUniv lps b
    .ok (Ix.Frontend.Level.mkIMax ua ub)
  | .var idx =>
    match lps[idx.toNat]? with
    | some nm => .ok (Ix.Frontend.Level.mkParam nm)
    | none => .error s!"decompileUniv: level var {idx} out of range ({lps.size})"

private def decompileUnivAt (c : Ixon.Constant) (lps : Array Ix.Name) (uIdx : UInt64) :
    Except String Ix.Level :=
  match c.univs[uIdx.toNat]? with
  | some u => decompileUniv lps u
  | none => .error s!"decompileUnivAt: univ index {uIdx} out of range ({c.univs.size})"

private def decompileUnivIndices (c : Ixon.Constant) (lps : Array Ix.Name)
    (uIdxs : Array UInt64) : Except String (Array Ix.Level) :=
  uIdxs.mapM (decompileUnivAt c lps)

/-- Total, memoized, DAG-linear anonymous Ixon expression decompiler.
Decreases `shareFuel` strictly on every `.share` hop and structurally on `sizeOf e`
otherwise (zero `partial`, zero `unsafe`). -/
private def decompileExprMemo
    (env : Ixon.Env) (storeFn : _root_.Address → Option Ixon.Constant)
    (c : Ixon.Constant) (owner : _root_.Address)
    (nameOfRef : Ix.Kernel.ConstRef _root_.Address → Option Ix.Name)
    (lps : Array Ix.Name) :
    Nat → Ixon.Expr → StateT (Std.HashMap Nat Ix.Expr) (Except String) Ix.Expr
  | 0, .share idx =>
    throw s!"decompileExpr: sharing depth exhausted at share {idx}"
  | fuel + 1, .share idx => do
    let i := idx.toNat
    if let some hit := (← get).get? i then
      return hit
    match c.sharing[i]? with
    | some shared =>
      let res ← decompileExprMemo env storeFn c owner nameOfRef lps fuel shared
      modify (·.insert i res)
      return res
    | none =>
      throw s!"decompileExpr: share index {idx} out of range ({c.sharing.size})"
  | _, .sort uIdx => do
    let u ← decompileUnivAt c lps uIdx
    pure (Ix.Frontend.Expr.mkSort u)
  | _, .var i =>
    pure (Ix.Frontend.Expr.mkBVar i.toNat)
  | _, .ref rIdx uIdxs => do
    let some addr := c.refs[rIdx.toNat]?
      | throw s!"decompileExpr: ref index {rIdx} out of range ({c.refs.size})"
    let some ref := Ix.Kernel.Reader.resolve storeFn addr
      | throw s!"decompileExpr: unresolved ref address {rootAddrHex addr}"
    let some nm := nameOfRef ref
      | throw s!"decompileExpr: unnamed ref {rootAddrHex addr}"
    let lvls ← decompileUnivIndices c lps uIdxs
    pure (Ix.Frontend.Expr.mkConst nm lvls)
  | _, .recur mIdx uIdxs => do
    let some nm := nameOfRef (.member owner mIdx.toNat)
      | throw s!"decompileExpr: unnamed recur member {mIdx} of {rootAddrHex owner}"
    let lvls ← decompileUnivIndices c lps uIdxs
    pure (Ix.Frontend.Expr.mkConst nm lvls)
  | fuel, .prj rIdx fieldIdx val => do
    let some addr := c.refs[rIdx.toNat]?
      | throw s!"decompileExpr: prj ref index {rIdx} out of range ({c.refs.size})"
    let some ref := Ix.Kernel.Reader.resolve storeFn addr
      | throw s!"decompileExpr: unresolved prj type address {rootAddrHex addr}"
    let some nm := nameOfRef ref
      | throw s!"decompileExpr: unnamed prj type {rootAddrHex addr}"
    let val' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel val
    pure (Ix.Frontend.Expr.mkProj nm fieldIdx.toNat val')
  | _, .nat rIdx => do
    let some addr := c.refs[rIdx.toNat]?
      | throw s!"decompileExpr: nat blob ref index {rIdx} out of range ({c.refs.size})"
    let some blob := env.blobs.get? addr
      | throw s!"decompileExpr: missing nat blob at {rootAddrHex addr}"
    pure (Ix.Frontend.Expr.mkNatLit (Nat.fromBytesLE blob.data))
  | _, .str rIdx => do
    let some addr := c.refs[rIdx.toNat]?
      | throw s!"decompileExpr: str blob ref index {rIdx} out of range ({c.refs.size})"
    let some blob := env.blobs.get? addr
      | throw s!"decompileExpr: missing str blob at {rootAddrHex addr}"
    match String.fromUTF8? blob with
    | some s => pure (Ix.Frontend.Expr.mkStrLit s)
    | none => throw s!"decompileExpr: invalid UTF-8 string blob at {rootAddrHex addr}"
  | fuel, .app f a => do
    let f' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel f
    let a' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel a
    pure (Ix.Frontend.Expr.mkApp f' a')
  | fuel, .lam t b => do
    let t' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel t
    let b' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel b
    pure (Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "x") t' b' .default)
  | fuel, .all t b => do
    let t' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel t
    let b' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel b
    pure (Ix.Frontend.Expr.mkForallE (Ix.Frontend.Name.simple "x") t' b' .default)
  | fuel, .letE nonDep _ t v b => do
    let t' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel t
    let v' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel v
    let b' ← decompileExprMemo env storeFn c owner nameOfRef lps fuel b
    pure (Ix.Frontend.Expr.mkLetE (Ix.Frontend.Name.simple "x") t' v' b' nonDep)
termination_by fuel e => (fuel, sizeOf e)

private def decompileExpr
    (env : Ixon.Env) (storeFn : _root_.Address → Option Ixon.Constant)
    (c : Ixon.Constant) (owner : _root_.Address)
    (nameOfRef : Ix.Kernel.ConstRef _root_.Address → Option Ix.Name)
    (lps : Array Ix.Name) (e : Ixon.Expr) : Except String Ix.Expr :=
  Prod.fst <$>
    (decompileExprMemo env storeFn c owner nameOfRef lps (c.sharing.size + 1) e).run {}

/-- Collect the transitive dependency closure of `seedAddrs` inside `storeMap`,
always pulling in owning `muts` blocks and the recursor families of every reached
inductive block (total bounded fixpoint; zero `partial`). -/
private def collectRoleClosure
    (storeMap : Std.HashMap _root_.Address Ixon.Constant)
    (recIdx : Ix.Kernel.Reader.RecIndex)
    (seedAddrs : Array _root_.Address) : Array _root_.Address := Id.run do
  let mut visited : Std.HashSet _root_.Address := {}
  let mut order : Array _root_.Address := #[]
  let mut work : Array _root_.Address := seedAddrs
  let maxRounds := storeMap.size + 1
  for _ in [:maxRounds] do
    if work.isEmpty then break
    let mut next : Array _root_.Address := #[]
    for a in work do
      if visited.contains a then continue
      let some c := storeMap.get? a | continue
      visited := visited.insert a
      order := order.push a
      for dep in c.refs do
        if storeMap.contains dep && !visited.contains dep then
          next := next.push dep
      match c.info with
      | .iPrj p =>
        if storeMap.contains p.block && !visited.contains p.block then
          next := next.push p.block
      | .cPrj p =>
        if storeMap.contains p.block && !visited.contains p.block then
          next := next.push p.block
      | .rPrj p =>
        if storeMap.contains p.block && !visited.contains p.block then
          next := next.push p.block
      | .dPrj p =>
        if storeMap.contains p.block && !visited.contains p.block then
          next := next.push p.block
      | .muts _ =>
        if let some shape := recIdx.blocks.get? a then
          for recRef in shape.recs do
            let rb := recRef.block
            if storeMap.contains rb && !visited.contains rb then
              next := next.push rb
      | .recr _ =>
        if let some entry := recIdx.recs.get? (.member a 0) then
          if storeMap.contains entry.block && !visited.contains entry.block then
            next := next.push entry.block
          let mb := entry.major.block
          if storeMap.contains mb && !visited.contains mb then
            next := next.push mb
      | _ => pure ()
    work := next
  return order

/-- Apply ergonomic implicit-binder annotations to well-known core logic/quotient
constants so `.ix` source can write `Eq.refl x`, `And.intro h1 h2`, etc. without
changing alpha-invariant Ixon hashes. -/
private def applyCoreBinderInfos (nm : Ix.Name) (ci : Ix.ConstantInfo) : Ix.ConstantInfo :=
  let implicitCount : Nat :=
    if nm == Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "Eq") then 1
    else if nm == Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Eq" "refl") then 1
    else if nm == Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "And" "intro") then 2
    else if nm == Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "Quot") then 1
    else if nm == Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Quot" "mk") then 1
    else 0
  if implicitCount == 0 then ci
  else match ci with
    | .inductInfo v =>
      .inductInfo { v with cnst := { v.cnst with type := setLeadingImplicit implicitCount v.cnst.type } }
    | .ctorInfo v =>
      .ctorInfo { v with cnst := { v.cnst with type := setLeadingImplicit implicitCount v.cnst.type } }
    | .quotInfo v =>
      .quotInfo { v with cnst := { v.cnst with type := setLeadingImplicit implicitCount v.cnst.type } }
    | other => other

/-- Add pure, safe, axiom-free `Unit` (`inductive Unit : Type | unit : Unit`),
`<Ind>.casesOn` / `<Ind>.recOn` for core inductives, and `Bool.not` / `Bool.and` /
`Bool.or` / `Bool.xor` / `and` / `or` to a hydrated prelude `IxElabEnv`. -/
private def addCertifiedPreludeAuxiliaries (env0 : Ix.Frontend.Elab.IxElabEnv) :
    Ix.Frontend.Elab.IxElabEnv := Id.run do
  let mut env := env0
  -- 1. Generate `.recOn` and `.casesOn` for core decompiled inductives that have a `.rec`.
  let coreIndNames : List String :=
    ["Nat", "Bool", "Eq", "True", "False", "PUnit", "Empty", "And"]
  for nmStr in coreIndNames do
    let indNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple nmStr)
    let recNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr indNm "rec")
    match env.consts.get? indNm, env.consts.get? recNm with
    | some (.inductInfo iv), some (.recInfo rv) =>
      let recOnNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr indNm "recOn")
      if !env.contains recOnNm then
        if let some recOnDef := Ix.Frontend.AuxDecls.generateRecOn indNm rv then
          env := env.addConst (Ix.Frontend.Expr.ConstantInfo.rehash (.defnInfo recOnDef))
      let casesOnNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr indNm "casesOn")
      if !env.contains casesOnNm then
        let ctors : Array Ix.ConstructorVal := iv.ctors.filterMap fun cn =>
          match env.consts.get? cn with
          | some (.ctorInfo cv) => some cv
          | _ => none
        if ctors.size == iv.ctors.size then
          if let some casesOnDef := Ix.Frontend.AuxDecls.generateCasesOn iv ctors rv then
            env := env.addConst (Ix.Frontend.Expr.ConstantInfo.rehash (.defnInfo casesOnDef))
    | _, _ => pure ()
  -- 2. Register axiom-free 0-universe `Unit` (`inductive Unit : Type | unit : Unit`) with
  --    `.rec`, `.recOn`, `.casesOn`, `._ctorIdx` so unit-returning `--assert-ok` contracts
  --    are accepted as 1-constructor enums by both `IxCK` and `IxCC.Correct.groundCheck`.
  let unitNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "Unit")
  if !env.contains unitNm then
    let unitCtorNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Unit" "unit")
    let type0 := Ix.Frontend.Expr.mkSort (Ix.Frontend.Level.mkSucc Ix.Frontend.Level.mkZero)
    let unitConst := Ix.Frontend.Expr.mkConst unitNm #[]
    let iv : Ix.InductiveVal := {
      cnst := { name := unitNm, levelParams := #[], type := type0 }
      numParams := 0, numIndices := 0, all := #[unitNm]
      ctors := #[unitCtorNm], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cv : Ix.ConstructorVal := {
      cnst := { name := unitCtorNm, levelParams := #[], type := unitConst }
      induct := unitNm, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    }
    env := Ix.Frontend.AuxDecls.registerCanonicalInductiveBlock env #[(iv, #[cv])]
  -- 3. Register pure safe `Bool` combinators (`Bool.not`, `Bool.and`, `Bool.or`, `Bool.xor`,
  --    `and`, `or`) over `Bool.casesOn` so `!`, `&&`, `||` work without axioms.
  let boolNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "Bool")
  let boolFalseNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "false")
  let boolTrueNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "true")
  let boolCasesOnNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "casesOn")
  if env.contains boolCasesOnNm then
    let boolTy := Ix.Frontend.Expr.mkConst boolNm #[]
    let bFalse := Ix.Frontend.Expr.mkConst boolFalseNm #[]
    let bTrue := Ix.Frontend.Expr.mkConst boolTrueNm #[]
    let lvl1 := Ix.Frontend.Level.mkSucc Ix.Frontend.Level.mkZero
    let motive := Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "_") boolTy boolTy .default
    let casesBool (scrut onFalse onTrue : Ix.Expr) : Ix.Expr :=
      Ix.Frontend.Expr.mkAppN
        (Ix.Frontend.Expr.mkConst boolCasesOnNm #[lvl1])
        #[motive, scrut, onFalse, onTrue]
    let boolUnTy := Ix.Frontend.Expr.mkForallE (Ix.Frontend.Name.simple "b") boolTy boolTy .default
    let boolBinTy :=
      Ix.Frontend.Expr.mkForallE (Ix.Frontend.Name.simple "a") boolTy
        (Ix.Frontend.Expr.mkForallE (Ix.Frontend.Name.simple "b") boolTy boolTy .default) .default
    let addSafeDef (e : Ix.Frontend.Elab.IxElabEnv) (nm : Ix.Name)
        (ty val : Ix.Expr) (hints : Lean.ReducibilityHints := .abbrev) :
        Ix.Frontend.Elab.IxElabEnv :=
      if e.contains nm then e
      else e.addConst (Ix.Frontend.Expr.ConstantInfo.rehash (.defnInfo {
        cnst := { name := nm, levelParams := #[], type := ty }
        value := val
        hints
        safety := .safe
        all := #[nm]
      }))
    let bNotNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "not")
    let bNotVal := Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "b") boolTy
      (casesBool (Ix.Frontend.Expr.mkBVar 0) bTrue bFalse) .default
    env := addSafeDef env bNotNm boolUnTy bNotVal
    let bAndNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "and")
    let bAndVal := Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "a") boolTy
      (Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "b") boolTy
        (casesBool (Ix.Frontend.Expr.mkBVar 1) bFalse (Ix.Frontend.Expr.mkBVar 0)) .default) .default
    env := addSafeDef env bAndNm boolBinTy bAndVal
    let bOrNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "or")
    let bOrVal := Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "a") boolTy
      (Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "b") boolTy
        (casesBool (Ix.Frontend.Expr.mkBVar 1) (Ix.Frontend.Expr.mkBVar 0) bTrue) .default) .default
    env := addSafeDef env bOrNm boolBinTy bOrVal
    let bXorNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Bool" "xor")
    let bXorVal := Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "a") boolTy
      (Ix.Frontend.Expr.mkLam (Ix.Frontend.Name.simple "b") boolTy
        (casesBool (Ix.Frontend.Expr.mkBVar 1)
          (Ix.Frontend.Expr.mkBVar 0)
          (Ix.Frontend.Expr.mkApp (Ix.Frontend.Expr.mkConst bNotNm #[]) (Ix.Frontend.Expr.mkBVar 0)))
        .default) .default
    env := addSafeDef env bXorNm boolBinTy bXorVal
    let andFnNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "and")
    env := addSafeDef env andFnNm boolBinTy (Ix.Frontend.Expr.mkConst bAndNm #[])
    let orFnNm := Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "or")
    env := addSafeDef env orFnNm boolBinTy (Ix.Frontend.Expr.mkConst bOrNm #[])
  return env

/-- Hydrate the certified axiom-free prelude `IxElabEnv` together with the mapping from
each hydrated constant name to its exact committed `_root_.Address` in `defaultTableSupport`
and the backing `certifiedPreludeIxonEnv`. -/
private def certifiedPreludeElabEnvFull :
    Except String (Ix.Frontend.Elab.IxElabEnv × Array (Ix.Name × _root_.Address) × Ixon.Env) := do
  let preludeIxon ← certifiedPreludeIxonEnv
  let table ← Ix.Kernel.Reader.defaultTable
  -- Decode all records of `preludeIxon` into a store map + sorted record array.
  let records ← Ix.Compile.BinderData.recordsOf preludeIxon
  let storeMap : Std.HashMap _root_.Address Ixon.Constant :=
    records.foldl (init := {}) fun m (a, c) => m.insert a c
  let storeFn (a : _root_.Address) : Option Ixon.Constant := storeMap.get? a
  let recIdx := Ix.Kernel.Reader.buildIndex storeFn records
  -- Resolve seed addresses for `coreCertifiedRoles` and compute the closed subgraph.
  let boundMap : Std.HashMap Ix.Kernel.Role _root_.Address :=
    table.bound.foldl (init := {}) fun m (r, a) => m.insert r a
  let mut seedAddrs : Array _root_.Address := #[]
  for r in coreCertifiedRoles do
    if let some a := boundMap.get? r then
      if storeMap.contains a then
        seedAddrs := seedAddrs.push a
  let visitedOrder := collectRoleClosure storeMap recIdx seedAddrs
  -- Map `ConstRef` → canonical `Ix.Name` from the full default role table first.
  let mut roleRefName : Std.HashMap (Ix.Kernel.ConstRef _root_.Address) Ix.Name := {}
  for (r, a) in table.bound do
    if let some ref := Ix.Kernel.Reader.resolve storeFn a then
      if !roleRefName.contains ref then
        roleRefName := roleRefName.insert ref (kernelNameToIxName r.leanName)
  -- Assign canonical, collision-free `Ix.Name`s to every constant in `visitedOrder`,
  -- matching `Ix.Cert.compileReport`'s inductive/recursor naming invariants.
  let preludeNs := Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Ix" "Prelude")
  let mut nameMap : Std.HashMap (Ix.Kernel.ConstRef _root_.Address) Ix.Name := {}
  let mut blockIndAll : Std.HashMap _root_.Address (Array Ix.Name) := {}
  let mut blockIndLvls : Std.HashMap _root_.Address Nat := {}
  let mut indCtorNames : Std.HashMap (Ix.Kernel.ConstRef _root_.Address) (Array Ix.Name) := {}
  let mut committedList : Array (Ix.Name × _root_.Address) := #[]
  -- Pass 1: name all inductive blocks, their constructors, and their indexed recursors.
  for a in visitedOrder do
    let some c := storeMap.get? a | continue
    if let .muts ms := c.info then
      let indMembers := ms.zipIdx.filterMap fun
        | (.indc ind, i) => some (i, ind)
        | _ => none
      if !indMembers.isEmpty then
        let orderIdx : Array Nat := match recIdx.blocks.get? a with
          | some shape => shape.order
          | none => indMembers.map (·.1)
        let mut allNames : Array Ix.Name := #[]
        let mut firstLvls : Nat := 0
        for (i, pos) in orderIdx.zipIdx do
          if let some (.indc ind) := ms[i]? then
            if pos == 0 then firstLvls := ind.lvls.toNat
            let ref : Ix.Kernel.ConstRef _root_.Address := .member a i
            let indNm := match roleRefName.get? ref with
              | some rn => rn
              | none =>
                Ix.Frontend.Name.rehash
                  (Ix.Frontend.Name.mkStr preludeNs s!"_ind_{rootAddrHex a}_{i}")
            nameMap := nameMap.insert ref indNm
            allNames := allNames.push indNm
            committedList := committedList.push (indNm, projRecordAddr (.iPrj ⟨i.toUInt64, a⟩))
            let mut cNames : Array Ix.Name := #[]
            for (_, cidx) in ind.ctors.zipIdx do
              let cref : Ix.Kernel.ConstRef _root_.Address := .ctor a i cidx
              let cNm := match roleRefName.get? cref with
                | some rn => rn
                | none => Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr indNm s!"ctor_{cidx}")
              nameMap := nameMap.insert cref cNm
              cNames := cNames.push cNm
              committedList := committedList.push
                (cNm, projRecordAddr (.cPrj ⟨i.toUInt64, cidx.toUInt64, a⟩))
            indCtorNames := indCtorNames.insert ref cNames
        blockIndAll := blockIndAll.insert a allNames
        blockIndLvls := blockIndLvls.insert a firstLvls
        if let some shape := recIdx.blocks.get? a then
          for (recRef, m) in shape.recs.zipIdx do
            let recNm := match roleRefName.get? recRef with
              | some rn => rn
              | none =>
                if h : m < allNames.size then
                  Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr allNames[m] "rec")
                else
                  let firstNm := allNames[0]?.getD preludeNs
                  Ix.Frontend.Name.rehash
                    (Ix.Frontend.Name.mkStr firstNm s!"rec_{m - allNames.size + 1}")
            nameMap := nameMap.insert recRef recNm
            let recAddr := match recRef with
              | .member rb j =>
                match storeMap.get? rb with
                | some rc =>
                  match rc.info with
                  | .recr _ => rb
                  | .muts _ => projRecordAddr (.rPrj ⟨j.toUInt64, rb⟩)
                  | _ => rb
                | none => rb
              | .ctor rb _ _ => rb
            committedList := committedList.push (recNm, recAddr)
  -- Pass 2: name all remaining non-inductive singletons and `muts` definition blocks.
  for a in visitedOrder do
    let some c := storeMap.get? a | continue
    match c.info with
    | .defn _ | .axio _ | .quot _ =>
      let ref : Ix.Kernel.ConstRef _root_.Address := .member a 0
      if !nameMap.contains ref then
        let nm := match roleRefName.get? ref with
          | some rn => rn
          | none =>
            Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr preludeNs s!"_c_{rootAddrHex a}")
        nameMap := nameMap.insert ref nm
        committedList := committedList.push (nm, a)
    | .muts ms =>
      let hasInd := ms.any fun | .indc _ => true | _ => false
      if !hasInd then
        for (m, i) in ms.zipIdx do
          let ref : Ix.Kernel.ConstRef _root_.Address := .member a i
          if !nameMap.contains ref then
            let nm := match roleRefName.get? ref with
              | some rn => rn
              | none =>
                Ix.Frontend.Name.rehash
                  (Ix.Frontend.Name.mkStr preludeNs s!"_m_{rootAddrHex a}_{i}")
            nameMap := nameMap.insert ref nm
            let pAddr := match m with
              | .defn _ => projRecordAddr (.dPrj ⟨i.toUInt64, a⟩)
              | .recr _ => projRecordAddr (.rPrj ⟨i.toUInt64, a⟩)
              | .indc _ => projRecordAddr (.iPrj ⟨i.toUInt64, a⟩)
            committedList := committedList.push (nm, pAddr)
    | _ => pure ()
  let nameOfRef (ref : Ix.Kernel.ConstRef _root_.Address) : Option Ix.Name :=
    nameMap.get? ref
  -- Pass 3: decompile every constant in `visitedOrder` into `ixConsts : IxEnvMap`.
  let mut ixConsts : IxEnvMap := emptyIxEnvMap (visitedOrder.size * 2 + 16)
  let mut indGroups : Array (Array Ix.Name) := #[]
  let decompileDefMember (owner : _root_.Address) (c : Ixon.Constant)
      (addr : _root_.Address) (nm : Ix.Name) (allNames : Array Ix.Name) (d : Ixon.Definition) :
      Except String Ix.ConstantInfo := do
    let lps := mkLevelParamNames d.lvls.toNat
    let ty ← decompileExpr preludeIxon storeFn c owner nameOfRef lps d.typ
    let val ← decompileExpr preludeIxon storeFn c owner nameOfRef lps d.value
    let cnst : Ix.ConstantVal := { name := nm, levelParams := lps, type := ty }
    let ci : Ix.ConstantInfo := match d.kind with
      | .defn =>
        let hints := preludeIxon.anonHints.getD addr (.regular 1)
        .defnInfo { cnst, value := val, hints, safety := toLeanSafety d.safety, all := allNames }
      | .thm =>
        .thmInfo { cnst, value := val, all := allNames }
      | .opaq =>
        .opaqueInfo { cnst, value := val, isUnsafe := d.safety == .unsaf, all := allNames }
    pure (Ix.Frontend.Expr.ConstantInfo.rehash ci)
  let decompileRecMember (owner : _root_.Address) (c : Ixon.Constant)
      (ref : Ix.Kernel.ConstRef _root_.Address) (r : Ixon.Recursor) :
      Except String (Option (Ix.Name × Ix.ConstantInfo)) := do
    let some nm := nameOfRef ref | return none
    let some entry := recIdx.recs.get? ref
      | throw s!"certifiedPreludeElabEnv: recursor {nm.pretty} not indexed"
    let some allNames := blockIndAll.get? entry.block
      | throw s!"certifiedPreludeElabEnv: recursor {nm.pretty} missing block family"
    let some majorCtors := indCtorNames.get? entry.major
      | throw s!"certifiedPreludeElabEnv: recursor {nm.pretty} missing major constructors"
    let blockLvls := blockIndLvls.getD entry.block 0
    let lps :=
      if entry.large && r.lvls.toNat == blockLvls + 1 then
        #[Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "u_elim")] ++
          mkLevelParamNames blockLvls
      else
        mkLevelParamNames r.lvls.toNat
    let ty ← decompileExpr preludeIxon storeFn c owner nameOfRef lps r.typ
    let mut rules : Array Ix.RecursorRule := #[]
    for (rule, idx) in r.rules.zipIdx do
      let some ctorNm := majorCtors[idx]?
        | throw s!"certifiedPreludeElabEnv: recursor {nm.pretty} rule {idx} exceeds major ctors"
      let rhs ← decompileExpr preludeIxon storeFn c owner nameOfRef lps rule.rhs
      rules := rules.push { ctor := ctorNm, nfields := rule.fields.toNat, rhs }
    let ci := Ix.Frontend.Expr.ConstantInfo.rehash (.recInfo {
      cnst := { name := nm, levelParams := lps, type := ty }
      all := allNames
      numParams := r.params.toNat
      numIndices := r.indices.toNat
      numMotives := r.motives.toNat
      numMinors := r.minors.toNat
      rules
      k := r.k
      isUnsafe := r.isUnsafe
    })
    pure (some (nm, ci))
  for a in visitedOrder do
    let some c := storeMap.get? a | continue
    match c.info with
    | .defn d =>
      let some nm := nameOfRef (.member a 0) | continue
      let ci ← decompileDefMember a c a nm #[nm] d
      ixConsts := ixConsts.insert nm ci
    | .axio ax =>
      let some nm := nameOfRef (.member a 0) | continue
      let lps := mkLevelParamNames ax.lvls.toNat
      let ty ← decompileExpr preludeIxon storeFn c a nameOfRef lps ax.typ
      let ci := Ix.Frontend.Expr.ConstantInfo.rehash (.axiomInfo {
        cnst := { name := nm, levelParams := lps, type := ty }
        isUnsafe := ax.isUnsafe
      })
      ixConsts := ixConsts.insert nm ci
    | .quot q =>
      let some nm := nameOfRef (.member a 0) | continue
      let lps := mkLevelParamNames q.lvls.toNat
      let ty ← decompileExpr preludeIxon storeFn c a nameOfRef lps q.typ
      let ci := Ix.Frontend.Expr.ConstantInfo.rehash (applyCoreBinderInfos nm (.quotInfo {
        cnst := { name := nm, levelParams := lps, type := ty }
        kind := toLeanQuotKind q.kind
      }))
      ixConsts := ixConsts.insert nm ci
    | .recr r =>
      if let some (nm, ci) ← decompileRecMember a c (.member a 0) r then
        ixConsts := ixConsts.insert nm ci
    | .muts ms =>
      if let some allIndNames := blockIndAll.get? a then
        indGroups := indGroups.push allIndNames
      let defAll : Array Ix.Name := ms.zipIdx.filterMap fun
        | (.defn _, i) => nameOfRef (.member a i)
        | _ => none
      for (m, i) in ms.zipIdx do
        match m with
        | .indc ind =>
          let ref : Ix.Kernel.ConstRef _root_.Address := .member a i
          let some indNm := nameOfRef ref | continue
          let allNames := blockIndAll.getD a #[indNm]
          let cNames := indCtorNames.getD ref #[]
          let lps := mkLevelParamNames ind.lvls.toNat
          let ty ← decompileExpr preludeIxon storeFn c a nameOfRef lps ind.typ
          let indCi := Ix.Frontend.Expr.ConstantInfo.rehash (applyCoreBinderInfos indNm (.inductInfo {
            cnst := { name := indNm, levelParams := lps, type := ty }
            numParams := ind.params.toNat
            numIndices := ind.indices.toNat
            all := allNames
            ctors := cNames
            numNested := 0
            isRec := false
            isUnsafe := ind.isUnsafe
            isReflexive := false
          }))
          ixConsts := ixConsts.insert indNm indCi
          for (ctor, cidx) in ind.ctors.zipIdx do
            let some cNm := nameOfRef (.ctor a i cidx) | continue
            let cLps := mkLevelParamNames ctor.lvls.toNat
            let cTy ← decompileExpr preludeIxon storeFn c a nameOfRef cLps ctor.typ
            let ctorCi := Ix.Frontend.Expr.ConstantInfo.rehash (applyCoreBinderInfos cNm (.ctorInfo {
              cnst := { name := cNm, levelParams := cLps, type := cTy }
              induct := indNm
              cidx := ctor.cidx.toNat
              numParams := ctor.params.toNat
              numFields := ctor.fields.toNat
              isUnsafe := ctor.isUnsafe
            }))
            ixConsts := ixConsts.insert cNm ctorCi
        | .defn d =>
          let some nm := nameOfRef (.member a i) | continue
          let dAddr := projRecordAddr (.dPrj ⟨i.toUInt64, a⟩)
          let ci ← decompileDefMember a c dAddr nm (if defAll.isEmpty then #[nm] else defAll) d
          ixConsts := ixConsts.insert nm ci
        | .recr r =>
          if let some (nm, ci) ← decompileRecMember a c (.member a i) r then
            ixConsts := ixConsts.insert nm ci
    | .iPrj _ | .cPrj _ | .rPrj _ | .dPrj _ => pure ()
  -- Pass 4: recompute canonical inductive flags (`isRec`, `isReflexive`, `numNested`) so
  -- every hydrated inductive passes `Ix.IndFlags.validateIndGroup` / `Ix.Cert.compileReport`.
  let baseIxEnv : Ix.Environment := { consts := ixConsts }
  let cenv := Ix.CompileM.CompileEnv.new baseIxEnv
  let blockEnv : Ix.CompileM.BlockEnv := {
    all := @Std.HashSet.emptyWithCapacity Ix.Name Ix.Name.instBEq Ix.Name.instHashable 0
    current := Ix.Frontend.Name.rehash Ix.Frontend.Name.mkAnon
    mutCtx := default
    univCtx := []
  }
  for allNames in indGroups do
    match Ix.CompileM.CompileM.run cenv blockEnv {} (Ix.IndFlags.computeLeanIndFlags allNames) with
    | .error e =>
      throw s!"certifiedPreludeElabEnv: computeLeanIndFlags failed: {e}"
    | .ok (flags, _) =>
      for nm in allNames do
        if let some (.inductInfo iv) := ixConsts.get? nm then
          ixConsts := ixConsts.insert nm (.inductInfo {
            iv with
            isRec := flags.isRec
            isReflexive := flags.isReflexive
            numNested := flags.numNested
          })
  -- Pass 5: build `IxElabEnv`, populate `importMap`, and add safe `.casesOn`/`.recOn`/`Unit`/`Bool.*`.
  let finalIxEnv : Ix.Environment := { consts := ixConsts }
  let elab0 := Ix.Frontend.Elab.IxElabEnv.ofIxEnvironment finalIxEnv
  let impMap := committedList.foldl (init := elab0.importMap) fun m (nm, addr) =>
    m.insertName nm addr
  let elab1 := addCertifiedPreludeAuxiliaries (elab0.withImportMap impMap)
  return (elab1, committedList, preludeIxon)

/-- Pure certified axiom-free `IxElabEnv` hydrated from `defaultTableSupport` and
`Ix.Kernel.Reader.defaultTable` for `PreludeMode.certifiedNatBool`. -/
def certifiedPreludeElabEnv : Except String Ix.Frontend.Elab.IxElabEnv :=
  (·.1) <$> certifiedPreludeElabEnvFull

/-- Pure certified axiom-free BLAKE3-256 prelude `IxElabEnv` (elaborated once on top of
`certifiedPreludeElabEnvFull` with `seedPrelude := false`), preserving every committed
`RoleData` alignment entry for core `Nat`/`Bool` constants. -/
private def certifiedBlake3ElabEnvFull :
    Except String (Ix.Frontend.Elab.IxElabEnv × Array (Ix.Name × _root_.Address) × Ixon.Env) := do
  let (baseEnv, cmap, preludeIxon) ← certifiedPreludeElabEnvFull
  let blake3Env ← Blake3Prelude.elaborateBlake3Prelude baseEnv
  return (blake3Env, cmap, preludeIxon)

/-- Pure certified axiom-free `IxElabEnv` for `PreludeMode.certifiedBlake3`. -/
def certifiedBlake3ElabEnv : Except String Ix.Frontend.Elab.IxElabEnv :=
  (·.1) <$> certifiedBlake3ElabEnvFull

/-! ## Bottom-Up Prelude Address Alignment (Committed `defaultTable` Identity) -/

/-- Total, fuel-bounded bottom-up topological ordering of Ixon records (zero `partial`).
Every record appears after every in-store record named by `Ix.Compile.BinderData.targets`. -/
private def topoOrderAddrs
    (store : Std.HashMap _root_.Address Ixon.Constant)
    (records : Array (_root_.Address × Ixon.Constant)) :
    Except String (Array _root_.Address) := Id.run do
  let mut emitted : Std.HashSet _root_.Address := Std.HashSet.emptyWithCapacity records.size
  let mut remaining : Array _root_.Address := records.map (·.1)
  let mut out : Array _root_.Address := Array.emptyWithCapacity records.size
  for _ in [:records.size + 1] do
    if remaining.isEmpty then
      return .ok out
    let mut nextRem : Array _root_.Address := #[]
    let mut progressed := false
    for a in remaining do
      let depsReady : Bool := match store.get? a with
        | none => true
        | some c =>
          (Ix.Compile.BinderData.targets c).all fun dep =>
            dep == a || !store.contains dep || emitted.contains dep
      if depsReady then
        emitted := emitted.insert a
        out := out.push a
        progressed := true
      else
        nextRem := nextRem.push a
    if !progressed then
      return .error s!"alignPreludeAddrs: reference cycle among {nextRem.size} record(s)"
    remaining := nextRem
  if remaining.isEmpty then return .ok out
  else return .error "alignPreludeAddrs: topological sort fuel exhausted"

/-- Build the remap from freshly compiled (undecided-binder) prelude addresses to their exact
committed `defaultTableSupport` addresses for every prelude constant untouched by user source. -/
private def buildPreludeRemap
    (initElabEnv elabEnv : Ix.Frontend.Elab.IxElabEnv)
    (rawIxon preludeIxon : Ixon.Env)
    (committedList : Array (Ix.Name × _root_.Address)) :
    Std.HashMap _root_.Address _root_.Address := Id.run do
  let mut remap : Std.HashMap _root_.Address _root_.Address := {}
  for (nm, committedAddr) in committedList do
    let untouched : Bool :=
      match initElabEnv.consts.get? nm, elabEnv.consts.get? nm with
      | some c1, some c2 => c1 == c2
      | _, _ => false
    if untouched then
      if let some compiledAddr := rawIxon.getAddr? nm then
        remap := remap.insert compiledAddr committedAddr
        match rawIxon.getConst? compiledAddr, preludeIxon.getConst? committedAddr with
        | some rc, some pc =>
          match rc.info, pc.info with
          | .iPrj p1, .iPrj p2 => remap := remap.insert p1.block p2.block
          | .cPrj p1, .cPrj p2 => remap := remap.insert p1.block p2.block
          | .rPrj p1, .rPrj p2 => remap := remap.insert p1.block p2.block
          | .dPrj p1, .dPrj p2 => remap := remap.insert p1.block p2.block
          | _, _ => pure ()
        | _, _ => pure ()
  return remap

/-- Rewrite all non-prelude (user and auxiliary) records in `rawIxon` bottom-up so every
reference to an untouched prelude constant targets its exact committed `RoleData` address,
AND any record structurally identical (modulo `binders` section, with default resource modes)
to a committed structural record in `RoleData.prelude ++ RoleData.closure` deduplicates onto
that committed address (avoiding duplicate recursors on alpha-identical inductives such as
2-constructor enums colliding with `Bool` or 3-constructor enums colliding with `Ordering`). -/
private def alignPreludeAddrs
    (rawIxon : Ixon.Env) (addrRemap : Std.HashMap _root_.Address _root_.Address) :
    Except String Ixon.Env := do
  let records ← Ix.Compile.BinderData.recordsOf rawIxon
  if records.isEmpty then
    return rawIxon
  let preIdx := rawSupportIndex.structuralByStripped
  let store : Std.HashMap _root_.Address Ixon.Constant :=
    records.foldl (init := {}) fun m (a, c) => m.insert a c
  let order ← topoOrderAddrs store records
  let mut renamed : Std.HashMap _root_.Address _root_.Address := addrRemap
  let mut dropped : Std.HashSet _root_.Address :=
    addrRemap.fold (init := Std.HashSet.emptyWithCapacity addrRemap.size) fun s k _ => s.insert k
  let mut outConsts : Std.HashMap _root_.Address Ixon.LazyConstant :=
    Std.HashMap.emptyWithCapacity records.size
  for a in order do
    if addrRemap.contains a then
      continue
    let some c := store.get? a | continue
    let rename (x : _root_.Address) : _root_.Address := renamed.getD x x
    let c' := Ix.Compile.BinderData.rewriteRecord rename c c.binders
    if !Ix.Compile.BinderData.hasModes c' then
      if let some preAddr := preIdx.get? (strippedConstKey c') then
        renamed := renamed.insert a preAddr
        dropped := dropped.insert a
        continue
    let bytes := Ixon.serConstant c'
    let a' := _root_.Address.admissionHash bytes
    if !outConsts.contains a' then
      outConsts := outConsts.insert a' { buf := bytes, off := 0, len := bytes.size, cache := some c' }
    renamed := renamed.insert a a'
  let rename (x : _root_.Address) : _root_.Address := renamed.getD x x
  let outNamed : IxonNamedMap :=
    rawIxon.named.fold (init := emptyIxonNamedMap rawIxon.named.size) fun m n entry =>
      if dropped.contains entry.addr then
        m.insert n { addr := rename entry.addr, constMeta := .empty, original := none, hints := entry.hints }
      else
        m.insert n {
          entry with
          addr := rename entry.addr
          original := entry.original.map fun (origA, cm) => (rename origA, cm)
        }
  let outAddrToName : Std.HashMap _root_.Address Ix.Name :=
    rawIxon.addrToName.fold (init := {}) fun m a n => m.insert (rename a) n
  let outHints : Std.HashMap _root_.Address Lean.ReducibilityHints :=
    rawIxon.anonHints.fold (init := {}) fun m a h =>
      let a' := rename a
      if outConsts.contains a' then m.insert a' h else m
  let outAssumptions : Std.HashSet _root_.Address :=
    rawIxon.assumptions.fold (init := {}) fun s a => s.insert (rename a)
  return {
    rawIxon.clearModels with
    consts := outConsts
    named := outNamed
    addrToName := outAddrToName
    anonHints := outHints
    main := rawIxon.main.map rename
    assumptions := outAssumptions
  }

/-! ## Source String → Role-Bound `.ixe` Pipeline -/

/-- Output of compiling a `.ix` source string into a role-bound `.ixe` artifact. -/
structure FrontendIxeResult where
  /-- Pure BLAKE3 digest of `src.toUTF8`. -/
  sourceAddr : IxCC.Ixon.Address
  /-- Pure BLAKE3 digest of the canonical wire-encoded syntax tree (`stx`). -/
  syntaxAddr : IxCC.Ixon.Address
  /-- Parsed concrete syntax tree (`Ix.Frontend.Stx`). -/
  stx : Ix.Frontend.Stx
  /-- Elaborated environment (`Ix.Frontend.Elab.IxElabEnv`). -/
  elabEnv : Ix.Frontend.Elab.IxElabEnv
  /-- Raw compiled `Ixon.Env` immediately after `compileElabEnvCertified` / `compileElabEnvToIxon`. -/
  rawIxon : Ixon.Env
  /-- Role-bound `Ixon.Env` (aligned to `defaultTableSupport` and bound with `defaultTable`). -/
  boundIxon : Ixon.Env
  /-- Canonical serialized `.ixe` bytes (`Ixon.serEnv boundIxon`). -/
  ixeBytes : ByteArray
  /-- Canonical Merkle root of the decoded anonymous `.ixe` environment (`decodedEnv.root`). -/
  envRoot : IxCC.Ixon.Address
  /-- Target declaration name (or 64-hex address) requested by the caller. -/
  targetName : String
  /-- Canonical 32-byte Ixon address of the target declaration in `ixeBytes`. -/
  targetAddr : IxCC.Ixon.Address

/-- Resolve `declName` (either a 64-hex `IxCC.Ixon.Address` or a dotted Lean/Ix name)
against `boundIxon` and confirm presence in `decodedEnv.consts`. -/
private def resolveTargetAddr (boundIxon : Ixon.Env) (decodedEnv : IxCC.Ixon.V3.Env)
    (declName : String) : Except String IxCC.Ixon.Address :=
  match hexAddr? declName with
  | some addr =>
    if decodedEnv.consts.contains addr then .ok addr
    else .error s!"compileStringToIxe: target address {declName} not present in decoded .ixe"
  | none =>
    match boundIxon.getAddr? (parseDeclName declName) with
    | none => .error s!"compileStringToIxe: declaration '{declName}' not found in compiled Ixon.Env"
    | some rawAddr =>
      match ofRootAddr? rawAddr with
      | none => .error s!"compileStringToIxe: target '{declName}' has non-32-byte address"
      | some addr =>
        if decodedEnv.consts.contains addr then .ok addr
        else .error s!"compileStringToIxe: target '{declName}' ({addr}) absent from decoded .ixe"

/-- Canonical pure-Lean BLAKE3 digest of a syntax tree (`Stx`), matching
`Ix.Frontend.hashSyntax` byte-for-byte with its 32-byte invariant proved by type. -/
def hashSyntaxAddr (stx : Ix.Frontend.Stx) : IxCC.Ixon.Address :=
  blake3Addr (Ix.Frontend.Circuit.Wire.byteListToByteArray
    (Ix.Frontend.Circuit.Wire.encodeSyntaxAcc stx .nil))

/-- `toRootAddr (hashSyntaxAddr stx)` agrees definitionally with `Ix.Frontend.hashSyntax stx`. -/
theorem toRootAddr_hashSyntaxAddr (stx : Ix.Frontend.Stx) :
    toRootAddr (hashSyntaxAddr stx) = Ix.Frontend.hashSyntax stx :=
  rfl

private def resolvePreludeEnv (mode : PreludeMode) :
    Except String (Ix.Frontend.Elab.IxElabEnv × Option (Array (Ix.Name × _root_.Address) × Ixon.Env)) :=
  match mode with
  | .none => .ok (Ix.Frontend.Elab.IxElabEnv.empty, none)
  | .certifiedNatBool => do
    let (env, cmap, preludeIxon) ← certifiedPreludeElabEnvFull
    .ok (env, some (cmap, preludeIxon))
  | .certifiedBlake3 => do
    let (env, cmap, preludeIxon) ← certifiedBlake3ElabEnvFull
    .ok (env, some (cmap, preludeIxon))
  | .custom initEnv => .ok (initEnv, none)

private def collectExprConstRefs : Ix.Expr → Array Ix.Name → Array Ix.Name
  | .const nm _ _, acc => acc.push nm
  | .proj nm _ s _, acc => collectExprConstRefs s (acc.push nm)
  | .app f a _, acc => collectExprConstRefs a (collectExprConstRefs f acc)
  | .lam _ t b _ _, acc => collectExprConstRefs b (collectExprConstRefs t acc)
  | .forallE _ t b _ _, acc => collectExprConstRefs b (collectExprConstRefs t acc)
  | .letE _ t v b _ _, acc =>
    collectExprConstRefs b (collectExprConstRefs v (collectExprConstRefs t acc))
  | .mdata _ e _, acc => collectExprConstRefs e acc
  | .lit (.natVal _) _, acc => acc.push (Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "Nat"))
  | _, acc => acc

/-- Prune `elabEnv` down to all user-added/modified declarations plus `declName` and their
transitive constant closure (including every recursor of every reached inductive block),
preserving declaration order and contracts. Every name is canonically rehashed before map/set
lookup so unhashed names from elaboration or `AuxDecls` never collide in `Std.HashSet`. -/
private def pruneElabEnvForCompile
    (initElabEnv elabEnv : Ix.Frontend.Elab.IxElabEnv) (declName : String) :
    Ix.Frontend.Elab.IxElabEnv := Id.run do
  let emptyNameSet : @Std.HashSet Ix.Name Ix.Name.instBEq Ix.Name.instHashable :=
    @Std.HashSet.emptyWithCapacity Ix.Name Ix.Name.instBEq Ix.Name.instHashable 64
  let emptyRecMap : @Std.HashMap Ix.Name (Array Ix.Name) Ix.Name.instBEq Ix.Name.instHashable :=
    @Std.HashMap.emptyWithCapacity Ix.Name (Array Ix.Name) Ix.Name.instBEq Ix.Name.instHashable 32
  let mut initByHash : IxEnvMap := emptyIxEnvMap (initElabEnv.constOrder.length + 16)
  for nm in initElabEnv.constOrder do
    if let some ci := initElabEnv.consts.get? nm then
      initByHash := initByHash.insert (Ix.Frontend.Name.rehash nm) (Ix.Frontend.Expr.ConstantInfo.rehash ci)
  let mut elabByHash : IxEnvMap := emptyIxEnvMap (elabEnv.constOrder.length + 16)
  for nm in elabEnv.constOrder do
    if let some ci := elabEnv.consts.get? nm then
      elabByHash := elabByHash.insert (Ix.Frontend.Name.rehash nm) (Ix.Frontend.Expr.ConstantInfo.rehash ci)
  -- Index inductive → all recursors in `elabEnv` so every visited inductive retains its recursors.
  let mut indRecs := emptyRecMap
  for nm in elabEnv.constOrder do
    let nm' := Ix.Frontend.Name.rehash nm
    if let some (.recInfo rv) := elabByHash.get? nm' then
      for indNm in rv.all do
        let indNm' := Ix.Frontend.Name.rehash indNm
        let prev := indRecs.getD indNm' #[]
        indRecs := indRecs.insert indNm' (prev.push nm')
  -- Seed with every user-added or modified constant plus `declName`.
  let mut work : Array Ix.Name := #[]
  let targetNm := parseDeclName declName
  if elabByHash.contains targetNm then
    work := work.push targetNm
  for nm in elabEnv.constOrder do
    let nm' := Ix.Frontend.Name.rehash nm
    let isUserOrModified : Bool :=
      match initByHash.get? nm', elabByHash.get? nm' with
      | some c1, some c2 => !(c1 == c2)
      | none, some _ => true
      | _, _ => false
    if isUserOrModified then
      work := work.push nm'
  let quotPkg : Array Ix.Name := #[
    Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "Quot"),
    Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Quot" "mk"),
    Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Quot" "lift"),
    Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Quot" "ind"),
    Ix.Frontend.Name.rehash (Ix.Frontend.Name.mkStr2 "Quot" "sound")
  ]
  let mut visited := emptyNameSet
  let maxRounds := elabEnv.constOrder.length + 2
  for _ in [:maxRounds] do
    if work.isEmpty then break
    let mut nextWork : Array Ix.Name := #[]
    for nm in work do
      let nm' := Ix.Frontend.Name.rehash nm
      if visited.contains nm' then continue
      let some ci := elabByHash.get? nm' | continue
      visited := visited.insert nm'
      let deps : Array Ix.Name := match ci with
        | .axiomInfo v => collectExprConstRefs v.cnst.type #[]
        | .defnInfo v => (collectExprConstRefs v.value (collectExprConstRefs v.cnst.type #[])) ++ v.all
        | .thmInfo v => (collectExprConstRefs v.value (collectExprConstRefs v.cnst.type #[])) ++ v.all
        | .opaqueInfo v => (collectExprConstRefs v.value (collectExprConstRefs v.cnst.type #[])) ++ v.all
        | .quotInfo v => (collectExprConstRefs v.cnst.type #[]) ++ quotPkg
        | .inductInfo v =>
          let base := (collectExprConstRefs v.cnst.type #[]) ++ v.all ++ v.ctors
          v.all.foldl (fun acc indNm => acc ++ (indRecs.getD (Ix.Frontend.Name.rehash indNm) #[])) base
        | .ctorInfo v => (collectExprConstRefs v.cnst.type #[]).push v.induct
        | .recInfo v =>
          let base := (collectExprConstRefs v.cnst.type #[]) ++ v.all
          v.rules.foldl (fun acc r => collectExprConstRefs r.rhs (acc.push r.ctor)) base
      for dep in deps do
        let dep' := Ix.Frontend.Name.rehash dep
        if !visited.contains dep' && elabByHash.contains dep' then
          nextWork := nextWork.push dep'
    work := nextWork
  let mut out : Ix.Frontend.Elab.IxElabEnv := {
    elabEnv with
    consts := Ix.Frontend.Elab.IxElabEnv.empty.consts
    constOrder := []
  }
  for nm in elabEnv.constOrder.reverse do
    let nm' := Ix.Frontend.Name.rehash nm
    if visited.contains nm' then
      if let some ci := elabByHash.get? nm' then
        out := out.addConst ci
  return out

private def compileElabToRawIxon (useCertifiedIxon : Bool)
    (initElabEnv elabEnv : Ix.Frontend.Elab.IxElabEnv)
    (declName : String) (prunePrelude : Bool) :
    Except String Ixon.Env :=
  let envToCompile :=
    if prunePrelude then pruneElabEnvForCompile initElabEnv elabEnv declName
    else elabEnv
  if useCertifiedIxon then do
    let (ix, _) ← Ix.Frontend.compileElabEnvCertified envToCompile
    .ok ix
  else do
    let (ix, _) ← Ix.Frontend.compileElabEnvToIxon envToCompile
    .ok ix

private def alignIfPrelude
    (initElabEnv elabEnv : Ix.Frontend.Elab.IxElabEnv) (rawIxon : Ixon.Env)
    (preludePair? : Option (Array (Ix.Name × _root_.Address) × Ixon.Env)) :
    Except String Ixon.Env :=
  let remap := match preludePair? with
    | some (cmap, preludeIxon) => buildPreludeRemap initElabEnv elabEnv rawIxon preludeIxon cmap
    | none => {}
  alignPreludeAddrs rawIxon remap

private def attachMinimalRoleBinding (alignedIxon : Ixon.Env) (declName : String) :
    Except String Ixon.Env :=
  if alignedIxon.roleBinding.isSome then
    .ok alignedIxon
  else
    let targetExtra : List _root_.Address :=
      match hexAddr? declName with
      | some a => [toRootAddr a]
      | none =>
        match alignedIxon.getAddr? (parseDeclName declName) with
        | some a => [a]
        | none => []
    loadMinimalSupportEnv alignedIxon [] targetExtra

private def finishCompileStringToIxe
    (sourceAddr : IxCC.Ixon.Address) (stx : Ix.Frontend.Stx)
    (declName : String) (opts : CompileOptions) :
    Except String FrontendIxeResult := do
  let syntaxAddr := hashSyntaxAddr stx
  let (initElabEnv, preludePair?) ← resolvePreludeEnv opts.prelude
  let elabEnv ← Ix.Frontend.Elab.elabModuleSyntax stx initElabEnv false
  let rawIxon ← compileElabToRawIxon opts.useCertifiedIxon initElabEnv elabEnv declName
    preludePair?.isSome
  let alignedIxon ← alignIfPrelude initElabEnv elabEnv rawIxon preludePair?
  let boundIxon ← attachMinimalRoleBinding alignedIxon declName
  let ixeBytes ← Ixon.serEnv boundIxon
  let decodedEnv ←
    (IxCC.Ixon.V3.decodeAnonymousEnv ixeBytes
      opts.frontOpts.maxIxeBytes opts.frontOpts.maxIxeEntries opts.frontOpts.maxObjectBytes).mapError
      fun e => s!"compileStringToIxe: decodeAnonymousEnv failed: {e}"
  let targetAddr ← resolveTargetAddr boundIxon decodedEnv declName
  Except.ok {
    sourceAddr
    syntaxAddr
    stx
    elabEnv
    rawIxon
    boundIxon
    ixeBytes
    envRoot := decodedEnv.root
    targetName := declName
    targetAddr
  }

/-- Compile a `.ix` smart-contract source string and target declaration name (or 64-hex
address) into a canonical, role-bound `.ixe` artifact.

Always elaborates with `seedPrelude := false` so `seedCorePrimAxioms` never injects
non-standard axioms; when `opts.prelude = .certifiedNatBool` (the default), untouched
core prelude references are aligned to their committed `defaultTableSupport` addresses. -/
def compileStringToIxe (src : String) (declName : String) (opts : CompileOptions := {}) :
    Except String FrontendIxeResult := do
  let sourceAddr := blake3Addr src.toUTF8
  let (stx, _) ← Ix.Frontend.parseSource src opts.fileName opts.initParserEnv
  finishCompileStringToIxe sourceAddr stx declName opts

private theorem finishCompileStringToIxe_sourceAddr
    {sourceAddr : IxCC.Ixon.Address} {stx : Ix.Frontend.Stx}
    {declName : String} {opts : CompileOptions} {r : FrontendIxeResult}
    (h : finishCompileStringToIxe sourceAddr stx declName opts = .ok r) :
    r.sourceAddr = sourceAddr ∧ r.syntaxAddr = hashSyntaxAddr stx ∧ r.stx = stx := by
  unfold finishCompileStringToIxe at h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `compileStringToIxe` binds `r.sourceAddr` to the pure-Lean BLAKE3 digest of `src.toUTF8`. -/
theorem compileStringToIxe_sourceAddr
    {src declName : String} {opts : CompileOptions} {r : FrontendIxeResult}
    (h : compileStringToIxe src declName opts = .ok r) :
    r.sourceAddr = IxCC.Ixon.Address.blake3Pure src.toUTF8 := by
  unfold compileStringToIxe at h
  obtain ⟨⟨stx, _⟩, _, h⟩ := except_bind_eq_ok h
  exact (finishCompileStringToIxe_sourceAddr h).1

/-- `compileStringToIxe` binds `r.syntaxAddr` to the pure-Lean BLAKE3 digest of `r.stx`. -/
theorem compileStringToIxe_syntaxAddr
    {src declName : String} {opts : CompileOptions} {r : FrontendIxeResult}
    (h : compileStringToIxe src declName opts = .ok r) :
    r.syntaxAddr = hashSyntaxAddr r.stx := by
  unfold compileStringToIxe at h
  obtain ⟨⟨stx, _⟩, _, h⟩ := except_bind_eq_ok h
  obtain ⟨_, hSyn, hStx⟩ := finishCompileStringToIxe_sourceAddr h
  rw [hStx]
  exact hSyn

/-! ## Role-Bound `.ixe` → Kernel-Admitted Grounded `FrontFir` -/

/-- Certified front-end compilation witness carrying both the `Driver.Front` artifact and
every discharged kernel admission, faithful reading, canonical relevance, `Recheck.runFir`,
and `GroundCompose.groundShapeCheckFir` proof term. -/
structure GroundedFrontResult (ixeBytes : ByteArray) (opts : CompileOptions) where
  front : IxCC.AiurBackend.Driver.Front
  targetAddr : IxCC.Ixon.Address
  rootCid : IxCC.Src.CId
  srcShapeCert : IxCC.SrcShape.Cert
  correctAbi : IxCC.Correct.Abi
  hDecode : IxCC.Ixon.V3.decodeAnonymousEnv ixeBytes
    opts.frontOpts.maxIxeBytes opts.frontOpts.maxIxeEntries opts.frontOpts.maxObjectBytes =
    .ok front.input.env
  hAccept : IxCC.Src.KernelFront.accept front.input.env opts.kernelLimits =
    .ok front.input.kernel.acc
  hModeCheck : IxCC.Src.KernelFront.defaultModeCheck front.input.kernel.acc = .ok ()
  hReading : IxCC.Src.KernelFront.Reading.build front.input.kernel.acc front.input.program =
    .ok front.input.kernel.rd
  hCanonRel : IxCC.Recheck.checkCanonicalRelevance front.cfg front.input
    front.cert.table front.cert.relevance = true
  hRunFir : IxCC.Recheck.runFir front.cfg front.input.program front.cert =
    .ok front.levels
  hGroundShape : IxCC.AiurBackend.GroundCompose.groundShapeCheckFir
    front.input.kernel front.levels front.cert srcShapeCert targetAddr = .ok correctAbi
  hRootHead : front.levels.src.roots.head? = some (targetAddr, rootCid)

/-- Any successful `groundShapeCheckFir` establishes that root `0` of `f.src` is `target`. -/
theorem groundShapeCheckFir_rootHead
    {k : IxCC.Src.KernelFront.Kernel} {f : IxCC.Recheck.FrontFir}
    {c : IxCC.Recheck.Cert} {sc : IxCC.SrcShape.Cert}
    {target : IxCC.Ixon.Address} {abi : IxCC.Correct.Abi}
    (h : IxCC.AiurBackend.GroundCompose.groundShapeCheckFir k f c sc target = .ok abi) :
    ∃ root : IxCC.Src.CId, f.src.roots.head? = some (target, root) := by
  unfold IxCC.AiurBackend.GroundCompose.groundShapeCheckFir at h
  cases hg : IxCC.AiurBackend.GroundCompose.groundCheckFir k f c target with
  | error e => rw [hg] at h; cases h
  | ok abi' =>
    obtain ⟨root, _, hroot, _, _, _, _, _⟩ :=
      IxCC.AiurBackend.GroundCompose.groundCheck_spec hg
    exact ⟨root, hroot⟩

private def finishGroundedFront {ixeBytes : ByteArray} {opts : CompileOptions}
    (targetAddr : IxCC.Ixon.Address) (front : IxCC.AiurBackend.Driver.Front)
    (hDecode : IxCC.Ixon.V3.decodeAnonymousEnv ixeBytes
      opts.frontOpts.maxIxeBytes opts.frontOpts.maxIxeEntries opts.frontOpts.maxObjectBytes =
      .ok front.input.env)
    (hAccept : IxCC.Src.KernelFront.accept front.input.env opts.kernelLimits =
      .ok front.input.kernel.acc)
    (hModeCheck : IxCC.Src.KernelFront.defaultModeCheck front.input.kernel.acc = .ok ())
    (hReading : IxCC.Src.KernelFront.Reading.build front.input.kernel.acc front.input.program =
      .ok front.input.kernel.rd)
    (hCanonRel : IxCC.Recheck.checkCanonicalRelevance front.cfg front.input
      front.cert.table front.cert.relevance = true)
    (hRunFir : IxCC.Recheck.runFir front.cfg front.input.program front.cert =
      .ok front.levels) :
    Except String (GroundedFrontResult ixeBytes opts) :=
  match hHead : front.levels.src.roots.head? with
  | none => .error "ixeToGroundedFront: compiled FrontFir has no root"
  | some (headAddr, rootCid) =>
    let srcShapeCert := IxCC.SrcShape.Produce.produce front.levels.src rootCid
    match hGround : IxCC.AiurBackend.GroundCompose.groundShapeCheckFir
        front.input.kernel front.levels front.cert srcShapeCert targetAddr with
    | .error e => .error s!"ixeToGroundedFront: groundShapeCheckFir failed: {e}"
    | .ok correctAbi =>
      have hRootHead : front.levels.src.roots.head? = some (targetAddr, rootCid) := by
        obtain ⟨root', hroot'⟩ := groundShapeCheckFir_rootHead hGround
        have hEq := Option.some.inj (hHead.symm.trans hroot')
        have hAddrEq : headAddr = targetAddr := (Prod.mk.inj hEq).1
        rw [hHead, hAddrEq]
      .ok {
        front, targetAddr, rootCid, srcShapeCert, correctAbi
        hDecode, hAccept, hModeCheck, hReading, hCanonRel, hRunFir
        hGroundShape := hGround
        hRootHead
      }

/-- Compile and kernel-ground a role-bound `.ixe` artifact at `targetAddr` into a
`GroundedFrontResult`, discharging `decodeAnonymousEnv`, `KernelFront.accept`,
`defaultModeCheck`, `Reading.build`, `checkCanonicalRelevance`, `Recheck.runFir`,
`groundShapeCheckFir`, and root-head identity in one pass. -/
def ixeToGroundedFront (ixeBytes : ByteArray) (targetAddr : IxCC.Ixon.Address)
    (opts : CompileOptions := {}) : Except String (GroundedFrontResult ixeBytes opts) :=
  let effSched := Blake3Prelude.effectiveSchedule opts
  let noInline :=
    (IxCC.AiurBackend.Driver.intrinsicAddresses effSched ++
      IxCC.AiurBackend.Driver.noInlineAddresses effSched).eraseDups
  let roots := [toString targetAddr]
  if opts.groundedFront then
    match hFront : IxCC.AiurBackend.Driver.frontAutoGrounded
        ixeBytes roots opts.kernelLimits noInline opts.frontOpts with
    | .error e => .error s!"ixeToGroundedFront (grounded): {e}"
    | .ok front =>
      have hSpec := IxCC.AiurBackend.Driver.frontAutoGrounded_spec hFront
      finishGroundedFront targetAddr front
        hSpec.1 hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.1
        hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.1
  else
    match hFront : IxCC.AiurBackend.Driver.frontAutoCertified
        ixeBytes roots opts.kernelLimits noInline opts.frontOpts with
    | .error e => .error s!"ixeToGroundedFront (certified): {e}"
    | .ok front =>
      have hSpec := IxCC.AiurBackend.Driver.frontAutoCertified_spec hFront
      finishGroundedFront targetAddr front
        hSpec.1 hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.1
        hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2

/-! ## Soundness & Model-Existence Corollaries -/

/-- Every `GroundedFrontResult` guarantees strong model existence in every set theory
`(V : Type w) [Ix.Kernel.SetTheory V]` together with a `GroundedFrontWitness`. -/
theorem groundedFrontResult_hasStrongModel.{w}
    (V : Type w) [Ix.Kernel.SetTheory V]
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (g : GroundedFrontResult ixeBytes opts) :
    Nonempty (Ix.Kernel.Cached.StrongModel V g.front.input.kernel.acc.env) ∧
    IxCC.AiurBackend.GroundCompose.GroundedFrontWitness.{w}
      g.front.input.env opts.kernelLimits g.front.cfg g.front.input g.front.cert g.front.levels :=
  ⟨IxCC.AiurBackend.GroundCompose.acceptedEnv_strongModel V g.front.input.kernel.acc,
   IxCC.AiurBackend.GroundCompose.groundedFrontWitness_of_checks.{w}
     g.hAccept g.hReading g.hCanonRel g.hRunFir⟩

/-- Concrete `Ix.Kernel.VSet.{u}` strong-model specialization of
`groundedFrontResult_hasStrongModel` under `Ix.Kernel.VSet.OmegaUniverses.{u}`
(zero abstract `SetTheory` parameter). -/
theorem groundedFrontResult_hasStrongModel_VSet.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ixeBytes : ByteArray} {opts : CompileOptions}
    (g : GroundedFrontResult ixeBytes opts) :
    Nonempty (@Ix.Kernel.Cached.StrongModel .anon Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) g.front.input.kernel.acc.env) ∧
    IxCC.AiurBackend.GroundCompose.GroundedFrontWitness.{u + 1}
      g.front.input.env opts.kernelLimits g.front.cfg g.front.input g.front.cert g.front.levels :=
  ⟨IxCC.AiurBackend.GroundCompose.acceptedEnv_strongModel_VSet hΩ g.front.input.kernel.acc,
   IxCC.AiurBackend.GroundCompose.groundedFrontWitness_of_checks.{u + 1}
     g.hAccept g.hReading g.hCanonRel g.hRunFir⟩

/-! ## Axiom Audit -/

/-- info: 'IxCC.AiurBackend.SmartContract.toRootAddr_hashSyntaxAddr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toRootAddr_hashSyntaxAddr

/-- info: 'IxCC.AiurBackend.SmartContract.compileStringToIxe_sourceAddr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileStringToIxe_sourceAddr

/-- info: 'IxCC.AiurBackend.SmartContract.compileStringToIxe_syntaxAddr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileStringToIxe_syntaxAddr

/-- info: 'IxCC.AiurBackend.SmartContract.groundShapeCheckFir_rootHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groundShapeCheckFir_rootHead

/-- info: 'IxCC.AiurBackend.SmartContract.groundedFrontResult_hasStrongModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groundedFrontResult_hasStrongModel

/-- info: 'IxCC.AiurBackend.SmartContract.groundedFrontResult_hasStrongModel_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groundedFrontResult_hasStrongModel_VSet

end IxCC.AiurBackend.SmartContract

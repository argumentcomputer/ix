import Ix.Ixon
import Ix.Address.Pure
import IxCK.Kernel.Admission
import IxCK.Kernel.Cached.Installed
import IxCK.Kernel.Ingress.Records
import IxCK.Kernel.RoleEquations

/-! # Executable role-table admission check (`Ix.Cert.TableAdmissionCore`)

The executable half of `Ix.Cert.TableAdmission`: `check`, `candidate`, and all
runtime helpers installed by `Ix.Cli.TableAdmissionKernel`. This module imports
no `IxCK` model or verification proof modules, so `ix` compiles and links only
runtime code while `Ix.Cert.TableAdmission` imports this module, proves the
small `*Core` runtime helpers definitionally equal (`rfl`) to `Ix.Cert.*` /
`IxVM.Refinement.*` without altering any pinned closure manifest, and proves
`tableAdmitted_of_check` over these exact same definitions in the
`Ix.Cert.TableAdmission` namespace. -/

namespace Ix.Cert.TableAdmission

open Ix.Kernel
open Ix.Kernel.Admission (Binding Limits Records)

/-! ## Runtime helpers (proved `rfl`-equal to `Ix.Cert.*` / `IxVM.Refinement.*` in `Ix.Cert.TableAdmission`) -/

/-- The record stored at `a`, decoded (`Ix.Cert.recordAt`). -/
def recordAtCore (ixe : Ixon.Env) (a : Address) : Option Ixon.Constant :=
  (ixe.consts.get? a).bind (·.get?)

/-- The record that a reference to `c` at `a` resolves to (`Ix.Cert.ownerOf`). -/
def ownerOfCore (a : Address) (c : Ixon.Constant) : Address :=
  match c.info with
  | .dPrj p => p.block
  | .iPrj p => p.block
  | .rPrj p => p.block
  | .cPrj p => p.block
  | _ => a

/-- The roles among the keys `ks` (`Ix.Cert.keyRoles`). -/
def keyRolesCore {md : Ix.Kernel.Mode} (ks : List (Ix.Kernel.Key md)) : List Ix.Kernel.Role :=
  ks.filterMap fun
    | .role r => some r
    | _ => none

/-- The certificate ground roles of `r` (`Ix.Cert.groundRoles`). -/
def groundRolesCore (r : Ix.Kernel.Role) : List Ix.Kernel.Role :=
  let k : Ix.Kernel.Key .anon := Ix.Kernel.roleKey r
  if Ix.Kernel.natOpNames.contains k || Ix.Kernel.natDivModNames.contains k then
    keyRolesCore (Ix.Kernel.natOpDeps k)
  else []

/-- The roles a record's literals are checked against (`Ix.Cert.literalRoles`). -/
def literalRolesCore (c : Ixon.Constant) : List Ix.Kernel.Role :=
  let kinds := Ix.Kernel.Reader.literalKinds c
  keyRolesCore (if kinds.2 then (Ix.Kernel.Reader.strLitSupportNames : List (Ix.Kernel.Key .anon))
    else if kinds.1 then Ix.Kernel.Reader.natLitSupportNames else [])

/-- The artifact's stored records, decoded (`Ix.Cert.storedRecords`). -/
def storedRecordsCore (ixe : Ixon.Env) : Array (Address × Ixon.Constant) :=
  ixe.consts.toArray.filterMap fun (a, lc) => lc.get?.map (a, ·)

/-- The artifact's recursor index (`Ix.Cert.artifactRecIndex`). -/
def artifactRecIndexCore (ixe : Ixon.Env) : Ix.Kernel.Reader.RecIndex :=
  Ix.Kernel.Reader.buildIndex (recordAtCore ixe) (storedRecordsCore ixe)

/-- The records at `order`, each with its stored bytes (`Ix.Cert.recordsOf`). -/
def recordsOfCore (ixe : Ixon.Env) (order : List Address) : Records :=
  order.filterMap fun a => (ixe.consts.get? a).map fun lc => (a, lc.rawBytes)

/-- The blobs referenced by records at `order` (`Ix.Cert.blobsOf`). -/
def blobsOfCore (ixe : Ixon.Env) (order : List Address) : Ix.Kernel.Ingress.Blobs :=
  let used : Std.HashSet Address := order.foldl (init := {}) fun s a =>
    match recordAtCore ixe a with
    | some c => c.refs.foldl (·.insert ·) s
    | none => s
  ixe.blobs.toList.filter fun b => used.contains b.1

/-- Reducibility hint conversion (`Ix.Cert.hintOf`). -/
def hintOfCore : Lean.ReducibilityHints → Ix.Kernel.ReducibilityHint
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

/-- Non-auxiliary theorem declaration as `.opaque`-hinted definition (`IxVM.Refinement.thmToOpaqueDefn`). -/
def thmToOpaqueDefnCore {md : Ix.Kernel.Mode} :
    Ix.Kernel.Declaration md → Ix.Kernel.Declaration md
  | .thmDecl cv value =>
    match cv.name with
    | .aux _ _ => .thmDecl cv value
    | _ => .defnDecl cv value .opaque
  | d => d

/-- Lean's compiler-trust roles (`IxVM.Refinement.compilerTrust`). -/
def compilerTrustCore : Ix.Kernel.Role → Bool
  | .trustCompiler | .reduceBool | .reduceNat | .ofReduceBool | .ofReduceNat => true
  | _ => false

/-- An anchor role's specification as a pin (`IxVM.Refinement.anchorPin?`). -/
def anchorPinCore? : Ix.Kernel.Key .anon → Option (Ix.Kernel.ConstantVal .anon)
  | .role r =>
    match (Ix.Kernel.Role.spec (md := .anon)) r with
    | .anchor n ty => some { name := .role r, levelParams := List.range n, type := ty }
    | _ => none
  | _ => none

/-- The constants a declaration declares (`IxVM.Refinement.declaredVals`). -/
def declaredValsCore : Ix.Kernel.Declaration .anon → List (Ix.Kernel.ConstantVal .anon)
  | .axiomDecl cv | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .quotDecl _ cv => [cv]
  | .indDecl block _ => block.map (·.toConstantVal)
  | .basisDecl _ => []

/-- The string-literal support roles (`IxVM.Refinement.strLitSupportRoles`). -/
def strLitSupportRolesCore : List Ix.Kernel.Role :=
  [.nat, .natZero, .natSucc, .string, .stringOfList, .list, .listNil, .listCons, .char, .charOfNat]

/-! ## Sets of addresses -/

/-- The set of a list's addresses. -/
def setOf (l : List Address) : Std.HashSet Address :=
  l.foldl (fun s a => s.insert a) ∅

/-! ## The seeds -/

/-- The theorem an evidence entry names, if any. -/
def proofOf? : Evidence Address → Option Address
  | .proof a => some a
  | .defeq => none

/-- **A role table's seeds, listed** (`BindingSeeds`): the constants it binds, but
for the compiler-trust roles, and the theorems its evidence names. -/
def seedList (t : RoleTable) : List Address :=
  ((Role.all.filter fun r => !compilerTrustCore r).filterMap t.addressOf?) ++
    t.evidence.toList.flatMap fun e => e.2.toList.filterMap proofOf?

/-! ## The closure's edges, listed -/

/-- The records a `RecordEdge` leads to from `a`: its block, if `a` is a
projection, and the stored records of its reference table. -/
def recordTargets (E : Ixon.Env) (a : Address) : List Address :=
  match recordAtCore E a with
  | some c =>
    (if ownerOfCore a c = a then [] else [ownerOfCore a c]) ++
      c.refs.toList.filter fun b => E.consts.contains b
  | none => []

/-- `p` is `a`, or a projection of the block at `a`. -/
def ownedBy (E : Ixon.Env) (p a : Address) : Bool :=
  decide (p = a) ||
    match recordAtCore E p with
    | some c => decide (ownerOfCore p c = a)
    | none => false

/-- The certificate ground of the table's `Nat` operations: each role a bound
operation's install reads (`groundRoles`), with the operation's address. -/
def groundPairs (t : RoleTable) : List (Role × Address) :=
  Role.all.flatMap fun r =>
    match t.addressOf? r with
    | some p => (groundRolesCore r).map (·, p)
    | none => []

/-- The roles in the certificate ground of an operation whose record is `a` or
projects from `a`. -/
def groundRolesAt (t : RoleTable) (E : Ixon.Env) (a : Address) : List Role :=
  (groundPairs t).filterMap fun sp => if ownedBy E sp.2 a = true then some sp.1 else none

/-- The roles a record's literals are checked against (`literalRoles`). -/
def litRoles (E : Ixon.Env) (a : Address) : List Role :=
  match recordAtCore E a with
  | some c => literalRolesCore c
  | none => []

/-- The record of the role `s`, if it is stored and the target of a
`GroundEdgeAt` from a record whose ground roles are `gr` and literal roles
`lits`. -/
def groundTarget? (t : RoleTable) (E : Ixon.Env) (lits gr : List Role) (s : Role) :
    Option Address :=
  match t.addressOf? s with
  | some b => if E.consts.contains b = true ∧ (s ∈ gr ∨ s ∈ lits) then some b else none
  | none => none

/-- The records a `GroundEdgeAt` leads to from `a`. -/
def groundTargets (t : RoleTable) (E : Ixon.Env) (a : Address) : List Address :=
  let lits := litRoles E a
  let gr := groundRolesAt t E a
  Role.all.filterMap (groundTarget? t E lits gr)

/-- The records a `RecursorEdge` leads to from `a`: the stored recursor records of
the block at `a`, in the recursor index `idx`. -/
def recursorTargets (idx : Reader.RecIndex) (E : Ixon.Env) (a : Address) : List Address :=
  match idx.blocks[a]? with
  | some shape =>
    (shape.recs.toList.map (·.block)).filter fun b => E.consts.contains b && decide (b ≠ a)
  | none => []

/-- **The edges from `a`, listed**, with `idx` the recursor index of `E`. -/
def targets (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex) (a : Address) :
    List Address :=
  recordTargets E a ++ groundTargets t E a ++ recursorTargets idx E a

/-! ## Checking a candidate order -/

/-- The records the references of the record at `a` resolve to (`RecordRef`'s
targets, and possibly `a`). -/
def refOwners (E : Ixon.Env) (a : Address) : List Address :=
  match recordAtCore E a with
  | some c => c.refs.toList.filterMap fun r => (recordAtCore E r).map (ownerOfCore r)
  | none => []

/-- One step of `orderedCheck`, from the end of the order: `a` is new, and none of
the records it references comes later. -/
def orderedStep (E : Ixon.Env) (acc : Option (Std.HashSet Address)) (a : Address) :
    Option (Std.HashSet Address) :=
  match acc with
  | none => none
  | some s =>
    if s.contains a = true ∨ (refOwners E a).any s.contains = true then none
    else some (s.insert a)

/-- **The order lists each record once, none before a record it references.** -/
def orderedCheck (E : Ixon.Env) (order : List Address) : Bool :=
  (order.reverse.foldl (orderedStep E) (some ∅)).isSome

/-- **The order is closed**: every stored seed is listed, and every edge from a
listed record lands in the list. -/
def closedCheck (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex)
    (seeds order : List Address) : Bool :=
  let listed := setOf order
  (seeds.all fun a => !E.consts.contains a || listed.contains a) &&
    order.all fun a => (targets t E idx a).all listed.contains

/-- One step of `reachCheck`: the entry is a stored seed (no parent), or the target
of an edge from its parent, an earlier entry. -/
def reachStep (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex) (seeds : List Address)
    (acc : Option (Std.HashSet Address)) (p : Address × Option Address) :
    Option (Std.HashSet Address) :=
  match acc with
  | none => none
  | some s =>
    match p.2 with
    | none =>
      if seeds.contains p.1 = true ∧ E.consts.contains p.1 = true then some (s.insert p.1)
      else none
    | some a =>
      if s.contains a = true ∧ (targets t E idx a).contains p.1 = true then some (s.insert p.1)
      else none

/-- **Every listed record is reached**, along the search's list `wit`. -/
def reachCheck (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex) (seeds : List Address)
    (wit : List (Address × Option Address)) (order : List Address) : Bool :=
  (wit.foldl (reachStep t E idx seeds) (some ∅)).any fun s => order.all s.contains

/-! ## Checking the declarations -/

/-- The fuel the pure checker runs at here: the standard one. -/
def pureFuel : Nat := checkFuel

/-- A theorem declaration's statement is a proposition, by the pure checker at
`pureFuel` in the installed environment `envA` (`TheoremsInProp`). -/
def thmInProp (envA : Env .anon) : Declaration .anon → Bool
  | .thmDecl cv _ =>
    match (fueledOps .verified pureFuel).annotate envA 0 cv.type with
    | .ok tA =>
      match (fueledOps .verified pureFuel).inferType envA 0 tA with
      | .ok stype =>
        match (fueledOps .verified pureFuel).ensureSort envA 0 stype with
        | .ok u => u.isZero
        | .error _ => false
      | .error _ => false
    | .error _ => false
  | _ => true

/-- A declared constant at an anchor role has its specification's type. -/
def anchorTyped (cv : Ix.Kernel.ConstantVal .anon) : Bool :=
  match anchorPinCore? cv.name with
  | some pin => cv.matchesPin pin
  | none => true

/-- No declaration mismatches an install-checked anchor, and every declared anchor
has its specification's type. -/
def anchorsOk (ds : List (Declaration .anon)) : Bool :=
  ds.all fun d => d.anchorMismatch?.isNone && (declaredValsCore d).all anchorTyped

/-- Whether a computation succeeded. -/
def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Every role the table `t` binds that is specified by equations passes
`eqnsCheck` at `pureFuel` in the installed environment, under the evidence `ev`. -/
def eqnsOk (t : RoleTable) (envA : Env .anon) (ev : Evidences .anon) : Bool :=
  Role.all.all fun r => (t.addressOf? r).isNone || decide ((r.spec (md := .anon)).kind ≠ .eqns) ||
    isOk (eqnsCheck (fueledOps .verified pureFuel) envA r ev)

/-- **What the fold does not check on its own**, decided: theorems' statements are
propositions, no user axiom is declared, and the role specifications hold. -/
def declsOk (t : RoleTable) (envA : Env .anon) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) : Bool :=
  ds.all (thmInProp envA) && (userAxiomsOfDecls ds).isEmpty && anchorsOk ds && eqnsOk t envA ev

/-- The coverage limits of the reading (input bounds only). -/
def admissionLimits : Limits :=
  { maxRecords := 1 <<< 22, maxBlobs := 1 <<< 22, maxTotalBytes := 1 <<< 34,
    maxRecordBytes := 1 <<< 28, maxRecordUnivNodes := 1 <<< 26 }

/-- The map `hintsOf` reads (each definition block member's projection record). -/
def hintsProjAt (ixe : Ixon.Env) : Std.HashMap (ConstRef Address) Address :=
  ixe.consts.fold (init := {}) fun m a lc =>
    match lc.get? with
    | some c =>
      match c.info with
      | .dPrj p => m.insert (.member p.block p.idx.toNat) a
      | _ => m
    | none => m

/-- `hintsOf`'s lookup at a map passed in. `hintsOf ixe` is compiled at its full arity, so
its partial application rebuilds the map, decoding every record of `ixe`, at every lookup;
the check builds the map once (`hintsProjAt`) and reads through it. -/
def hintsAt (projAt : Std.HashMap (ConstRef Address) Address) (ixe : Ixon.Env)
    (r : ConstRef Address) : Option ReducibilityHint :=
  hintOfCore <$> ixe.anonHints.get? ((projAt.get? r).getD r.block)

/-- The three stages of `preparedOk`, abstracted over the computations: the
prelude, the reading, the fold, then `fin` on the fold's environment. -/
def preparedOkWith {P Ev Ds En ε₁ ε₂ ε₃ : Type} (pref : Except ε₁ P)
    (prep : P → Except ε₂ (Ev × Ds)) (ck : Ev → Ds → Except ε₃ En) (fin : En → Ev → Ds → Bool) :
    Bool :=
  match pref with
  | .error _ => false
  | .ok pre =>
    match prep pre with
    | .error _ => false
    | .ok (ev, ds) =>
      match ck ev ds with
      | .error _ => false
      | .ok envA => fin envA ev ds

/-- Check the strict admission's batch limits, depth-bounded canonical decoding,
and universe-parameter bound (`Admission.admitLevels`) on `order` before
`Admission.prepareWith` runs the reader. -/
def levelsOk (E : Ixon.Env) (order : List Address) : Bool :=
  let recs := recordsOfCore E order
  match Admission.preflight admissionLimits recs (blobsOfCore E order) with
  | .error _ => false
  | .ok () =>
    match Admission.decodeWithin admissionLimits recs with
    | .error _ => false
    | .ok constants => (Admission.admitLevels constants).isOk

/-- **The reading and the fold accept the records of `order`** under the admitted
table `t` (of the binding `b`), behind its committed prelude, and the installed
environment meets `declsOk`. Checks `levelsOk` (`Admission.admitLevels`) before
`Admission.prepareWith` so records with oversized universe-parameter counts are
refused before the reader allocates level-parameter lists. The
artifact's hints are read through a map built once (`hintsAt`, equal to
`hintsOf`). -/
def preparedOk (b : Binding) (E : Ixon.Env) (t : RoleTable) (order : List Address) : Bool :=
  levelsOk E order &&
    (let projAt := hintsProjAt E
     preparedOkWith (Reader.preludeFor t : Except String (Reader.Prelude .anon))
       (fun pre => Admission.prepareWith Address.admissionHash b pre admissionLimits
         (recordsOfCore E order) (blobsOfCore E order) (hintsAt projAt E))
       (fun ev ds => Cached.checkDecls .verified ev (ds.map thmToOpaqueDefnCore))
       (fun envA ev ds => declsOk t envA ev ds.toList))

/-! ## The check -/

/-- `LiteralSupportBound`, decided. -/
def literalSupportOk (t : RoleTable) : Bool :=
  !(t.addressOf? .string).isSome ||
    strLitSupportRolesCore.all fun r => (t.addressOf? r).isSome

/-- **The admission of `b`, as the table `t`, over the records of `E`, with the
candidate search list `wit` and order `order`**: a table binding `String` binds its literal
support (`literalSupportOk`), the seeds are stored, the order
checks (`orderedCheck`, `closedCheck`, `reachCheck`), and the reading and the
fold accept it (`preparedOk`). `idx` is `E`'s recursor index (`artifactRecIndex`),
passed so that it is computed once. -/
def checkAt (b : Binding) (E : Ixon.Env) (t : RoleTable) (idx : Reader.RecIndex)
    (wit : List (Address × Option Address)) (order : List Address) : Bool :=
  let seeds := seedList t
  literalSupportOk t && seeds.all E.consts.contains && orderedCheck E order &&
    closedCheck t E idx seeds order &&
    reachCheck t E idx seeds wit order && preparedOk b E t order

/-! ## A candidate order (not trusted: `checkAt` verifies it) -/

/-- The search's step at the record `a`: every target of an edge from `a` not yet
seen joins the list, with `a` as its parent. -/
def discoverStep (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex)
    (st : Array (Address × Option Address) × Std.HashSet Address) (a : Address) :
    Array (Address × Option Address) × Std.HashSet Address :=
  (targets t E idx a).foldl (fun st b =>
    if st.2.contains b then st else (st.1.push (b, some a), st.2.insert b)) st

/-- The search from position `i` of its list. Every entry is a stored record, so
`E.consts.size + 1` steps suffice. -/
def discoverLoop (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex) :
    Nat → Nat → Array (Address × Option Address) × Std.HashSet Address →
      Array (Address × Option Address)
  | 0, _, st => st.1
  | fuel + 1, i, st =>
    if h : i < st.1.size then discoverLoop t E idx fuel (i + 1) (discoverStep t E idx st st.1[i].1)
    else st.1

/-- The search's list: the stored seeds, then every record reached, each with the
record it was reached from. -/
def discover (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex) (seeds : List Address) :
    Array (Address × Option Address) :=
  let init := seeds.foldl (fun (st : Array (Address × Option Address) × Std.HashSet Address) a =>
    if st.2.contains a || !E.consts.contains a then st else (st.1.push (a, none), st.2.insert a))
    (#[], ∅)
  discoverLoop t E idx (E.consts.size + 1) 0 init

/-- Depth-first postorder from `a` over the records it references, among `nodes`;
an inductive block's recursor records follow it. -/
def visit (E : Ixon.Env) (idx : Reader.RecIndex) (nodes : Std.HashSet Address) :
    Nat → Address → Std.HashSet Address × Array Address → Std.HashSet Address × Array Address
  | 0, _, st => st
  | fuel + 1, a, st =>
    if st.1.contains a || !nodes.contains a then st
    else
      let st := (refOwners E a).foldl (fun st b => visit E idx nodes fuel b st) (st.1.insert a, st.2)
      let st := (st.1, st.2.push a)
      (recursorTargets idx E a).foldl (fun st r => visit E idx nodes fuel r st) st

/-- The records `nodes`, no record before one it references (for an acyclic
reference graph). -/
def topo (E : Ixon.Env) (idx : Reader.RecIndex) (nodes : List Address) : Array Address :=
  let set := setOf nodes
  (nodes.foldl (fun st a => visit E idx set (nodes.length + 1) a st) (∅, #[])).2

/-- **The candidate**: the search's list and an order of the records it reached. -/
def candidate (t : RoleTable) (E : Ixon.Env) (idx : Reader.RecIndex) :
    List (Address × Option Address) × List Address :=
  let wit := (discover t E idx (seedList t)).toList
  (wit, (topo E idx (wit.map (·.1))).toList)

/-- Every pinned role (`Role.pinnedToReference`) bound by `t` agrees with the
committed default role table (`Admission.admitPinnedRoles .committed`). -/
def pinnedRolesOk (t : RoleTable) : Bool :=
  (Admission.admitPinnedRoles .committed t).isOk

/-- Every uncached constant in `E` nests within `admissionLimits.maxDepth`
(`Ix.Kernel.Admission.Depth.within`) before any eager constant decoding runs. -/
def depthsOk (E : Ixon.Env) : Bool :=
  E.consts.fold (init := true) fun ok _ lc =>
    ok && lc.withinDepth admissionLimits.maxDepth

/-- **The kernel's admission of the role table `b` over the records of `E`**,
decided: `b` admits, binds literal support and pinned roles compatibly with the
committed default table, every record in `E` nests within `admissionLimits.maxDepth`,
and the strict fold accepts, behind the committed prelude, the closure in `E` of the
constants the table binds (but for the compiler-trust roles) and of the theorems its
evidence names, with the role specifications (`BindingSpecs`). `true` establishes
`TableAdmitted` for every view holding `E` (`tableAdmitted_of_check`). The records
must be in `E`, recursor records included. -/
def check (b : Binding) (E : Ixon.Env) : Bool :=
  match Admission.admitBinding Address.admissionHash b with
  | .error _ => false
  | .ok t =>
    if !literalSupportOk t || !pinnedRolesOk t || !depthsOk E then false
    else
      let idx := artifactRecIndexCore E
      let c := candidate t E idx
      checkAt b E t idx c.1 c.2

end Ix.Cert.TableAdmission

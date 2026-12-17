import Lean
import Ix.Ixon
import Ix.KernelCheck.Step
import Ix.SemanticContract
import IxCK.Kernel.Ixon.Prelude
import IxCK.Kernel.Inductives.Gate

/-!
# Gate G over a compiled `.ixe`, report-only

Runs every check of gate G (`IxCK/Kernel/Inductives/Gate/`) over every inductive block of a
compiled Ixon environment, on the terms and records IxCK's reader produces from the stored
bytes, and reports each verdict that is not `ok`. Lean accepted every block of an artifact the
compiler emitted, so each such verdict is a bug in the gate or a difference between what Lean
checked and what the compiler stored.

The checks that need reduction or inference get those facts from Lean's own environment of
the same modules, by name (the artifact's names): index counts, the first type's result
level, the first constructor's field sorts, the `whnf` telescopes of the auxiliary-rewritten
constructors (G4), the auxiliary types' index counts. They stand in for the installer, which
computes them with IxCK's reduction. G4 and G6 compare with Lean's recursors, translated to
IxCK terms through the artifact's names. The member-freeness scan is not run: its inputs are
the installer's walked normal forms.

Usage: `gate-ixe <file.ixe> <module>... [--path <dir>]...`, the modules and search path of
the Lean environment the artifact was compiled from. Output: one line per verdict that is
not `ok`, then counts per check and per block class, and each check's total time.

Decoding goes through the Rust library (`Ixon.rsDeEnv`), so the driver is a compiled
executable linked against `ix_rs`. The repository's `lakefile.lean` declares no target for
it; build it with this stanza added locally:

```
lean_exe «gate-ixe» where
  root := `Tests.Ix.Kernel.InductiveGateIxe
  supportInterpreter := true
  moreLinkObjs := #[ix_rs]
```

then `lake build gate-ixe` and run `.lake/build/bin/gate-ixe`.

A block's class: `single` or `mutual` without auxiliary types; `nested` when Lean's auxiliary
types are all occurrences in the members' own constructors; `nested-in-nested` when Lean's
walk finds more in the copied container constructors; each split by member count.
-/

namespace GateIxe

open Lean Meta
open Ix.Kernel.Inductives.Gate
open Ix.Kernel.Reader
open Ix.Kernel (ConstRef)

abbrev KE := Ix.Kernel.Expr .anon
abbrev KK := Ix.Kernel.Key .anon

/-! ## Reading a block -/

/-- An inductive block as stored: members in motive order (Lean's `all` order). -/
structure IxeBlock where
  owner : Address
  names : List KK
  nP : Nat
  nLvls : Nat
  types : List KE
  ctorTypes : List (List KE)
  inds : List Ixon.Inductive
  recTypes : List KE
  recs : List Ixon.Recursor
  recRules : List (List (Nat × KE))

def readBlock (cx : Ctx .anon) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : ReadM IxeBlock := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let self : Nat → Option (ReadM (CName .anon)) := fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (ms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (fun (_, ind) => ind.isUnsafe || ind.ctors.any (·.isUnsafe)) then
    declined "unsafe inductive declaration"
  let mr := MemberReader.mk' cx c id self
  let mut names := []
  let mut types := []
  let mut ctorTypes := []
  for (i, ind) in indcs do
    names := names ++ [← cx.memberKey (.member owner i)]
    types := types ++ [← mr.read ind.typ]
    let mut cs := []
    for ctor in ind.ctors do
      cs := cs ++ [← mr.read ctor.typ]
    ctorTypes := ctorTypes ++ [cs]
  let blockLps := List.range first.lvls.toNat
  let mut recTypes := []
  let mut recs := []
  let mut recRules := []
  for ref in shape.recs do
    let some entry := cx.index.recs[ref]? | malformed "unindexed recursor"
    let (cv, _, rules) ← readRecursor cx blockLps ref entry
    let .member rOwner j := ref | malformed "recursor reference is a constructor"
    let some rc := cx.store rOwner | malformed "recursor record is missing"
    let some (_, r) := (recursorMembers rc).find? (·.1 == j) | malformed "recursor member is missing"
    recTypes := recTypes ++ [cv.type]
    recs := recs ++ [r]
    recRules := recRules ++ [rules.map fun rl => (rl.nfields, rl.rhs)]
  pure { owner, names, nP := first.params.toNat, nLvls := first.lvls.toNat, types, ctorTypes,
         inds := indcs.toList.map (·.2), recTypes, recs, recRules }

/-! ## Names -/

def ofKName : Ix.Kernel.Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (ofKName p) s
  | .num p n => .num (ofKName p) n

/-- The artifact's names, both ways, and the reader's key for an address. -/
structure Names where
  byAddr : Std.HashMap Address Name
  byName : Std.HashMap Name Address
  keyOf : Address → Option KK

def keyName (ns : Names) : KK → Option Name
  | .id a => ns.byAddr[a]?
  | .role r => some (ofKName r.leanName)
  | _ => none

/-! ## Translation between Lean's terms and IxCK's -/

def tLevel (lps : List Name) : Level → Ix.Kernel.Level
  | .zero => .zero
  | .succ l => .succ (tLevel lps l)
  | .max a b => .max (tLevel lps a) (tLevel lps b)
  | .imax a b => .imax (tLevel lps a) (tLevel lps b)
  | .param n => .param (lps.idxOf n)
  | .mvar _ => .zero

def ofKLevel (lps : List Name) : Ix.Kernel.Level → Level
  | .zero => .zero
  | .succ l => .succ (ofKLevel lps l)
  | .max a b => .max (ofKLevel lps a) (ofKLevel lps b)
  | .imax a b => .imax (ofKLevel lps a) (ofKLevel lps b)
  | .param i => .param (lps.getD i `_)

/-- Lean term to IxCK term; `extra` resolves names the artifact does not have (the
auxiliary types' stand-ins). `none` on an unknown constant or a free variable. -/
def toK (ns : Names) (extra : Name → Option KK) (lps : List Name) : Expr → Option KE
  | .bvar i => some (.bvar i)
  | .sort l => some (.sort (tLevel lps l))
  | .const n us => do
    let k ← (extra n).orElse fun _ => (ns.byName[n]?).bind ns.keyOf
    pure (.const k (us.map (tLevel lps)))
  | .app f a => do pure (.app (← toK ns extra lps f) (← toK ns extra lps a))
  | .lam _ t b _ => do
    pure (.lam (← toK ns extra lps t) (← toK ns extra lps b) Ix.Kernel.BinderMeta.leanNever)
  | .forallE _ t b _ => do
    pure (.forallE (← toK ns extra lps t) (← toK ns extra lps b) Ix.Kernel.BinderMeta.leanNever)
  | .letE _ t v b nd => do
    pure (.letE (← toK ns extra lps t) (← toK ns extra lps v) (← toK ns extra lps b) { nonDep := nd })
  | .lit (.natVal n) => some (.lit (.natVal n))
  | .lit (.strVal s) => some (.lit (.strVal s))
  | .mdata _ e => toK ns extra lps e
  | .proj s i e => do
    let k ← (ns.byName[s]?).bind ns.keyOf
    pure (.proj k i (← toK ns extra lps e))
  | .fvar _ | .mvar _ => none

/-- IxCK term to Lean term; `extra` names the auxiliary types' keys. -/
def ofK (ns : Names) (extra : KK → Option Name) (lps : List Name) : KE → Option Expr
  | .bvar i => some (.bvar i)
  | .sort l => some (.sort (ofKLevel lps l))
  | .const k us => do
    let n ← (extra k).orElse fun _ => keyName ns k
    pure (.const n (us.map (ofKLevel lps)))
  | .app f a => do pure (.app (← ofK ns extra lps f) (← ofK ns extra lps a))
  | .lam t b _ => do pure (.lam `x (← ofK ns extra lps t) (← ofK ns extra lps b) .default)
  | .forallE t b _ => do pure (.forallE `x (← ofK ns extra lps t) (← ofK ns extra lps b) .default)
  | .letE t v b m => do
    pure (.letE `x (← ofK ns extra lps t) (← ofK ns extra lps v) (← ofK ns extra lps b) m.nonDep)
  | .lit (.natVal n) => some (.lit (.natVal n))
  | .lit (.strVal s) => some (.lit (.strVal s))
  | .proj k i e => do pure (.proj (← keyName ns k) i (← ofK ns extra lps e))
  | .fvar _ _ => none

/-! ## Report -/

inductive Class where
  | single | mutual | nestedSingle | nestedMutual | nestedInNestedSingle | nestedInNestedMutual
  deriving BEq, Hashable, Repr

def Class.str : Class → String
  | .single => "single" | .mutual => "mutual" | .nestedSingle => "nested single"
  | .nestedMutual => "nested mutual" | .nestedInNestedSingle => "nested-in-nested single"
  | .nestedInNestedMutual => "nested-in-nested mutual"

def classes : List Class :=
  [.single, .mutual, .nestedSingle, .nestedMutual, .nestedInNestedSingle, .nestedInNestedMutual]

structure Report where
  /-- (check, class, outcome) → count; outcome is `ok`, `reject`, `decline`, `skip` -/
  counts : Std.HashMap (String × String × String) Nat := {}
  nanos : Std.HashMap String Nat := {}
  lines : Array String := #[]
  blocks : Std.HashMap String Nat := {}

def Report.note (r : Report) (check cls outcome : String) (line : Option String) : Report :=
  { r with counts := r.counts.insert (check, cls, outcome) (r.counts.getD (check, cls, outcome) 0 + 1)
           lines := match line with | some l => r.lines.push l | none => r.lines }

def outcomeOf : Verdict → String
  | .ok => "ok" | .reject _ => "reject" | .decline _ => "decline"

def verdictStr : Verdict → String
  | .ok => "ok" | .reject w => s!"reject: {w}" | .decline w => s!"decline: {w}"

/-- Time a pure computation. -/
def timed (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  pure (a, t1 - t0)

/-! ## Lean's facts -/

def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<gate-ixe>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env }
  let (a, _) ← (x.run' {} {}).toIO ctx st
  pure a

/-- The motive of each inductive hypothesis of minor premise `m` of Lean's recursor `rv`
(classes counted members first). -/
def leanIHClasses (rv : RecursorVal) (m nFields : Nat) : MetaM (List (Option (Option Nat))) :=
  forallTelescope rv.type fun args _ => do
    let motives := args[rv.numParams:rv.numParams + rv.numMotives].toArray
    let minor := args[rv.numParams + rv.numMotives + m]!
    forallTelescope (← inferType minor) fun bs _ => do
      let mut out := []
      for ih in bs[nFields:] do
        let j ← forallTelescope (← inferType ih) fun _ b => pure (motives.findIdx? (· == b.getAppFn))
        out := out ++ [some j]
      pure out

/-- The sort level of a type, after `whnf`. -/
def sortOf (t : Expr) : MetaM Level := do
  match ← whnf t with
  | .sort u => pure u
  | e => throwError "not a sort: {e}"

/-- Lean's recursor family of a block: the members' recursors, then `T₀.rec_1, …`. The
names are built as Lean's `mk_rec_name` builds them (IC:23-24), a plain string component:
`Name.append` would place `rec` before the macro scopes of a hygienic name. -/
def leanFamily (env : Environment) (names : List Name) : List RecursorVal := Id.run do
  let mut out := []
  for n in names do
    if let some (.recInfo rv) := env.find? (.str n "rec") then out := out ++ [rv]
  let some first := names.head? | return out
  let mut i := 1
  while i < 256 do
    match env.find? ((Name.str first "rec").appendIndexAfter i) with
    | some (.recInfo rv) => out := out ++ [rv]; i := i + 1
    | _ => i := 256
  return out

/-! ## One block -/

def auxStandIn (j : Nat) : Name := Name.mkNum `_gateIxeAux j

def runBlock (env : Environment) (ns : Names) (lookup : KK → Option (ContainerView .anon))
    (b : IxeBlock) (r : Report) : IO Report := do
  let mut r := r
  let some leanNames := b.names.mapM (keyName ns)
    | return r.note "names" "?" "skip" (some s!"[names] block {b.owner}: a member has no name")
  let disp := toString (leanNames.headD .anonymous)
  let some (.inductInfo v0) := env.find? (leanNames.headD .anonymous)
    | return r.note "names" "?" "skip" (some s!"[names] {disp}: not an inductive of Lean's environment")
  let lps := v0.levelParams
  let k := b.names.length
  let allCtors := b.ctorTypes.flatten
  -- the block's class, from Lean's walk
  let bodies := (allCtors.mapM (stripPiN b.nP)).getD []
  let initial := match scanAll b.names lookup bodies [] with
    | .ok aux => aux.length
    | .stop _ => 0
  let fam := leanFamily env leanNames
  if fam.length < k then
    return r.note "names" "?" "skip" (some s!"[names] {disp}: a member has no recursor in Lean's environment")
  let nAuxLean := fam.length - k
  let cls : Class :=
    if nAuxLean == 0 then (if k == 1 then .single else .mutual)
    else if nAuxLean > initial then (if k == 1 then .nestedInNestedSingle else .nestedInNestedMutual)
    else if k == 1 then .nestedSingle else .nestedMutual
  r := { r with blocks := r.blocks.insert cls.str (r.blocks.getD cls.str 0 + 1) }
  let note := fun (r : Report) (check : String) (v : Verdict) (ns : Nat) =>
    let r := { r with nanos := r.nanos.insert check (r.nanos.getD check 0 + ns) }
    r.note check cls.str (outcomeOf v)
      (if v == .ok then none else some s!"[{check}] {disp} ({cls.str}): {verdictStr v}")
  -- G2
  let (v, t) ← timed fun _ => uniformOccs b.names b.nLvls b.nP allCtors
  r := note r "G2" v t
  -- parameters read syntactically
  let (v, t) ← timed fun _ => paramsSyntactic b.nP (b.types.headD (.sort .zero)) allCtors
  r := note r "params" v t
  -- raw is_rec against Lean's stored flag
  let (isRec, t) ← timed fun _ => rawIsRec b.names allCtors
  let v := if isRec == v0.isRec then Verdict.ok
    else .reject s!"raw is_rec {isRec}, Lean's {v0.isRec}"
  r := note r "raw_rec" v t
  -- G3
  let some rec0 := b.recs.head? | return r.note "G3" cls.str "skip" (some s!"[G3] {disp}: no recursor")
  let nM := rec0.motives.toNat
  let (g3, t) ← timed fun _ => auxClasses b.names b.nP allCtors lookup nM (b.recTypes.headD (.sort .zero))
  let aux ← match g3 with
    | .ok aux =>
      let v := if aux.length == nAuxLean then Verdict.ok
        else .reject s!"{aux.length} auxiliary types, Lean has {nAuxLean}"
      r := note r "G3" v t
      pure aux
    | .error v => r := note r "G3" v t; return r
  -- G7
  let pfx := rec0.params.toNat + rec0.motives.toNat + rec0.minors.toNat
  let (v, t) ← timed fun _ => oneRecPerClass b.names b.nP pfx aux lookup b.recTypes
  r := note r "G7" v t
  -- Lean's facts
  let auxKeys : List KK := (List.range aux.length).map fun j =>
    .id (Address.blake3Pure (String.toUTF8 s!"gate-ixe-aux-{b.owner}-{j}"))
  let auxName : KK → Option Name := fun kk => (auxKeys.idxOf? kk).map auxStandIn
  let auxKey : Name → Option KK := fun n => match n with
    | .num p j => if p == `_gateIxeAux then auxKeys[j]? else none
    | _ => none
  let factsR ← (runMeta env (do
      let memberIdx ← leanNames.mapM fun n => do
        let some (.inductInfo v) := (← getEnv).find? n | throwError "member {n}"
        pure v.numIndices
      let res ← forallTelescopeReducing v0.type fun _ b => sortOf b
      let ctor0 := v0.ctors.headD .anonymous
      let fieldSorts ← match (← getEnv).find? ctor0 with
        | some (.ctorInfo cv) => forallTelescope cv.type fun xs _ =>
            xs[b.nP:].toList.mapM fun x => do sortOf (← inferType (← inferType x))
        | _ => pure []
      -- the auxiliary types' index counts, in the block's parameter context
      let auxIdx ← forallBoundedTelescope v0.type (some b.nP) fun ps _ => aux.mapM fun a => do
        let some e := ofK ns auxName lps a.type | throwError "aux type does not translate"
        forallTelescopeReducing (e.instantiateRev ps) fun is _ => pure is.size
      pure (memberIdx, res, fieldSorts, auxIdx) : MetaM _)).toBaseIO
  let (memberIdx, res, fieldSorts, auxIdx) ← match factsR with
    | .ok x => pure x
    | .error e =>
      return r.note "facts" cls.str "skip" (some s!"[facts] {disp}: {e}")
  let resultLevel := tLevel lps res
  let fsK := fieldSorts.map (tLevel lps)
  let nTypes := k + aux.length
  let nCtors0 := (b.ctorTypes.headD []).length
  let ctor0 := (b.ctorTypes.headD []).headD (.sort .zero)
  -- G5
  let inputLarge := rec0.lvls.toNat == b.nLvls + 1
  let (v, t) ← timed fun _ => elimLevel inputLarge resultLevel nTypes nCtors0 b.nP ctor0 fsK
  r := note r "G5" v t
  let (kT, t) ← timed fun _ => kTarget resultLevel nTypes nCtors0 b.nP ctor0
  let v := if b.recs.all (·.k == kT) then Verdict.ok else .reject s!"K target {kT}, stored differs"
  r := note r "K" v t
  -- G1
  let large := match elimOnlyAtZero resultLevel nTypes nCtors0 b.nP ctor0 fsK with
    | some only => !only
    | none => inputLarge
  let facts : BlockFacts :=
    { nP := b.nP, nLvls := b.nLvls, memberIdx, auxIdx, auxCtorFields := aux.map (·.ctorFields),
      large, k := kT }
  let inds : List IndRecord := b.inds.map fun i =>
    { isUnsafe := i.isUnsafe, lvls := i.lvls.toNat, params := i.params.toNat, indices := i.indices.toNat }
  let ctors : List (List (CtorRecord .anon)) := (b.inds.zip b.ctorTypes).map fun (i, tys) =>
    (i.ctors.toList.zip tys).map fun (c, ty) =>
      { isUnsafe := c.isUnsafe, lvls := c.lvls.toNat, cidx := c.cidx.toNat, params := c.params.toNat,
        fields := c.fields.toNat, type := ty }
  let recRecs : List RecRecord := b.recs.map fun rc =>
    { isUnsafe := rc.isUnsafe, k := rc.k, lvls := rc.lvls.toNat, params := rc.params.toNat,
      indices := rc.indices.toNat, motives := rc.motives.toNat, minors := rc.minors.toNat,
      ruleFields := rc.rules.toList.map (·.fields.toNat) }
  let (v, t) ← timed fun _ => recordPins facts inds ctors recRecs
  r := note r "G1" v t
  -- G6: the stored recursors against Lean's, translated
  let leanTerms := fam.mapM fun rv => do
    let rlps := if rv.levelParams.length == lps.length + 1 then lps ++ [rv.levelParams.headD `_]
      else rv.levelParams
    let ty ← toK ns (fun _ => none) rlps rv.type
    let rules ← rv.rules.mapM fun rl => do pure (rl.nfields, ← toK ns (fun _ => none) rlps rl.rhs)
    pure ({ type := ty, rules } : RecTerms .anon)
  match leanTerms with
  | none => r := r.note "G6" cls.str "skip" (some s!"[G6] {disp}: Lean's recursors do not translate")
  | some gen =>
    let input := (b.recTypes.zip b.recRules).map fun (ty, rules) => ({ type := ty, rules } : RecTerms .anon)
    let (v, t) ← timed fun _ => recursorsEq input gen
    r := note r "G6" v t
  -- G4: each member constructor rewritten, its fields reduced by Lean, classified
  let classKeys := b.names ++ auxKeys
  let classIdx := memberIdx ++ auxIdx
  let mut m := 0
  let mut g4Nanos := 0
  let mut g4Bad : Option String := none
  let some rvL := fam.head? | return r
  for (cty, leanCtor) in allCtors.zip (leanNames.flatMap fun n => match env.find? n with
      | some (.inductInfo v) => v.ctors | _ => []) do
    let (rw, t) ← timed fun _ => auxRewrite b.names lookup b.nLvls b.nP aux auxKeys cty
    g4Nanos := g4Nanos + t
    match rw with
    | .error v => g4Bad := some (verdictStr v); break
    | .ok rwK =>
      let some rwL := ofK ns auxName lps rwK | g4Bad := some "rewritten constructor does not translate"; break
      let out ← (runMeta env (do
        for j in [0:aux.length] do
          addDecl (.axiomDecl { name := auxStandIn j, levelParams := lps, type := .sort .zero, isUnsafe := false })
        let ends ← withTransparency .all <| forallTelescope rwL fun xs _ => do
          let mut ends : Array (Option (Nat × KE)) := #[]
          for i in [b.nP:xs.size] do
            let dom ← whnf (← inferType xs[i]!)
            let e ← forallTelescopeReducing dom fun ys t => do
              let t ← whnf t
              let ctx := xs[:i].toArray ++ ys
              pure ((toK ns auxKey lps (t.abstract ctx)).map (ctx.size, ·))
            ends := ends.push e
          pure ends
        let nF ← forallTelescope ((← getConstInfo leanCtor).type) fun xs _ => pure (xs.size - b.nP)
        let lean ← leanIHClasses rvL m nF
        pure (ends, lean) : MetaM _)).toBaseIO
      match out with
      | .error e => g4Bad := some (toString e); break
      | .ok (ends, lean) =>
        let mut gate : List (Option (Option Nat)) := []
        let mut untranslated := false
        for e in ends do
          match e with
          | none => untranslated := true
          | some (depth, tK) =>
            let (c, t) ← timed fun _ => validIndApp classKeys b.nLvls b.nP classIdx depth tK
            g4Nanos := g4Nanos + t
            if !(c matches some none) then gate := gate ++ [c]
        if untranslated then g4Bad := some s!"constructor {m}: a field's reduced end does not translate"; break
        if gate != lean then
          g4Bad := some s!"constructor {m} ({leanCtor}): gate classes {gate}, Lean's {lean}"; break
    m := m + 1
  let v := match g4Bad with | none => Verdict.ok | some w => .reject w
  r := note r "G4" v g4Nanos
  return r

/-! ## Main -/

def parseArgs : List String → Option (String × List Name × List String)
  | file :: rest =>
    let rec go : List String → List Name → List String → Option (List Name × List String)
      | [], ms, ps => some (ms.reverse, ps.reverse)
      | "--path" :: p :: rest, ms, ps => go rest ms (p :: ps)
      | m :: rest, ms, ps => go rest (m.toName :: ms) ps
    (go rest [] []).map fun (ms, ps) => (file, ms, ps)
  | [] => none

def main (args : List String) : IO UInt32 := do
  let some (file, mods, paths) := parseArgs args
    | IO.eprintln "usage: gate-ixe <file.ixe> <module>... [--path <dir>]..."; return 2
  let t0 ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile file
  let ixon ← IO.ofExcept (Ixon.rsDeEnv bytes)
  let t1 ← IO.monoMsNow
  IO.println s!"[gate-ixe] decoded {file}: {ixon.consts.size} records, {ixon.named.size} names ({t1 - t0} ms)"
  let table ← match ixon.roleBinding with
    | some raw =>
      match Ix.Kernel.RoleTable.ofBytes raw.bytes with
      | some t => pure t
      | none => throw (IO.userError "role binding does not decode")
    | none => IO.ofExcept defaultTable
  let pre : Prelude .anon ← IO.ofExcept (preludeFor table)
  -- decode every record
  let entries := ixon.consts.toArray
  let chunk := 4096
  let tasks := (List.range ((entries.size + chunk - 1) / chunk)).map fun i =>
    Task.spawn fun _ => (entries.extract (i * chunk) ((i + 1) * chunk)).filterMap fun (a, lc) =>
      match lc.get with
      | .ok c => some (a, c)
      | .error _ => none
  let mut store : Ixon.CheckOrder.RecordStore := Std.HashMap.emptyWithCapacity entries.size
  for t in tasks do
    for (a, c) in t.get do store := store.insert a c
  let s := Benchmarks.Kernel.CheckIxeStep.setup store (ixon.blobs[·]?) table pre (fun _ => none)
  let cx := s.cx
  let t2 ← IO.monoMsNow
  IO.println s!"[gate-ixe] {store.size} records decoded, reader context built ({t2 - t1} ms)"
  -- names
  let mut byAddr : Std.HashMap Address Name := {}
  let mut byName : Std.HashMap Name Address := {}
  for (n, named) in ixon.named.toList do
    let ln := Ix.SemanticContract.toLeanName n
    byName := byName.insert ln named.addr
    unless byAddr.contains named.addr do byAddr := byAddr.insert named.addr ln
  let ns : Names := { byAddr, byName, keyOf := fun a => (cx.keyAt a).toOption }
  -- read every inductive block
  let mut blocks : Array IxeBlock := #[]
  let mut unsafeBlocks := 0
  let mut readFails : Array String := #[]
  for (a, c) in s.store.toList do
    if let .muts ms := c.info then
      if ms.any (fun | .indc _ => true | _ => false) then
        match readBlock cx a c ms with
        | .ok b => blocks := blocks.push b
        | .error (.declined w) =>
          if w == "unsafe inductive declaration" then
            unsafeBlocks := unsafeBlocks + 1
            IO.println s!"[unsafe] {(byAddr.get? a).getD .anonymous} ({ms.size} records)"
          else readFails := readFails.push s!"{a}: declined: {w}"
        | .error e => readFails := readFails.push s!"{a}: {e}"
  let t3 ← IO.monoMsNow
  IO.println s!"[gate-ixe] {blocks.size} inductive blocks read, {unsafeBlocks} unsafe (declined by \
    the reader), {readFails.size} not read ({t3 - t2} ms)"
  for f in readFails do IO.println s!"[read] {f}"
  -- the environment's inductive types, as the nested checks see them
  let mut views : Std.HashMap KK (ContainerView .anon) := {}
  for b in blocks do
    let members := (b.names.zip (b.types.zip b.ctorTypes)).map fun (key, type, ctorTypes) =>
      ({ key, type, ctorTypes } : ContainerMember .anon)
    let view : ContainerView .anon := { nParams := b.nP, nLvls := b.nLvls, members }
    for n in b.names do views := views.insert n view
  let lookup : KK → Option (ContainerView .anon) := fun kk => views[kk]?
  -- Lean's environment
  initSearchPath (← findSysroot) (paths.map System.FilePath.mk)
  let env ← importModules (mods.toArray.map ({ module := · })) {}
  let t4 ← IO.monoMsNow
  IO.println s!"[gate-ixe] Lean environment {mods} imported ({t4 - t3} ms)"
  let mut r : Report := {}
  for b in blocks do
    r ← runBlock env ns lookup b r
  let t5 ← IO.monoMsNow
  for l in r.lines do IO.println l
  IO.println s!"[gate-ixe] checks run over {blocks.size} blocks ({t5 - t4} ms)"
  IO.println s!"[gate-ixe] blocks per class: {classes.map fun c => (c.str, r.blocks.getD c.str 0)}"
  for check in ["names", "facts", "G2", "params", "raw_rec", "G3", "G7", "G5", "K", "G1", "G6", "G4"] do
    let per := classes.map fun c =>
      let o := ["ok", "reject", "decline", "skip"].map fun o => (o, r.counts.getD (check, c.str, o) 0)
      (c.str, o.filter (·.2 > 0))
    let ms := (r.nanos.getD check 0).toFloat / 1.0e6
    IO.println s!"[gate-ixe] {check}: {ms} ms; {per.filter (!·.2.isEmpty)}"
  return 0

end GateIxe

def main (args : List String) : IO UInt32 := GateIxe.main args

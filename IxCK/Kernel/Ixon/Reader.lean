module

public import IxCK.Kernel.Frontend.InModel
public import IxCK.Kernel.Frontend.Prepare
public import IxCK.Address.Core
public import IxCK.Ixon.Types
public import IxCK.Kernel.Ref
public import IxCK.Kernel.Ixon.RoleTable
public import IxCK.Kernel.Ixon.Shape
public import IxCK.Kernel.Ingress.Records
public import IxCK.Kernel.Inductives.Gate.Pins

/-! # Ixon records as kernel declarations

This reader turns decoded Ixon records into the `Array Ix.Kernel.Declaration`
that the verified fold `Ix.Kernel.Cached.checkDecls` consumes. It is the
Ixon counterpart of upstream con-leche's NDJSON decoder
(`Frontend/ExportC.lean`, not carried here): the same record shapes, the same
projection rewrite (`Ix.Kernel.Frontend.ProjRec`) and the same in-process
modeller for nested and mutual blocks (`Ix.Kernel.Frontend.InModel`), both
derived from upstream's. Its output then goes through `Frontend.preparePrelude` and the
fold.

## Soundness: nothing here is trusted

`Ix.Kernel.model_exists` holds for every `ds : Array Declaration` that
`checkDecls .verified ev ds` accepts, at every role table and evidence. So no property of
this reader is needed for the consistency of what the fold accepts: a wrong
name, a wrong grouping, a wrong rule order or a wrong level parameter can
only make the fold reject or decline, or make it accept a different
environment than the records describe, which is still a modelled one. What
the reader does decide is coverage, and the faithfulness of the accepted
environment to the Ixon records; the latter is the fidelity theorem
(`Ix.Kernel.Ixon.ReaderSpec`, `Ix.Kernel.Admission.Theorems`).

## Keys

The kernel key is `Ix.Kernel.Key md` (`IxCK/Kernel/Key.lean`). In the Ixon
modes an input constant is keyed by the address its references use, the
address in a record's `refs` table:

* a singleton (`defn`, `recr`, `axio`, `quot`) by its own record's address;
* a block member by its projection record's (`iPrj`, `cPrj`, `rPrj` or
  `dPrj`); a `muts` block's own address is never a key. A member whose
  projection record the input omits is keyed by the address that record
  would have, under the entry's hash (`Ctx.reconstruct`).

The reader keeps the side map from a member's position to its address
(`Keys.address`), and resolves an address to its block and position
(`resolve`) to group a block. Distinct references have distinct addresses,
so distinct input constants get distinct keys; one address is one key
object (`Keys.byAddress`), read at every occurrence. No input key is derived
(`.aux`), so none is a key the checker or the modeller generates (`_model`,
`T.proj.i`, `T.projTable.0`, …). A level parameter is positional: parameter
`i` is the number `i`. Source mode's only reading of Ixon records is the
prelude's, whose every constant is bound to a role (`Mode.addressId?`).

* **Recursors** have keys of their own, their own records' addresses (a
  `recr` singleton's, or an `rPrj`'s). The motive a recursor eliminates is
  read off its type after sharing and let substitution (the head of its result), and an inductive block lists
  its recursors in motive order; the stream check of a recursor's index
  count pairs it with the type of its motive (`RecCounts.motive`).
* **Role keys** (`Bindings.names`): every reference the input's role table
  (`Ix.Kernel.RoleTable`) binds is keyed by its role (`roleKey r = .role r`),
  and no other: the basis (`Eq`, `Nat`, `PUnit`,
  `Empty`, `False`, the `Quot` package), `And` and `Bool`, the literal
  support (`String`, `String.ofList`, `List`, `Char`, `Char.ofNat`), the
  certified `Nat` operations, the standard axioms with `Iff` and
  `Nonempty`, `True`, the inert axioms (`sorryAx` and Lean's compiler-trust
  axioms) and the opaques `Lean.reduceBool` and `Lean.reduceNat`. The table
  is input: it is authenticated and checked for well-formedness at admission
  (`RoleTable.check`), and its bound addresses are resolved here
  (`bindingsOf`); the reader never reads Ixon metadata. The checker itself
  validates every role-keyed declaration it relies on against the role's
  specification, where it relies on it (`Role.spec`: basis blocks up to
  `canon`, with a reserved-name reject otherwise; literal support and `Nat`
  operations by exact type shapes and their evidence; `Bool.rec` and the `And`
  family at install; the standard axioms, with the `Iff` and `Nonempty`
  families, by `stdAxiomOk`), so a table entry on a constant of another shape
  is rejected or declined wherever the checker would use it. `True` and
  `True.intro` are used nowhere and so validated nowhere; `sorryAx` and the
  five compiler-trust declarations (`§7.10`: `Lean.trustCompiler`,
  `Lean.reduceBool`, `Lean.reduceNat`, `Lean.ofReduceBool`, `Lean.ofReduceNat`)
  are matched against their specifications at install, install nothing, and any
  use declines (`Roles.lean`).
* **Evidence** (`evidenceOf`): a proof entry of the table names a theorem
  record; the reader resolves it to the record's key and its value's
  reading, which is what the fold checks the operation's certificates with.
  An entry that does not resolve to a theorem leaves its operation without
  evidence, which declines it.
* **Level parameters** are positional: a record's universe variable `i` is
  the level parameter `i`, and a constant with `n` of them has the level
  parameters `[0, …, n-1]`. The one exception is a recursor with one level
  more than its block (a large eliminator), which the checker recognises by
  the shape `elim :: lps` of its level parameters with `elim` not among the
  block's `lps`: its variable `0` is the fresh parameter `n` (the block has
  `n`) and its variable `k + 1` is the block's `k`. References instantiate
  by position.

## Regrouping

* An inductive `muts` block becomes one `indDecl`: its members in motive
  order, their constructors in `cidx` order, then every recursor that
  eliminates the block (from separate `recr` or recursor-`muts` records, or
  from the block itself), in motive order. Rule constructors are the major
  carrier's constructors in `cidx` order (a nested auxiliary recursor's
  rules are its container's constructors). The block's records emit at the
  block's position; recursor records emit nothing. A block of one inductive
  that no recursor of the input eliminates becomes an `indDecl` without a
  recursor (`unindexedShape`); a block of several declines.
* A definition `muts` block becomes one declaration per member (a
  `defnDecl`, `thmDecl` or `opaqueDecl` each, checked like a singleton),
  ordered so that every member follows the members it names by `recur`.
  The safety policy is applied to every member before the order is sought,
  with a singleton's reasons: a block with a member that is not safe
  declines with that member's safety. Those are the only blocks with a cycle
  in practice: Lean's kernel takes a mutual definition block only when its
  members are `partial` or `unsafe` (`add_mutual`), and that is how the
  compiler's `_unsafe_rec` companions of structural and well-founded
  definitions are stored (`addAndCompilePartialRec`: one `partial` block per
  mutual group, the members calling each other). Safe mutual recursion
  reaches Lean's kernel as definitions added one at a time (through
  `brecOn` or a `_mutual` fixpoint), so a safe block orders; one that does
  not is declined as a mutually recursive definition block (the checker,
  like Lean's kernel, has no safe mutual definitions).
* `defn`/`axio`/`quot` singletons become one declaration each; projection
  records emit nothing (they are only checked to resolve).
* Every binder carries `pw := .never` (the checker's annotation pass computes
  the datum) and the default modes: the reader does not read the record's
  binder-data section, where its binders' modes are, and drops a `let`'s mode
  from its header. Kernel terms carry no modes. Every binder shares one
  metadata object (`BinderMeta.leanNever`).
* Definitions get the kernel's height rule `regular (1 + max height)` unless
  the host supplies a hint (the environment check supplies the compiler's own).
-/

@[expose] public section

namespace Ix.Kernel.Reader

open Ix.Kernel (ConstRef)

/-! The checker's syntax (`Ix.Kernel`), abbreviated so that the reader's
signatures tell it apart from Ixon's and Lean's. -/

abbrev CName (md : Mode) := Ix.Kernel.Key md
abbrev CExpr (md : Mode) := Ix.Kernel.Expr md
abbrev CLevel := Ix.Kernel.Level
abbrev CDecl (md : Mode) := Ix.Kernel.Declaration md
abbrev CInfo (md : Mode) := Ix.Kernel.ConstantInfo md
abbrev CVal (md : Mode) := Ix.Kernel.ConstantVal md

/-! ## Errors -/

/-- A record the reader cannot turn into declarations: `malformed` is a
reject (the bytes describe no declaration), `declined` an unsupported
feature (an unsafe declaration, a block of several types without its
recursors, a block the modeller declines). -/
inductive ReadError where
  | malformed (reason : String)
  | declined (reason : String)
  deriving Repr, Inhabited, BEq

instance : ToString ReadError where
  toString
    | .malformed r => s!"malformed: {r}"
    | .declined r => s!"declined: {r}"

abbrev ReadM := Except ReadError

def malformed (reason : String) : ReadM α := throw (.malformed reason)
def declined (reason : String) : ReadM α := throw (.declined reason)

/-! ## The role bindings -/

/-- **The role bindings a reading uses**: each reference the role table binds
(`Ix.Kernel.RoleTable`), renamed to its role's key (`roleKey r = .role r`).
Built from a table by `bindingsOf`. -/
structure Bindings (md : Mode) where
  names : Std.HashMap (ConstRef Address) (CName md) := {}

/-! ## Stores and references -/

abbrev Store := Address → Option Ixon.Constant

def emptyTables (c : Ixon.Constant) : Bool :=
  c.sharing.isEmpty && c.refs.isEmpty && c.univs.isEmpty && c.binders.isEmpty

/-- The reference a record address denotes: a singleton is member 0 of
itself, a projection the member (or constructor) of its owning block, a
`muts` block nothing. -/
def resolveSource (store : Store) (address : Address) (c : Ixon.Constant) :
    Option (ConstRef Address) :=
  match c.info with
  | .defn _ | .recr _ | .axio _ | .quot _ => some (.member address 0)
  | .muts _ => none
  | .dPrj p => do
    guard (emptyTables c)
    let .muts ms := (← store p.block).info | none
    let .defn _ ← ms[p.idx.toNat]? | none
    pure (.member p.block p.idx.toNat)
  | .iPrj p => do
    guard (emptyTables c)
    let .muts ms := (← store p.block).info | none
    let .indc _ ← ms[p.idx.toNat]? | none
    pure (.member p.block p.idx.toNat)
  | .rPrj p => do
    guard (emptyTables c)
    let .muts ms := (← store p.block).info | none
    let .recr _ ← ms[p.idx.toNat]? | none
    pure (.member p.block p.idx.toNat)
  | .cPrj p => do
    guard (emptyTables c)
    let .muts ms := (← store p.block).info | none
    let .indc ind ← ms[p.idx.toNat]? | none
    let ctor ← ind.ctors[p.cidx.toNat]?
    guard (ctor.cidx == p.cidx)
    pure (.ctor p.block p.idx.toNat p.cidx.toNat)

def resolve (store : Store) (address : Address) : Option (ConstRef Address) := do
  resolveSource store address (← store address)

/-- **The bindings of a role table over a store**: each bound address
resolved to the reference it denotes (`resolve`), renamed to its role's key.
An address the store does not resolve binds nothing, which affects coverage
only; a reference two roles resolve to keeps the first. Well-formedness
(`RoleTable.check`) has made the table injective in both directions; on
canonical records two addresses never resolve to one reference. A role key
is `.role r`, never an input or a derived key, by construction: the two
checks the committed pin table needed (SP3 D6) have no counterpart. -/
def bindingsOf (store : Store) (t : Ix.Kernel.RoleTable) : Bindings md :=
  { names := t.bound.foldl (init := {}) fun m (r, a) =>
      match resolve store a with
      | some ref => if m.contains ref then m else m.insert ref (Ix.Kernel.roleKey r)
      | none => m }

/-- The inductive at a member reference, if the store has one there. -/
def inductiveAt (store : Store) : ConstRef Address → Option Ixon.Inductive
  | .member b i => do
    let .muts ms := (← store b).info | none
    let .indc ind ← ms[i]? | none
    pure ind
  | .ctor .. => none

/-- The recursor members of a record, with their positions. -/
def recursorMembers (c : Ixon.Constant) : Array (Nat × Ixon.Recursor) :=
  match c.info with
  | .recr r => #[(0, r)]
  | .muts ms => (ms.zipIdx.filterMap fun | (.recr r, j) => some (j, r) | _ => none)
  | _ => #[]

/-! ## Spines of Ixon expressions

Raw spine views support the compiler's expression-reading proofs. The index
uses `Shape` to consume sharing and lets before finding telescope and carrier
heads, then resolves those heads in the actual store. -/

/-- Follow top-level `share` indirections (at most the table's size). -/
def unshare (c : Ixon.Constant) (e : Ixon.Expr) : Ixon.Expr :=
  go (c.sharing.size + 1) e
where
  go : Nat → Ixon.Expr → Ixon.Expr
    | 0, e => e
    | n + 1, .share i =>
      match c.sharing[i.toNat]? with
      | some e => go n e
      | none => .share i
    | _, e => e

/-- Strip `n` leading `∀` binders: their domains and the body. -/
def stripAll (c : Ixon.Constant) : Nat → Ixon.Expr → Option (List Ixon.Expr × Ixon.Expr)
  | 0, e => some ([], e)
  | n + 1, e =>
    match unshare c e with
    | .all t b => do
      let (ts, r) ← stripAll c n b
      pure (t :: ts, r)
    | _ => none

/-- Strip every leading `∀` binder (bounded by `fuel`). -/
def stripAllFull (c : Ixon.Constant) : Nat → Ixon.Expr → List Ixon.Expr × Ixon.Expr
  | 0, e => ([], e)
  | n + 1, e =>
    match unshare c e with
    | .all t b =>
      let (ts, r) := stripAllFull c n b
      (t :: ts, r)
    | e => ([], e)

/-- The head of an application spine (bounded by `fuel`). -/
def appHead (c : Ixon.Constant) : Nat → Ixon.Expr → Ixon.Expr
  | 0, e => e
  | n + 1, e =>
    match unshare c e with
    | .app f _ => appHead c n f
    | e => e

/-- The shared bound for application and motive-telescope walks. A spine
which needs more steps can cause analysis to decline. -/
def spineFuel : Nat := 1 <<< 20

/-- The constant at the head of `e`, as a reference: through `refs`, or a
`recur` into the record's own block. -/
def headRef (store : Store) (owner : Address) (c : Ixon.Constant) (e : Ixon.Expr) :
    Option (ConstRef Address) :=
  match appHead c spineFuel e with
  | .ref i _ => do resolve store (← c.refs[i.toNat]?)
  | .recur i _ =>
    match c.info with
    | .muts ms => if i.toNat < ms.size then some (.member owner i.toNat) else none
    | _ => if i == 0 then some (.member owner 0) else none
  | _ => none

/-- Resolve a head found by symbolic shape analysis. This is the same reference
lookup used by the raw head walk, performed only after sharing and let reduction. -/
def resolveShapeHead (store : Store) (owner : Address) (c : Ixon.Constant) :
    Shape.Head → Option (ConstRef Address)
  | .ref i => do resolve store (← c.refs[i]?)
  | .recur i =>
    match c.info with
    | .muts ms => if i < ms.size then some (.member owner i) else none
    | _ => if i == 0 then some (.member owner 0) else none

/-! ## The recursor index -/

/-- What the reader knows about a recursor before reading its block. -/
structure RecEntry where
  /-- the inductive block it eliminates -/
  block : Address
  /-- the motive it eliminates (its result's head), in motive order -/
  motive : Nat
  /-- the reference of its major premise's carrier: a member of `block` for
  a real motive, the container for a nested auxiliary one -/
  major : ConstRef Address
  /-- whether its level parameters carry an elimination level in front of
  the block's (its parameter `0` is then named after the block's) -/
  large : Bool

/-- What the reader knows about an inductive block before reading it. -/
structure BlockShape where
  /-- the block's member positions, in motive order -/
  order : Array Nat
  /-- its recursors, in motive order -/
  recs : Array (ConstRef Address)
  deriving Inhabited

structure RecIndex where
  recs : Std.HashMap (ConstRef Address) RecEntry := {}
  blocks : Std.HashMap Address BlockShape := {}
  twins : Std.HashMap (ConstRef Address) RecEntry := {}
  deriving Inhabited

/-- One recursor's analysis: normalize syntactic sharing and lets, then resolve
its motive carriers and major carrier through the actual reference table and store. -/
def analyseRecursorPrepared (store : Store) (owner : Address) (c : Ixon.Constant)
    (table : Array (Option Shape.Term))
    (r : Ixon.Recursor) : Option (Nat × Array (ConstRef Address) × ConstRef Address) := do
  let (motive, carriers, major) ← Shape.analysePrepared spineFuel table r
  pure (motive, ← carriers.mapM (resolveShapeHead store owner c),
    ← resolveShapeHead store owner c major)

def analyseRecursor (store : Store) (owner : Address) (c : Ixon.Constant)
    (r : Ixon.Recursor) : Option (Nat × Array (ConstRef Address) × ConstRef Address) := do
  let (motive, carriers, major) ← Shape.analyse spineFuel c r
  pure (motive, ← carriers.mapM (resolveShapeHead store owner c),
    ← resolveShapeHead store owner c major)

/-- Index every recursor of `records` by the block it eliminates and the motive
it eliminates there. A recursor is keyed by its own record (`Ctx.memberKey`),
never after the type it eliminates. A recursor whose type does not have the
recursor shape is not indexed; its record and its block then decline. -/
def buildIndex (store : Store) (records : Array (Address × Ixon.Constant)) : RecIndex := Id.run do
  let mut idx : RecIndex := {}
  let mut found : Std.HashMap Address (Array (Nat × ConstRef Address)) := {}
  for (owner, c) in records do
    let members := recursorMembers c
    if members.isEmpty then continue
    let table := Shape.sharing c.sharing
    for (j, r) in members do
      let ref : ConstRef Address := .member owner j
      if idx.recs.contains ref then continue
      let some ((m, carriers, major) : Nat × Array (ConstRef Address) × ConstRef Address) :=
        analyseRecursorPrepared store owner c table r | continue
      let some (ConstRef.member b i0) := carriers[0]? | continue
      let some blockRecord := store b | continue
      let .muts ms := blockRecord.info | continue
      let indc := (ms.zipIdx.filterMap fun | (.indc ind, i) => some (i, ind) | _ => none)
      let some (_, first) := indc[0]? | continue
      let size := indc.size
      let order := (carriers.extract 0 size).filterMap fun
        | .member b' i => if b' == b then some i else none
        | .ctor .. => none
      unless order.size == size && order[0]? == some i0 &&
          order.all (fun i => indc.any (·.1 == i)) &&
          (order.toList.eraseDups.length == size) do continue
      let large := r.lvls.toNat == first.lvls.toNat + 1
      -- one canonical recursor per motive of a block: the first record's (the
      -- supplied records come before the prelude's fallback); a later recursor
      -- for the same block and motive is filed as a twin and read from its own
      -- record (`lowerTwin`)
      if (found.getD b #[]).any (·.1 == m) then
        idx := if idx.twins.contains ref then idx
          else { idx with twins := idx.twins.insert ref ⟨b, m, major, large⟩ }
        continue
      idx := { idx with recs := idx.recs.insert ref ⟨b, m, major, large⟩ }
      found := found.insert b ((found.getD b #[]).push (m, ref))
      unless idx.blocks.contains b do
        idx := { idx with blocks := idx.blocks.insert b ⟨order, #[]⟩ }
  for (b, rs) in found.toList do
    let sorted := rs.qsort (fun x y => x.1 < y.1)
    let shape := idx.blocks.getD b default
    idx := { idx with blocks := idx.blocks.insert b { shape with recs := sorted.map (·.2) } }
  return idx

/-! ## The reader's context -/

/-- **The key of the constant at a record address**, as a reading gives it:
the key of the role the table binds the reference the address resolves to,
otherwise the input key of the address itself (`Mode.addressId?`). `none` for
an address the store does not resolve, and for an unbound one in Source mode,
which keys no constant by an address. -/
def keyOfAddress (store : Store) (roles : Bindings md) (a : Address) : Option (CName md) := do
  let r ← resolve store a
  match roles.names[r]? with
  | some k => some k
  | none => (Mode.addressId? md a).map .id

/-- **Keys computed ahead of reading.** `byAddress` holds record addresses'
keys (`keyOfAddress`): the reader names a reference at every occurrence (3.7
million `ref`/`prj` nodes in Init+Std), and looked up here every occurrence of
an address reads the same key object. `address` is the side map from a
member's position to the address it is keyed by, its record's. -/
structure Keys (md : Mode) (store : Store) (roles : Bindings md) where
  byAddress : Std.HashMap Address (CName md) := {}
  address : Std.HashMap (ConstRef Address) Address := {}
  byAddress_sound : ∀ a k, byAddress[a]? = some k → keyOfAddress store roles a = some k := by simp
  address_sound : ∀ r a, address[r]? = some a → resolve store a = some r := by simp

/-- The tables with the key of the record address `a` added; an address
already there keeps its key object. -/
def Keys.withKey (k : Keys md store roles) (a : Address) (key : CName md)
    (h : keyOfAddress store roles a = some key) : Keys md store roles :=
  if k.byAddress.contains a then k else
  { k with
    byAddress := k.byAddress.insert a key
    byAddress_sound := fun a' key' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]; exact h
      · exact k.byAddress_sound a' key' h' }

/-- The tables with the reference `r` keyed by the record address `a`; the
first address of a reference stays. -/
def Keys.withAddress (k : Keys md store roles) (r : ConstRef Address) (a : Address)
    (h : resolve store a = some r) : Keys md store roles :=
  if k.address.contains r then k else
  { k with
    address := k.address.insert r a
    address_sound := fun r' a' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]; exact h
      · exact k.address_sound r' a' h' }

/-- The keys of `records`' addresses and the side map of the references they
denote. -/
def keysOf (store : Store) (roles : Bindings md) (records : Array (Address × Ixon.Constant)) :
    Keys md store roles :=
  records.foldl (init := {}) fun k (a, _) =>
    let k := match h : resolve store a with
      | some r => k.withAddress r a h
      | none => k
    match h : keyOfAddress store roles a with
    | some key => k.withKey a key h
    | none => k

/-- Everything a record is read against: the stores, the role bindings, the
recursor index, the host's (optional, untrusted) reducibility hints, the
addresses of the projection records the input omits (`reconstruct`: under
the entry's hash; none outside the entry) and the keys computed ahead
(`keysOf`; empty tables only cost time). -/
structure Ctx (md : Mode) where
  store : Store
  blob : Address → Option ByteArray
  roles : Bindings md
  index : RecIndex
  hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none
  reconstruct : ConstRef Address → Option Address := fun _ => none
  keys : Keys md store roles := {}

/-- **The key a reference reads as**: the constant at the record address `a`
(an entry of a record's `refs`), by `keyOfAddress`, looked up in `keys` first. -/
def Ctx.keyAt (cx : Ctx md) (a : Address) : ReadM (CName md) :=
  match cx.keys.byAddress[a]? with
  | some k => pure k
  | none =>
    match resolve cx.store a with
    | none => malformed s!"reference {a} is missing or has invalid ownership"
    | some r =>
      match cx.roles.names[r]? with
      | some k => pure k
      | none =>
        match Mode.addressId? md a with
        | some i => pure (.id i)
        | none => declined s!"reference {a} is not bound to a role"

/-- The address of a singleton record (`defn`, `recr`, `axio`, `quot`) at a
member reference `.member b 0`: `b` itself. -/
def singletonAt (store : Store) : ConstRef Address → Option Address
  | .member b 0 => do
    match (← store b).info with
    | .defn _ | .recr _ | .axio _ | .quot _ => some b
    | _ => none
  | _ => none

/-- **The address a member reference is keyed by**: its record's (a
singleton's own, a projection's: `Keys.address`, else `singletonAt`), or for
a block member whose projection record the input omits, the address that
record would have (`reconstruct`). -/
def Ctx.addressOf (cx : Ctx md) (r : ConstRef Address) : ReadM Address :=
  match cx.keys.address[r]? with
  | some a => pure a
  | none =>
    match singletonAt cx.store r with
    | some a => pure a
    | none =>
      match cx.reconstruct r with
      | some a => pure a
      | none => declined s!"a member of block {r.block} has no projection record"

/-- **The key of the constant at a member reference**, as its declaration is
keyed: its role's key if the table binds it, otherwise the input key of the
address it is keyed by (`addressOf`). -/
def Ctx.memberKey (cx : Ctx md) (r : ConstRef Address) : ReadM (CName md) :=
  match cx.roles.names[r]? with
  | some k => pure k
  | none => do
    let a ← cx.addressOf r
    match cx.keys.byAddress[a]? with
    | some k => pure k
    | none =>
      match Mode.addressId? md a with
      | some i => pure (.id i)
      | none => declined s!"a member of block {r.block} is not bound to a role"

/-- The reader's context over `store`, whose records are `records`: the role
bindings of the table `t`, the recursor index over the records `indexed` (by
default `records`) and the keys computed ahead. -/
def contextWith (store : Store) (blob : Address → Option ByteArray) (t : Ix.Kernel.RoleTable)
    (records : Array (Address × Ixon.Constant))
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none)
    (reconstruct : ConstRef Address → Option Address := fun _ => none)
    (indexed : Array (Address × Ixon.Constant) := records) : Ctx md :=
  let roles := bindingsOf store t
  { store, blob, roles, index := buildIndex store indexed, hint, reconstruct,
    keys := keysOf store roles records }

/-- A recursor's level parameters: its block's `blockLps`, behind the
fresh elimination parameter `blockLps.length` for a large eliminator (the
shape `elim :: lps`, `elim` not among `lps`, by which the checker
recognises one). -/
def recLps (large : Bool) (blockLps : List LevelParam) : List LevelParam :=
  if large then blockLps.length :: blockLps else blockLps

/-! ## Expressions -/

/-- A little-endian byte list's natural number, by halves: the low half plus
the high half shifted past it, and Horner's rule below 65 bytes. Horner's rule
over the whole list multiplies an accumulator as long as the result at every
byte, quadratic in the length; by halves the work is quasi-linear.
`naturalOfList_eq` is the specification. -/
def naturalOfList (l : List UInt8) : Nat :=
  if _h : l.length ≤ 64 then l.foldr (fun byte rest => byte.toNat + 256 * rest) 0
  else
    naturalOfList (l.take (l.length / 2)) +
      (naturalOfList (l.drop (l.length / 2)) <<< (8 * (l.length / 2)))
termination_by l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop]
    omega

/-- Little-endian natural-number payload (Ix's `Ingress.natural`):
`bytes.data.foldr (fun byte rest => byte.toNat + 256 * rest) 0`
(`natural_eq_foldr`), computed by halves (`naturalOfList`). -/
def natural (bytes : ByteArray) : Nat :=
  naturalOfList bytes.data.toList

private theorem foldr_append_256 (xs ys : List UInt8) :
    (xs ++ ys).foldr (fun byte rest => byte.toNat + 256 * rest) 0 =
      xs.foldr (fun byte rest => byte.toNat + 256 * rest) 0 +
        256 ^ xs.length * ys.foldr (fun byte rest => byte.toNat + 256 * rest) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, ih, Nat.pow_succ, Nat.mul_add,
      Nat.add_assoc]
    ac_rfl

private theorem naturalOfList_eq_le : ∀ (n : Nat) (l : List UInt8), l.length ≤ n →
    naturalOfList l = l.foldr (fun byte rest => byte.toNat + 256 * rest) 0 := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have h0 : l.length ≤ 64 := by omega
    rw [naturalOfList]; simp only [h0, ↓reduceDIte]
  | succ n ih =>
    intro l hl
    rw [naturalOfList]
    by_cases h : l.length ≤ 64
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have h1 : (l.take (l.length / 2)).length ≤ n := by
        rw [List.length_take]; omega
      have h2 : (l.drop (l.length / 2)).length ≤ n := by
        rw [List.length_drop]; omega
      have hsplit : l.foldr (fun byte rest => byte.toNat + 256 * rest) 0 =
          (l.take (l.length / 2) ++ l.drop (l.length / 2)).foldr
            (fun byte rest => byte.toNat + 256 * rest) 0 := by
        rw [List.take_append_drop]
      have hhalf : (l.take (l.length / 2)).length = l.length / 2 := by
        rw [List.length_take]; omega
      have hpow : (2 : Nat) ^ (8 * (l.length / 2)) = 256 ^ (l.length / 2) :=
        Nat.pow_mul 2 8 (l.length / 2)
      rw [ih _ h1, ih _ h2, Nat.shiftLeft_eq, hsplit, foldr_append_256, hhalf, hpow,
        Nat.mul_comm (256 ^ (l.length / 2))]

/-- **The specification of `naturalOfList`**: Horner's rule, little-endian. -/
theorem naturalOfList_eq (l : List UInt8) :
    naturalOfList l = l.foldr (fun byte rest => byte.toNat + 256 * rest) 0 :=
  naturalOfList_eq_le l.length l (Nat.le_refl _)

/-- **The specification of `natural`**: the little-endian Horner reading of
the blob. -/
theorem natural_eq_foldr (bytes : ByteArray) :
    natural bytes = bytes.data.foldr (fun byte rest => byte.toNat + 256 * rest) 0 := by
  rw [natural, naturalOfList_eq, Array.foldr_toList]

/-- Whether `bytes` is a natural number's one blob, the compiler's (Ix's
`Nat.toBytesLE`): little-endian with no trailing zero byte, and `[0]` for
zero. -/
def canonicalNatural (bytes : ByteArray) : Bool :=
  match bytes.data.toList.getLast? with
  | none => false
  | some last => last != 0 || bytes.size == 1

/-- O(1)-time, O(1)-memory canonical-natural check directly on `ByteArray`,
avoiding the `bytes.data.toList` materialization (`canonicalNatural_eq_fast`). -/
@[noinline] def canonicalNaturalFast (bytes : ByteArray) : Bool :=
  if h : 0 < bytes.size then
    bytes.get (bytes.size - 1) (by omega) != 0 || bytes.size == 1
  else false

@[csimp] theorem canonicalNatural_eq_fast : @canonicalNatural = @canonicalNaturalFast := by
  funext bytes
  unfold canonicalNatural canonicalNaturalFast
  cases bytes with
  | mk arr =>
    by_cases h : 0 < arr.size
    · have hlen : 0 < arr.toList.length := by simpa using h
      have hlast : arr.toList.getLast? = some (arr[arr.size - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        have hlt : arr.toList.length - 1 < arr.toList.length := by omega
        rw [List.getElem?_eq_getElem hlt]
        simp [Array.getElem_toList]
      simp only [ByteArray.size, ByteArray.get, h, ↓reduceDIte, hlast]
    · have h0 : arr.size = 0 := by omega
      have hnil : arr.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
      simp only [ByteArray.size, h, ↓reduceDIte, hnil, List.getLast?_nil]

/-- Little-endian natural number of `bytes[lo..hi)` by Horner's rule, indexed
directly on `ByteArray` without materializing a `List UInt8`. -/
def naturalSliceHorner (bytes : ByteArray) (lo hi : Nat) (hhi : hi ≤ bytes.size) : Nat :=
  if h : lo < hi then
    (bytes.get lo (by omega)).toNat + 256 * naturalSliceHorner bytes (lo + 1) hi hhi
  else 0
termination_by hi - lo

/-- Little-endian natural number of `bytes[lo..hi)` by halves, indexed directly
on `ByteArray` without materializing `List UInt8` or slicing copies.
Recursion depth is at most `⌈log₂(hi - lo)⌉ + 64`. -/
def naturalSlice (bytes : ByteArray) (lo hi : Nat) (hhi : hi ≤ bytes.size) : Nat :=
  if _h : hi - lo ≤ 64 then
    naturalSliceHorner bytes lo hi hhi
  else
    let mid := lo + (hi - lo) / 2
    naturalSlice bytes lo mid (by omega) +
      (naturalSlice bytes mid hi hhi <<< (8 * (mid - lo)))
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Direct `ByteArray` divide-and-conquer natural-number reader (`natural_eq_fast`),
avoiding the 24-byte-per-byte `List UInt8` and `take`/`drop` copies of `naturalOfList`. -/
@[noinline] def naturalFast (bytes : ByteArray) : Nat :=
  naturalSlice bytes 0 bytes.size (Nat.le_refl _)

private theorem drop_take_succ {α : Type} (l : List α) {lo hi : Nat}
    (hlt : lo < hi) (hhi : hi ≤ l.length) :
    (l.drop lo).take (hi - lo) = l[lo] :: (l.drop (lo + 1)).take (hi - (lo + 1)) := by
  have h1 : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons]

private theorem drop_take_split {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (hi - lo) =
      (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) := by
  have hsub : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hsub, List.take_add, List.drop_drop, Nat.add_comm lo (mid - lo), Nat.sub_add_cancel h1]

private theorem naturalSliceHorner_eq (bytes : ByteArray) (hi : Nat) (hhi : hi ≤ bytes.size) :
    ∀ (k lo : Nat), hi - lo ≤ k →
      naturalSliceHorner bytes lo hi hhi =
        ((bytes.data.toList.drop lo).take (hi - lo)).foldr
          (fun byte rest => byte.toNat + 256 * rest) 0 := by
  intro k
  induction k with
  | zero =>
    intro lo hle
    have hnot : ¬ lo < hi := by omega
    have hzero : hi - lo = 0 := by omega
    rw [naturalSliceHorner]
    simp [hnot, hzero]
  | succ k ih =>
    intro lo hle
    rw [naturalSliceHorner]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hlen : hi ≤ bytes.data.toList.length := by
        rw [Array.length_toList]; exact hhi
      rw [drop_take_succ bytes.data.toList hlt hlen, List.foldr_cons, ih (lo + 1) (by omega)]
      simp [ByteArray.get, Array.getElem_toList]
    · have hzero : hi - lo = 0 := by omega
      simp [hlt, hzero]

private theorem naturalSlice_eq (bytes : ByteArray) :
    ∀ (k lo hi : Nat) (hhi : hi ≤ bytes.size), hi - lo ≤ k →
      naturalSlice bytes lo hi hhi =
        ((bytes.data.toList.drop lo).take (hi - lo)).foldr
          (fun byte rest => byte.toNat + 256 * rest) 0 := by
  intro k
  induction k with
  | zero =>
    intro lo hi hhi hle
    have hsmall : hi - lo ≤ 64 := by omega
    rw [naturalSlice]; simp only [hsmall, ↓reduceDIte]
    exact naturalSliceHorner_eq bytes hi hhi (hi - lo) lo (Nat.le_refl _)
  | succ k ih =>
    intro lo hi hhi hle
    rw [naturalSlice]
    by_cases hsmall : hi - lo ≤ 64
    · simp only [hsmall, ↓reduceDIte]
      exact naturalSliceHorner_eq bytes hi hhi (hi - lo) lo (Nat.le_refl _)
    · simp only [hsmall, ↓reduceDIte]
      let mid := lo + (hi - lo) / 2
      have h1 : mid - lo ≤ k := by omega
      have h2 : hi - mid ≤ k := by omega
      have hlo_mid : lo ≤ mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      have hlen : hi ≤ bytes.data.toList.length := by
        rw [Array.length_toList]; exact hhi
      have htake_len : ((bytes.data.toList.drop lo).take (mid - lo)).length = mid - lo := by
        rw [List.length_take, List.length_drop]; omega
      have hpow : (2 : Nat) ^ (8 * (mid - lo)) = 256 ^ (mid - lo) :=
        Nat.pow_mul 2 8 (mid - lo)
      rw [ih lo mid (by omega) h1, ih mid hi hhi h2, Nat.shiftLeft_eq,
        drop_take_split bytes.data.toList hlo_mid hmid_hi, foldr_append_256,
        htake_len, hpow, Nat.mul_comm (256 ^ (mid - lo))]

@[csimp] theorem natural_eq_fast : @natural = @naturalFast := by
  funext bytes
  rw [natural_eq_foldr, naturalFast, naturalSlice_eq bytes bytes.size 0 bytes.size (Nat.le_refl _) (by omega)]
  have hlen : bytes.size = bytes.data.toList.length := (Array.length_toList).symm
  simp only [Nat.sub_zero, List.drop_zero, hlen, List.take_length, Array.foldr_toList]

/-- The exact `ReadM Nat` result of reading the natural-number blob at `a`. -/
def natOfBlob (blob : Address → Option ByteArray) (a : Address) : ReadM Nat :=
  match blob a with
  | none => malformed s!"literal blob {a} is missing"
  | some bytes =>
    if canonicalNatural bytes then pure (natural bytes)
    else malformed "natural literal blob is not canonical"

/-- The exact `ReadM String` result of reading the string blob at `a`. -/
def strOfBlob (blob : Address → Option ByteArray) (a : Address) : ReadM String :=
  match blob a with
  | none => malformed s!"literal blob {a} is missing"
  | some bytes =>
    match String.fromUTF8? bytes with
    | some s => pure s
    | none => malformed "string literal is not valid UTF-8"

/-- Soundness-carrying memo cache of decoded natural-number and string literal blobs,
keyed by blob `Address`, so repeated `.nat` and `.str` occurrences across an expression,
a record, or a stream convert each distinct blob at most once. -/
structure LitCache (blob : Address → Option ByteArray) where
  nats : Std.HashMap Address (ReadM Nat) := {}
  strs : Std.HashMap Address (ReadM String) := {}
  nats_sound : ∀ a r, nats[a]? = some r → r = natOfBlob blob a := by simp
  strs_sound : ∀ a r, strs[a]? = some r → r = strOfBlob blob a := by simp

def LitCache.insertNat (c : LitCache blob) (a : Address) : LitCache blob :=
  if c.nats.contains a then c else
  { c with
    nats := c.nats.insert a (natOfBlob blob a)
    nats_sound := fun a' r' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]
      · exact c.nats_sound a' r' h' }

def LitCache.insertStr (c : LitCache blob) (a : Address) : LitCache blob :=
  if c.strs.contains a then c else
  { c with
    strs := c.strs.insert a (strOfBlob blob a)
    strs_sound := fun a' r' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]
      · exact c.strs_sound a' r' h' }

def LitCache.getNat (c : LitCache blob) (a : Address) : ReadM Nat × LitCache blob :=
  match hm : c.nats[a]? with
  | some r => (r, c)
  | none =>
    let r := natOfBlob blob a
    let c' : LitCache blob := { c with
      nats := c.nats.insert a r
      nats_sound := fun a' r' h' => by
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · next he => cases h'; rw [← beq_iff_eq.mp he]
        · exact c.nats_sound a' r' h' }
    (r, c')

def LitCache.getStr (c : LitCache blob) (a : Address) : ReadM String × LitCache blob :=
  match hm : c.strs[a]? with
  | some r => (r, c)
  | none =>
    let r := strOfBlob blob a
    let c' : LitCache blob := { c with
      strs := c.strs.insert a r
      strs_sound := fun a' r' h' => by
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · next he => cases h'; rw [← beq_iff_eq.mp he]
        · exact c.strs_sound a' r' h' }
    (r, c')

private theorem LitCache.getNat_fst (c : LitCache blob) (a : Address) :
    (c.getNat a).1 = natOfBlob blob a := by
  unfold LitCache.getNat
  split
  · next r hm => exact c.nats_sound a r hm
  · rfl

private theorem LitCache.getStr_fst (c : LitCache blob) (a : Address) :
    (c.getStr a).1 = strOfBlob blob a := by
  unfold LitCache.getStr
  split
  · next r hm => exact c.strs_sound a r hm
  · rfl

/-- Structural node count of an `Ixon.Expr`, for tail-recursive worklist termination. -/
def exprNodes : Ixon.Expr → Nat
  | .prj _ _ v => 1 + exprNodes v
  | .app f a => 1 + exprNodes f + exprNodes a
  | .lam t b => 1 + exprNodes t + exprNodes b
  | .all t b => 1 + exprNodes t + exprNodes b
  | .letE _ _ t v b => 1 + exprNodes t + exprNodes v + exprNodes b
  | _ => 1

def exprListNodes : List Ixon.Expr → Nat
  | [] => 0
  | x :: xs => exprNodes x + exprListNodes xs

private theorem exprNodes_pos (x : Ixon.Expr) : 0 < exprNodes x := by
  cases x <;> simp only [exprNodes] <;> omega

/-- Tail-recursive worklist pre-converting every `.nat` and `.str` literal blob address
referenced in `work`, skipping addresses already in `cache`. -/
def LitCache.addExprs (blob : Address → Option ByteArray) (refs : Array Address)
    (work : List Ixon.Expr) (cache : LitCache blob) : LitCache blob :=
  match work with
  | [] => cache
  | x :: rest =>
    match x with
    | .nat i =>
      let cache := match refs[i.toNat]? with
        | some a => cache.insertNat a
        | none => cache
      addExprs blob refs rest cache
    | .str i =>
      let cache := match refs[i.toNat]? with
        | some a => cache.insertStr a
        | none => cache
      addExprs blob refs rest cache
    | .prj _ _ v => addExprs blob refs (v :: rest) cache
    | .app f a => addExprs blob refs (f :: a :: rest) cache
    | .lam t b => addExprs blob refs (t :: b :: rest) cache
    | .all t b => addExprs blob refs (t :: b :: rest) cache
    | .letE _ _ t v b => addExprs blob refs (t :: v :: b :: rest) cache
    | _ => addExprs blob refs rest cache
termination_by exprListNodes work
decreasing_by
  all_goals
    simp only [exprListNodes, exprNodes]
    first
    | exact Nat.lt_add_of_pos_left (exprNodes_pos _)
    | omega

/-- Top-level expressions of a constant record (sharing entries plus info payloads). -/
def constExprs (c : Ixon.Constant) : List Ixon.Expr :=
  let infoExprs : List Ixon.Expr := match c.info with
    | .defn d => [d.typ, d.value]
    | .axio a => [a.typ]
    | .quot q => [q.typ]
    | .recr r => r.typ :: (r.rules.toList.map (·.rhs))
    | .muts ms => ms.toList.flatMap fun
      | .defn d => [d.typ, d.value]
      | .indc ind => ind.typ :: (ind.ctors.toList.map (·.typ))
      | .recr r => r.typ :: (r.rules.toList.map (·.rhs))
    | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ => []
  c.sharing.toList ++ infoExprs

/-- Pre-convert every distinct `.nat` and `.str` literal blob referenced by `c`,
skipping any address already cached in `cache`. -/
def LitCache.addConst (blob : Address → Option ByteArray) (c : Ixon.Constant)
    (cache : LitCache blob) : LitCache blob :=
  if c.refs.isEmpty then cache
  else addExprs blob c.refs (constExprs c) cache

def convUniv (param : Nat → LevelParam) : Ixon.Univ → CLevel
  | .zero => .zero
  | .succ u => .succ (convUniv param u)
  | .max a b => .max (convUniv param a) (convUniv param b)
  | .imax a b => .imax (convUniv param a) (convUniv param b)
  | .var i => .param (param i.toNat)

/-- A recursor's universe variable `i` is its `i`-th level parameter
(`recLps`); every other member's is the level parameter `i`. -/
def recParam (lps : List LevelParam) (i : Nat) : LevelParam := lps.getD i i

/-- The context of one member's expressions. -/
structure ECx (md : Mode) where
  cx : Ctx md
  src : Ixon.Constant
  /-- the member's universe table, its variables read as level parameters -/
  univs : Array CLevel
  /-- `recur i`: the key of the block's member `i`, `none` outside the block -/
  self : Nat → Option (ReadM (CName md))

def ECx.level (e : ECx md) (i : UInt64) : ReadM CLevel :=
  match e.univs[i.toNat]? with
  | some l => pure l
  | none => malformed "universe table index is out of bounds"

def ECx.levels (e : ECx md) (us : Array UInt64) : ReadM (List CLevel) :=
  us.toList.mapM e.level

/-- The key of the reference at `refs[i]` (`Ctx.keyAt`). -/
def ECx.keyAt (e : ECx md) (i : UInt64) : ReadM (CName md) := do
  let some a := e.src.refs[i.toNat]? | malformed "reference index is out of bounds"
  e.cx.keyAt a

def ECx.blobAt (e : ECx md) (i : UInt64) : ReadM ByteArray := do
  let some a := e.src.refs[i.toNat]? | malformed "literal reference index is out of bounds"
  let some b := e.cx.blob a | malformed s!"literal blob {a} is missing"
  pure b

/-- The natural number whose blob is at `refs[i]`. A blob other than the number's
canonical one (`canonicalNatural`) is refused, so each number has one record
spelling. -/
def ECx.natAt (e : ECx md) (i : UInt64) : ReadM Nat := do
  let bytes ← e.blobAt i
  if canonicalNatural bytes then pure (natural bytes)
  else malformed "natural literal blob is not canonical"

/-- One expression, against the converted sharing entries before it. -/
def convExpr (e : ECx md) (tbl : Array (ReadM (CExpr md))) : Ixon.Expr → ReadM (CExpr md)
  | .var i => pure (Ix.Kernel.Expr.mkBvar i.toNat)
  | .sort i => do pure (.sort (← e.level i))
  | .ref i us => do
    let k ← e.keyAt i
    pure (.const k (← e.levels us))
  | .recur i us => do
    let some n := e.self i.toNat | malformed "recursive reference is outside its block"
    pure (.const (← n) (← e.levels us))
  | .prj i field v => do
    let k ← e.keyAt i
    pure (.proj k field.toNat (← convExpr e tbl v))
  | .str i => do
    let bytes ← e.blobAt i
    let some s := String.fromUTF8? bytes | malformed "string literal is not valid UTF-8"
    pure (.lit (.strVal s))
  | .nat i => do pure (.lit (.natVal (← e.natAt i)))
  | .app f a => do pure (.app (← convExpr e tbl f) (← convExpr e tbl a))
  | .lam t b => do
    pure (.lam (← convExpr e tbl t) (← convExpr e tbl b) BinderMeta.leanNever)
  | .all t b => do
    pure (.forallE (← convExpr e tbl t) (← convExpr e tbl b) BinderMeta.leanNever)
  | .letE nonDep _ t v b => do
    pure (.letE (← convExpr e tbl t) (← convExpr e tbl v) (← convExpr e tbl b) { nonDep })
  | .share i =>
    match tbl[i.toNat]? with
    | some r => r
    | none => malformed "sharing reference is not to an earlier entry"

/-- A member's expression reader: the sharing table is converted once, each
entry against the entries before it (an entry that fails fails only the
expressions that use it). -/
structure MemberReader (md : Mode) where
  ecx : ECx md
  tbl : Array (ReadM (CExpr md))

def MemberReader.mk' (cx : Ctx md) (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) : MemberReader md := Id.run do
  let ecx : ECx md := ⟨cx, src, src.univs.map (convUniv param), self⟩
  let mut tbl : Array (ReadM (CExpr md)) := Array.mkEmpty src.sharing.size
  for entry in src.sharing do
    tbl := tbl.push (convExpr ecx tbl entry)
  return ⟨ecx, tbl⟩

def MemberReader.read (m : MemberReader md) (e : Ixon.Expr) : ReadM (CExpr md) :=
  convExpr m.ecx m.tbl e

/-- Read the natural literal at `refs[i]` via the pre-populated cache `lits`. -/
def ECx.natAtWith (e : ECx md) (lits : LitCache e.cx.blob) (i : UInt64) : ReadM Nat :=
  match e.src.refs[i.toNat]? with
  | none => malformed "literal reference index is out of bounds"
  | some a =>
    match lits.nats[a]? with
    | some r => r
    | none => natOfBlob e.cx.blob a

/-- Read the string literal at `refs[i]` via the pre-populated cache `lits`. -/
def ECx.strAtWith (e : ECx md) (lits : LitCache e.cx.blob) (i : UInt64) : ReadM String :=
  match e.src.refs[i.toNat]? with
  | none => malformed "literal reference index is out of bounds"
  | some a =>
    match lits.strs[a]? with
    | some r => r
    | none => strOfBlob e.cx.blob a

private theorem ECx.natAtWith_eq (e : ECx md) (lits : LitCache e.cx.blob) (i : UInt64) :
    e.natAtWith lits i = e.natAt i := by
  unfold ECx.natAtWith ECx.natAt ECx.blobAt
  cases e.src.refs[i.toNat]? with
  | none => rfl
  | some a =>
    dsimp only
    cases hm : lits.nats[a]? with
    | some r =>
      dsimp only
      rw [lits.nats_sound a r hm]
      unfold natOfBlob
      cases e.cx.blob a <;> rfl
    | none =>
      dsimp only
      unfold natOfBlob
      cases e.cx.blob a <;> rfl

private theorem ECx.strAtWith_eq (e : ECx md) (lits : LitCache e.cx.blob) (i : UInt64) :
    e.strAtWith lits i = (do
      let bytes ← e.blobAt i
      let some s := String.fromUTF8? bytes | malformed "string literal is not valid UTF-8"
      pure s) := by
  unfold ECx.strAtWith ECx.blobAt
  cases e.src.refs[i.toNat]? with
  | none => rfl
  | some a =>
    dsimp only
    cases hm : lits.strs[a]? with
    | some r =>
      dsimp only
      rw [lits.strs_sound a r hm]
      unfold strOfBlob
      cases e.cx.blob a with
      | none => rfl
      | some bytes =>
        simp only [bind, Except.bind, pure, Except.pure]
        cases String.fromUTF8? bytes <;> rfl
    | none =>
      dsimp only
      unfold strOfBlob
      cases e.cx.blob a with
      | none => rfl
      | some bytes =>
        simp only [bind, Except.bind, pure, Except.pure]
        cases String.fromUTF8? bytes <;> rfl

/-- Expression conversion against a pre-populated literal cache `lits`. -/
def convExprWith (e : ECx md) (lits : LitCache e.cx.blob) (tbl : Array (ReadM (CExpr md))) :
    Ixon.Expr → ReadM (CExpr md)
  | .var i => pure (Ix.Kernel.Expr.mkBvar i.toNat)
  | .sort i => do pure (.sort (← e.level i))
  | .ref i us => do
    let k ← e.keyAt i
    pure (.const k (← e.levels us))
  | .recur i us => do
    let some n := e.self i.toNat | malformed "recursive reference is outside its block"
    pure (.const (← n) (← e.levels us))
  | .prj i field v => do
    let k ← e.keyAt i
    pure (.proj k field.toNat (← convExprWith e lits tbl v))
  | .str i => do pure (.lit (.strVal (← e.strAtWith lits i)))
  | .nat i => do pure (.lit (.natVal (← e.natAtWith lits i)))
  | .app f a => do pure (.app (← convExprWith e lits tbl f) (← convExprWith e lits tbl a))
  | .lam t b => do
    pure (.lam (← convExprWith e lits tbl t) (← convExprWith e lits tbl b) BinderMeta.leanNever)
  | .all t b => do
    pure (.forallE (← convExprWith e lits tbl t) (← convExprWith e lits tbl b) BinderMeta.leanNever)
  | .letE nonDep _ t v b => do
    pure (.letE (← convExprWith e lits tbl t) (← convExprWith e lits tbl v)
      (← convExprWith e lits tbl b) { nonDep })
  | .share i =>
    match tbl[i.toNat]? with
    | some r => r
    | none => malformed "sharing reference is not to an earlier entry"

private theorem convExprWith_eq (e : ECx md) (lits : LitCache e.cx.blob)
    (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) :
    convExprWith e lits tbl x = convExpr e tbl x := by
  induction x with
  | var _ | sort _ | ref _ _ | recur _ _ | share _ => rfl
  | prj i field v ih => simp only [convExprWith, convExpr, ih]
  | str i =>
    simp only [convExprWith, convExpr, ECx.strAtWith_eq]
    cases e.blobAt i with
    | error _ => rfl
    | ok bytes =>
      cases h : String.fromUTF8? bytes <;>
        simp [h, bind, Except.bind, pure, Except.pure, malformed, throw, throwThe, MonadExceptOf.throw]
  | nat i => simp only [convExprWith, convExpr, ECx.natAtWith_eq]
  | app f a ihf iha => simp only [convExprWith, convExpr, ihf, iha]
  | lam t b iht ihb => simp only [convExprWith, convExpr, iht, ihb]
  | all t b iht ihb => simp only [convExprWith, convExpr, iht, ihb]
  | letE nonDep _ t v b iht ihv ihb => simp only [convExprWith, convExpr, iht, ihv, ihb]

/-- Single-pass memoized expression conversion (`convExpr_eq_fast`), lazily caching
each distinct `.nat` and `.str` literal blob address on first occurrence. -/
def convExprMemo (e : ECx md) (tbl : Array (ReadM (CExpr md))) :
    Ixon.Expr → LitCache e.cx.blob → ReadM (CExpr md) × LitCache e.cx.blob
  | .var i, lits => (pure (Ix.Kernel.Expr.mkBvar i.toNat), lits)
  | .sort i, lits => ((do pure (.sort (← e.level i))), lits)
  | .ref i us, lits => ((do let k ← e.keyAt i; pure (.const k (← e.levels us))), lits)
  | .recur i us, lits =>
    ((do let some n := e.self i.toNat | malformed "recursive reference is outside its block"
         pure (.const (← n) (← e.levels us))), lits)
  | .prj i field v, lits =>
    match e.keyAt i with
    | .error err => (.error err, lits)
    | .ok k =>
      let (rv, lits) := convExprMemo e tbl v lits
      ((do pure (.proj k field.toNat (← rv))), lits)
  | .str i, lits =>
    match e.src.refs[i.toNat]? with
    | none => (malformed "literal reference index is out of bounds", lits)
    | some a =>
      let (rs, lits) := lits.getStr a
      ((do pure (.lit (.strVal (← rs)))), lits)
  | .nat i, lits =>
    match e.src.refs[i.toNat]? with
    | none => (malformed "literal reference index is out of bounds", lits)
    | some a =>
      let (rn, lits) := lits.getNat a
      ((do pure (.lit (.natVal (← rn)))), lits)
  | .app f a, lits =>
    let (rf, lits) := convExprMemo e tbl f lits
    match rf with
    | .error err => (.error err, lits)
    | .ok vf =>
      let (ra, lits) := convExprMemo e tbl a lits
      ((do pure (.app vf (← ra))), lits)
  | .lam t b, lits =>
    let (rt, lits) := convExprMemo e tbl t lits
    match rt with
    | .error err => (.error err, lits)
    | .ok vt =>
      let (rb, lits) := convExprMemo e tbl b lits
      ((do pure (.lam vt (← rb) BinderMeta.leanNever)), lits)
  | .all t b, lits =>
    let (rt, lits) := convExprMemo e tbl t lits
    match rt with
    | .error err => (.error err, lits)
    | .ok vt =>
      let (rb, lits) := convExprMemo e tbl b lits
      ((do pure (.forallE vt (← rb) BinderMeta.leanNever)), lits)
  | .letE nonDep _ t v b, lits =>
    let (rt, lits) := convExprMemo e tbl t lits
    match rt with
    | .error err => (.error err, lits)
    | .ok vt =>
      let (rv, lits) := convExprMemo e tbl v lits
      match rv with
      | .error err => (.error err, lits)
      | .ok vv =>
        let (rb, lits) := convExprMemo e tbl b lits
        ((do pure (.letE vt vv (← rb) { nonDep })), lits)
  | .share i, lits =>
    (match tbl[i.toNat]? with
     | some r => r
     | none => malformed "sharing reference is not to an earlier entry", lits)

private theorem convExprMemo_fst (e : ECx md) (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) :
    ∀ lits, (convExprMemo e tbl x lits).1 = convExpr e tbl x := by
  induction x with
  | var _ | sort _ | ref _ _ | recur _ _ | share _ => intro _; rfl
  | prj i field v ih =>
    intro lits
    simp only [convExprMemo, convExpr]
    cases e.keyAt i with
    | error _ => rfl
    | ok k =>
      dsimp only
      rw [← ih lits]
      rfl
  | str i =>
    intro lits
    simp only [convExprMemo, convExpr, ECx.blobAt]
    cases e.src.refs[i.toNat]? with
    | none => rfl
    | some a =>
      dsimp only
      rw [LitCache.getStr_fst]
      unfold strOfBlob
      cases e.cx.blob a with
      | none => rfl
      | some bytes =>
        cases h : String.fromUTF8? bytes <;>
          simp [h, bind, Except.bind, pure, Except.pure, malformed, throw, throwThe, MonadExceptOf.throw]
  | nat i =>
    intro lits
    simp only [convExprMemo, convExpr, ECx.natAt, ECx.blobAt]
    cases e.src.refs[i.toNat]? with
    | none => rfl
    | some a =>
      dsimp only
      rw [LitCache.getNat_fst]
      unfold natOfBlob
      cases e.cx.blob a with
      | none => rfl
      | some bytes => cases canonicalNatural bytes <;> rfl
  | app f a ihf iha =>
    intro lits
    simp only [convExprMemo, convExpr]
    rw [← ihf lits]
    cases h : (convExprMemo e tbl f lits).1 with
    | error _ => rfl
    | ok vf =>
      dsimp only
      rw [← iha (convExprMemo e tbl f lits).2]
      rfl
  | lam t b iht ihb =>
    intro lits
    simp only [convExprMemo, convExpr]
    rw [← iht lits]
    cases h : (convExprMemo e tbl t lits).1 with
    | error _ => rfl
    | ok vt =>
      dsimp only
      rw [← ihb (convExprMemo e tbl t lits).2]
      rfl
  | all t b iht ihb =>
    intro lits
    simp only [convExprMemo, convExpr]
    rw [← iht lits]
    cases h : (convExprMemo e tbl t lits).1 with
    | error _ => rfl
    | ok vt =>
      dsimp only
      rw [← ihb (convExprMemo e tbl t lits).2]
      rfl
  | letE nonDep _ t v b iht ihv ihb =>
    intro lits
    simp only [convExprMemo, convExpr]
    rw [← iht lits]
    cases h1 : (convExprMemo e tbl t lits).1 with
    | error _ => rfl
    | ok vt =>
      dsimp only
      rw [← ihv (convExprMemo e tbl t lits).2]
      cases h2 : (convExprMemo e tbl v (convExprMemo e tbl t lits).2).1 with
      | error _ => rfl
      | ok vv =>
        dsimp only
        rw [← ihb (convExprMemo e tbl v (convExprMemo e tbl t lits).2).2]
        rfl

/-- Compiled replacement for `convExpr` that memoizes repeated `.nat` and `.str`
literal conversions within the expression (`convExpr_eq_fast`). -/
@[noinline] def convExprFast (e : ECx md) (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) :
    ReadM (CExpr md) :=
  (convExprMemo e tbl x {}).1

@[csimp] theorem convExpr_eq_fast : @convExpr = @convExprFast := by
  funext md e tbl x
  exact (convExprMemo_fst e tbl x {}).symm

/-- Build a `MemberReader` using a pre-populated literal cache `lits`. -/
def MemberReader.mk'With (cx : Ctx md) (lits : LitCache cx.blob) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md))) : MemberReader md :=
  let ecx : ECx md := ⟨cx, src, src.univs.map (convUniv param), self⟩
  ⟨ecx, src.sharing.foldl (fun tbl entry => tbl.push (convExprWith ecx lits tbl entry))
    (Array.mkEmpty src.sharing.size)⟩

def MemberReader.readWith (m : MemberReader md) (lits : LitCache m.ecx.cx.blob)
    (e : Ixon.Expr) : ReadM (CExpr md) :=
  convExprWith m.ecx lits m.tbl e

private theorem list_forIn_id_yield_eq_foldl (l : List α) (f : β → α → β) :
    ∀ init, (forIn (m := Id) l init fun a b => ForInStep.yield (f b a)) = l.foldl f init := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro init
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (f init x)

private theorem array_forIn_id_yield_eq_foldl (arr : Array α) (init : β) (f : β → α → β) :
    (forIn (m := Id) arr init fun a b => ForInStep.yield (f b a)) = arr.foldl f init := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact list_forIn_id_yield_eq_foldl arr.toList f init

private theorem MemberReader.mk'With_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) :
    MemberReader.mk'With cx lits src param self = MemberReader.mk' cx src param self := by
  simp only [MemberReader.mk'With, MemberReader.mk', Id.run, bind, pure,
    array_forIn_id_yield_eq_foldl, convExprWith_eq]

private theorem MemberReader.readWith_eq (m : MemberReader md) (lits : LitCache m.ecx.cx.blob)
    (e : Ixon.Expr) : m.readWith lits e = m.read e :=
  convExprWith_eq m.ecx lits m.tbl e

private theorem MemberReader.mk'With_readWith_eq (cx : Ctx md) (lits lits' : LitCache cx.blob)
    (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (e : Ixon.Expr) :
    (MemberReader.mk'With cx lits src param self).readWith lits' e =
      (MemberReader.mk' cx src param self).read e :=
  (MemberReader.readWith_eq (MemberReader.mk'With cx lits src param self) lits' e).trans
    (congrArg (·.read e) (MemberReader.mk'With_eq cx lits src param self))

def mk'MemoLoop (ecx : ECx md) :
    List Ixon.Expr → Array (ReadM (CExpr md)) → LitCache ecx.cx.blob → Array (ReadM (CExpr md))
  | [], tbl, _ => tbl
  | entry :: rest, tbl, lits =>
    let (r, lits) := convExprMemo ecx tbl entry lits
    mk'MemoLoop ecx rest (tbl.push r) lits

private theorem mk'MemoLoop_eq (ecx : ECx md) (entries : List Ixon.Expr) :
    ∀ tbl lits, mk'MemoLoop ecx entries tbl lits =
      entries.foldl (fun t entry => t.push (convExpr ecx t entry)) tbl := by
  induction entries with
  | nil => intro _ _; rfl
  | cons entry rest ih =>
    intro tbl lits
    simp only [mk'MemoLoop, List.foldl_cons, convExprMemo_fst]
    exact ih _ _

/-- Compiled replacement for `MemberReader.mk'` that shares one literal cache across
every sharing-table entry (`MemberReader.mk'_eq_fast`). -/
@[noinline] def MemberReader.mk'Fast (cx : Ctx md) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md))) : MemberReader md :=
  let ecx : ECx md := ⟨cx, src, src.univs.map (convUniv param), self⟩
  ⟨ecx, mk'MemoLoop ecx src.sharing.toList (Array.mkEmpty src.sharing.size) {}⟩

@[csimp] theorem MemberReader.mk'_eq_fast : @MemberReader.mk' = @MemberReader.mk'Fast := by
  funext md cx src param self
  simp only [MemberReader.mk', MemberReader.mk'Fast, Id.run, bind, pure,
    array_forIn_id_yield_eq_foldl, mk'MemoLoop_eq, Array.foldl_toList]

/-! ## The reader's state

What the in-process modeller and the projection rewrite read about the
declarations before the current one (upstream con-leche's `StateD`, minus
the NDJSON tables). -/

structure State (md : Mode) where
  constTypes : Std.HashMap (CName md) (List LevelParam × CExpr md) := {}
  heights : Std.HashMap (CName md) Nat := {}
  indBlocks : Std.HashMap (CName md) (Ix.Kernel.Frontend.InModel.BlockRec md) := {}
  projOwners : Std.HashMap (CName md) (Ix.Kernel.Frontend.ProjRecOwner md) := {}
  projLevels : Std.HashMap (CName md) CLevel := {}
  /-- projection functions rewritten to recursor form, and the records the
  modeller generated (counts, for the drivers' receipts) -/
  projRewrites : Nat := 0
  generated : Nat := 0
  /-- the definitions' level parameters and values, by name: the modeller reads
  a former declared at a definition at its unfolding (`InModel.readFormer`) -/
  defValues : Std.HashMap (CName md) (List LevelParam × CExpr md) := {}
  deriving Inhabited

/-- Record a declaration's constants (`ExportC.noteDecl`), and a definition's value. -/
def State.note (st : State md) (d : CDecl md) : State md :=
  let st := match d with
    | .defnDecl cv v _ => { st with defValues := st.defValues.insert cv.name (cv.levelParams, v) }
    | _ => st
  let cvs : List (CName md × List LevelParam × CExpr md × Option Nat) := match d with
    | .axiomDecl cv => [(cv.name, cv.levelParams, cv.type, none)]
    | .defnDecl cv _ h =>
      [(cv.name, cv.levelParams, cv.type, some (Ix.Kernel.Frontend.InModel.hintHeight h))]
    | .thmDecl cv _ => [(cv.name, cv.levelParams, cv.type, none)]
    | .opaqueDecl cv _ => [(cv.name, cv.levelParams, cv.type, none)]
    | .basisDecl k => k.decls.map fun ci =>
      (ci.toConstantVal.name, ci.toConstantVal.levelParams, ci.toConstantVal.type, none)
    | .quotDecl _ cv => [(cv.name, cv.levelParams, cv.type, none)]
    | .indDecl block _ => block.map fun ci =>
      (ci.toConstantVal.name, ci.toConstantVal.levelParams, ci.toConstantVal.type, none)
  cvs.foldl (fun st (n, lps, ty, h) =>
    { st with
      constTypes := st.constTypes.insert n (lps, ty)
      heights := match h with | some h => st.heights.insert n h | none => st.heights }) st

/-- A generated record: noted, and an artifact `T._model.proj_i.iota` (a
constructor-reduction theorem, `auxKey _ .projIota`) registers its field
sort for the projection rewrite (`ExportC.pushGenD`/`noteProjIota`), under
its key, where `projRewrite` looks it up. -/
def State.noteGenerated (st : State md) (d : CDecl md) : State md :=
  let st := match d with
    | .thmDecl cv _ =>
      if cv.name.isProjIota then
        match Ix.Kernel.Frontend.projIotaLevel cv.type with
        | some l => { st with projLevels := st.projLevels.insert cv.name l }
        | none => st
      else st
    | _ => st
  { st.note d with generated := st.generated + 1 }

/-- The projection-function rewrite at a definition or theorem record
(`ExportC.projRewriteD`). -/
def projRewrite (st : State md) (cv : CVal md) (value : CExpr md) : Option (CExpr md) := do
  let .proj T i (.bvar 0) := Ix.Kernel.Frontend.lamBody value | none
  let o ← st.projOwners[T]?
  guard (cv.levelParams == o.lps)
  let l ← st.projLevels[Ix.Kernel.Frontend.projIotaName T i]?
  Ix.Kernel.Frontend.projRecValue o l cv.type value i

/-! ## Records -/

/-- **What the `.ixe`'s metadata says of a key** (`.meta`'s display):
every Lean name of the constant (an alias fiber has several),
and its level parameters' names, by position. -/
structure Display where
  names : List Ix.Kernel.Name := []
  levelNames : List Ix.Kernel.Name := []
  deriving Repr, Inhabited, DecidableEq

/-! ### Rendering per mode

A failure names constants by their keys (`CheckError md`), and a renderer
spells them. `.anon` spells a key as `Key.toName` does (an address as `#` and
its first twelve hexadecimal digits), `.source` as its Lean name (the same
function), and `.meta` by the display table the meta reader builds from the
`.ixe`'s metadata (`spellWith`). Renderers run outside the checker. -/

/-- **A display table**: what the metadata says of each key it names, with
the record address the key is read at. -/
abbrev DisplayTable (md : Mode) := Std.HashMap (CName md) (Display × Address)

/-- **The `.meta` renderer**: a key the table knows spells as its Lean names
(every name of an alias fiber, `a | b`) and the first eight hexadecimal
digits of its address, `Nat.add@a1b2c3d4`; a derived key as its base's
spelling with its shape's suffix (`Nat.add@a1b2c3d4._model`); any other key
as `Key.toName` spells it. -/
def spellWith (table : DisplayTable md) (k : CName md) : String :=
  match table[k]? with
  | some (d, a) =>
    if d.names.isEmpty then toString k
    else " | ".intercalate (d.names.map toString) ++ "@" ++ (hexOfBytes a.hash).take 8
  | none =>
    match k with
    | .aux b d => spellWith table b ++ "." ++ toString (d.spell .anonymous)
    | _ => toString k

/-- The result of reading one record: its declarations in fold order (the
modeller's generated records first), and what the reader's state learns
from it. The state is updated only by `State.commit`, after the record:
reading never modifies it, so a driver threads it uniquely.

In `.meta` it also carries the display of the keys it declares (`display`),
which the meta reader fills from the `.ixe`'s metadata; elsewhere that field
is `()`. Only the declarations reach the checker, so no checker code can read
display (`IxCK/Kernel/Audit/Display.lean`). -/
structure Read (md : Mode) where
  decls : Array (CDecl md) := #[]
  /-- how many of `decls` (at the front) the modeller generated -/
  generated : Nat := 0
  /-- structure-like owners the projection rewrite serves -/
  owners : List (Ix.Kernel.Frontend.ProjRecOwner md) := []
  /-- the block, by member name, for the modeller's nested rung -/
  blocks : List (CName md × Ix.Kernel.Frontend.InModel.BlockRec md) := []
  /-- projection functions rewritten -/
  projRewrites : Nat := 0
  /-- display (`.meta` only): what the metadata says of the keys the record
  declares -/
  display : md.D (List (CName md × Display)) := Mode.D.none
  /-- each inductive block's stored records (`storedBlockRecords`), keyed by the
  block's first member -/
  records : List (CName md × Ix.Kernel.BlockRecords md) := []

/-- The state after a record (in `ExportC.installIndD`'s order: owners,
block, generated records, the record's own declarations). -/
def State.commit (st : State md) (r : Read md) : State md := Id.run do
  let mut st := st
  for o in r.owners do st := { st with projOwners := st.projOwners.insert o.T o }
  for (n, b) in r.blocks do st := { st with indBlocks := st.indBlocks.insert n b }
  for (d, i) in r.decls.zipIdx do
    st := if i < r.generated then st.noteGenerated d else st.note d
  return { st with projRewrites := st.projRewrites + r.projRewrites }

/-- The keys a reader state holds an entry at. -/
def State.keys (st : State md) : List (CName md) :=
  st.constTypes.keys ++ st.heights.keys ++ st.indBlocks.keys ++ st.projOwners.keys ++
    st.projLevels.keys

/-- Two reader states hold the same entries at `k`: declared type, definitional height,
parsed block, projection owner and projection level. -/
def State.SameAt (a b : State md) (k : CName md) : Prop :=
  a.constTypes[k]? = b.constTypes[k]? ∧ a.heights[k]? = b.heights[k]? ∧
    a.indBlocks[k]? = b.indBlocks[k]? ∧ a.projOwners[k]? = b.projOwners[k]? ∧
    a.projLevels[k]? = b.projLevels[k]?

instance (a b : State md) (k : CName md) : Decidable (a.SameAt b k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- **The reader state `fin` keeps the prelude state `pre`'s entries** (decided): at
every key `pre` holds an entry at, `fin` holds exactly `pre`'s entries
(`State.keepsPrelude_iff`). This compares the final state of a stream's
reading with its initial prelude state. Preservation at every earlier state
requires a separate argument about the compiled stream's writes; it does not
follow from this final-state check alone. -/
def State.keepsPrelude (pre fin : State md) : Bool :=
  pre.keys.all fun k => decide (fin.SameAt pre k)

theorem State.keepsPrelude_iff {pre fin : State md} :
    State.keepsPrelude pre fin = true ↔ ∀ k ∈ pre.keys, fin.SameAt pre k := by
  simp [State.keepsPrelude, List.all_eq_true]

/-- The syntactic Π-telescope length (`ExportC.indPiTeleLen`). -/
def piTeleLen : CExpr md → Nat
  | .forallE _ b _ => piTeleLen b + 1
  | _ => 0

def safetyWord : Ix.DefinitionSafety → String
  | .unsaf => "unsafe"
  | .part => "partial"
  | .safe => "safe"

/-- The safety policy of a definition (`ExportC.processLineCoreD`) of a kind
and a safety: a definition that is not safe, and an unsafe opaque, decline;
the reason. -/
def safetyDeclineOf (kind : Ix.DefKind) (safety : Ix.DefinitionSafety) : Option String :=
  match kind with
  | .defn => if safety == .safe then none else some s!"definition with safety '{safetyWord safety}'"
  | .opaq => if safety == .unsaf then some "unsafe opaque declaration" else none
  | .thm => none

/-- The safety policy of a definition record. The same for a singleton and
for every member of a block. -/
def safetyDecline (d : Ixon.Definition) : Option String :=
  safetyDeclineOf d.kind d.safety

/-- A definition's declaration from its header `cv` and its value's reading,
and whether the projection rewrite applied: the record-agnostic half of
`readDefinition`, which every front end lowers through. `hint` is the host's
hint; without one a definition gets the height rule's, over `heights`. -/
def lowerDefinition (hint : Option Ix.Kernel.ReducibilityHint) (st : State md)
    (heights : CName md → Nat) (cv : CVal md) (value : CExpr md) (kind : Ix.DefKind)
    (safety : Ix.DefinitionSafety) : ReadM (CDecl md × Bool) := do
  let rewritten := projRewrite st cv value
  let value' := rewritten.getD value
  if let some why := safetyDeclineOf kind safety then declined why
  let decl := match kind with
    | .defn =>
      let hint := hint.getD (Ix.Kernel.Frontend.InModel.hintFor heights value')
      Ix.Kernel.Declaration.defnDecl cv value' hint
    | .thm => Ix.Kernel.Declaration.thmDecl cv value'
    | .opaq => Ix.Kernel.Declaration.opaqueDecl cv value
  pure (decl, rewritten.isSome && kind != .opaq)

/-- A definition member: its declaration (`ExportC.processLineCoreD`), and
whether the projection rewrite applied. `heights` are the definitional
heights so far (the block's earlier members included). -/
def readDefinition (cx : Ctx md) (st : State md) (heights : CName md → Nat) (ref : ConstRef Address)
    (lps : List LevelParam) (mr : MemberReader md) (d : Ixon.Definition) : ReadM (CDecl md × Bool) := do
  let name ← cx.memberKey ref
  let cv : CVal md := ⟨name, lps, ← mr.read d.typ⟩
  let value ← mr.read d.value
  lowerDefinition (cx.hint ref) st heights cv value d.kind d.safety

/-- The members of a definition block that member `i`'s expressions name by
`recur`. -/
def recurDeps (c : Ixon.Constant) (d : Ixon.Definition) : Std.HashSet Nat := Id.run do
  -- per sharing entry, the recur targets it reaches
  let mut shared : Array (Std.HashSet Nat) := #[]
  for entry in c.sharing do
    shared := shared.push (go shared {} entry)
  return go shared (go shared {} d.typ) d.value
where
  go (shared : Array (Std.HashSet Nat)) (acc : Std.HashSet Nat) : Ixon.Expr → Std.HashSet Nat
    | .recur i _ => acc.insert i.toNat
    | .prj _ _ v => go shared acc v
    | .app f a => go shared (go shared acc f) a
    | .lam t b => go shared (go shared acc t) b
    | .all t b => go shared (go shared acc t) b
    | .letE _ _ t v b => go shared (go shared (go shared acc t) v) b
    | .share i => (shared[i.toNat]?.getD {}).fold (·.insert ·) acc
    | _ => acc

/-- A definition block's members in an order where each follows the members
it references; `none` on a cycle. A member may name itself: the checker then
checks its value in the environment before the member is added
(`checkDefnVal`), where the reference does not resolve. -/
def defOrder (deps : Array (Std.HashSet Nat)) : Option (Array Nat) := Id.run do
  let n := deps.size
  let mut done : Array Bool := Array.replicate n false
  let mut out : Array Nat := #[]
  for _ in [0:n] do
    let mut progressed := false
    for i in [0:n] do
      if !done[i]! && (deps[i]!).toList.all (fun j => j == i || j ≥ n || done[j]!) then
        done := done.set! i true
        out := out.push i
        progressed := true
    if out.size == n then return some out
    unless progressed do return none
  return if out.size == n then some out else none

/-- A recursor's declared counts. -/
structure RecCounts where
  params : Nat
  motives : Nat
  minors : Nat
  indices : Nat
  k : Bool
  /-- the motive it eliminates, where the front end knows it (the reader by
  the recursor's type, the Lean ingress by the recursor's name) -/
  motive : Option Nat

/-- An inductive block as a front end reads it, before lowering: the block's
declared parameter count; its types in motive order, each with its declared
parameter and index counts; its constructors in the block's order, each with
its parameter and field counts, and their names per type; its recursors in
motive order, each with its declared counts and its rules. -/
structure BlockRead (md : Mode) where
  numParams : Nat
  types : Array (CVal md × Nat × Nat)
  ctors : Array (CVal md × Nat × Nat)
  ctorNames : Array (List (CName md))
  recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md))

/-- One step of `firstRepeatedKey`: the repeat found so far, if any, and the
keys seen before it. -/
def firstRepeatedKeyStep (acc : Option (CName md) × Std.HashSet (CName md)) (k : CName md) :
    Option (CName md) × Std.HashSet (CName md) :=
  match acc.1 with
  | some _ => acc
  | none => if acc.2.contains k then (some k, acc.2) else (none, acc.2.insert k)

/-- The first key that `ks` lists a second time, if any. -/
def firstRepeatedKey (ks : List (CName md)) : Option (CName md) :=
  (ks.foldl firstRepeatedKeyStep (none, {})).1

/-- An inductive block's declarations, before their names are compared
(`lowerInductive`): one `indDecl`, preceded by the modeller's records for a
nested or mutual block (`ExportC.validateIndD` and `installIndD`). -/
def lowerInductiveDecls (st : State md) (rb : BlockRead md) : ReadM (Read md) := do
  let ⟨nPd, types, ctors, ctorNames, recs⟩ := rb
  -- the stream's own consistency checks (`validateIndD`)
  let nTypes := types.size
  let nCtors := ctors.size
  let numNested := match recs[0]? with
    | some (_, r, _) => r.motives - nTypes
    | none => 0
  let nested := numNested != 0
  let kExpected? : Option Bool :=
    match types.toList, ctorNames.toList, ctors.toList with
    | [(ty, _, _)], [[_]], [(_, _, nF)] =>
      match ty.type.piResult with
      | .sort s => some (nF == 0 && Ix.Kernel.Level.isZero s)
      | _ => none
    | _, _, _ => some false
  if nested then
    -- a nested block is never K-like: its auxiliary block has two or more types
    for (cv, r, _) in recs do
      if r.k then malformed s!"recursor {cv.name} of a nested block declares k := true"
  else
    for (cv, r, _) in recs do
      unless r.params == nPd do
        malformed s!"recursor {cv.name} declares {r.params} parameters; the block declares {nPd}"
      unless r.motives == nTypes do
        malformed s!"recursor {cv.name} declares {r.motives} motives; the block has {nTypes} types"
      unless r.minors == nCtors do
        malformed s!"recursor {cv.name} declares {r.minors} minor premises; the block has {nCtors} constructors"
      if let some kE := kExpected? then
        unless r.k == kE do
          malformed s!"recursor {cv.name} declares k := {r.k}; the generated recursor is{if kE then "" else " not"} K-like"
      -- the recursor of motive `m` eliminates the block's type `m` (SP3 D8)
      if let some m := r.motive then
        if let some (ty, _, _) := types[m]? then
          if let some n := ty.type.piSortTeleLen? then
            unless nPd + r.indices == n do
              malformed s!"recursor {cv.name} declares {r.indices} indices; {ty.name} has {n - nPd}"
  -- the block's constants
  let typeInfos : List (CInfo md) := types.toList.map fun (cv, _, _) => .indInfo cv {}
  let ctorInfos : List (CInfo md) := ctors.toList.map fun (cv, nP, nF) => .ctorInfo cv nP nF
  let recInfos : List (CInfo md) := recs.toList.map fun (cv, r, rules) =>
    .recInfo cv (r.params + r.motives + r.minors + r.indices) (r.params + r.motives + r.minors) rules
  let block := typeInfos ++ ctorInfos ++ recInfos
  -- shape flags the export carries and Ixon does not: recursive and
  -- reflexive occurrences, read off the constructors' field domains
  let memberNames := types.toList.map (·.1.name)
  let fieldDoms := ctors.toList.flatMap fun (cv, _, _) =>
    (Ix.Kernel.Frontend.stripPisAll cv.type).1.map (·.1)
  let isRec := fieldDoms.any fun d => memberNames.any (Ix.Kernel.Frontend.occursConstFast · d)
  let isReflexive := fieldDoms.any fun d =>
    let (bs, body) := Ix.Kernel.Frontend.stripPisAll d
    !bs.isEmpty && memberNames.any (Ix.Kernel.Frontend.headIs · body)
  -- the projection rewrite's owners (`registerProjOwners`)
  let ownerTypes := types.toList.zip ctorNames.toList |>.map fun ((cv, nP, nIdx), cs) =>
    (cv.name, cv.levelParams, cv.type, nP, nIdx, cs, isRec)
  let ownerCtors := ctors.toList.map fun (cv, _, nF) => (cv.name, nF, cv.type)
  let ownerRecs := recs.toList.map fun (cv, r, _) =>
    (cv.name, cv.levelParams, cv.type, r.motives, r.minors)
  let owners := Ix.Kernel.Frontend.projRecOwners block ownerTypes ownerCtors ownerRecs
  -- the in-process modeller
  let b : Ix.Kernel.Frontend.InModel.BlockRec md :=
    ⟨types.toList.zip ctorNames.toList |>.map fun ((cv, nP, nIdx), cs) =>
        { cv, nP, nIdx, ctors := cs, isRec, isReflexive, numNested },
     ctors.toList.map fun (cv, nP, nF) => { cv, nP, nF },
     recs.toList.map fun (cv, r, rules) =>
       { cv, nP := r.params, nM := r.motives, nm := r.minors, nI := r.indices, rules }⟩
  let blocks := b.types.map (·.cv.name, b)
  let decl := Ix.Kernel.Declaration.indDecl block nPd
  if Ix.Kernel.Frontend.InModel.wants b then
    -- the block's own members are visible to the nested rung, as in the
    -- decoder (`installIndD` registers the block before generating)
    let ctx : Ix.Kernel.Frontend.InModel.Ctx md :=
      ⟨fun n => st.constTypes[n]?, fun n => st.heights.getD n 0,
       fun n => if memberNames.contains n then some b else st.indBlocks[n]?,
       Ix.Kernel.Frontend.InModel.valuesOff fun n => st.defValues[n]?⟩
    match Ix.Kernel.Frontend.InModel.generate ctx b with
    | .error why => declined s!"in-process model of {(types[0]?.map (toString ·.1.name)).getD "[anonymous]"}: {why}"
    | .ok gen => pure { decls := gen.toArray.push decl, generated := gen.length, owners, blocks }
  else
    pure { decls := #[decl], owners, blocks }

/-- **An inductive block's declarations** (`lowerInductiveDecls`), declined
when they declare a name twice, within one declaration or across two. No
well-formed block repeats a name, and the checker refuses one that does; but
quotient Source's collapse (`Ix.LeanIngress.collapseRead`) keeps or drops
each declaration by the names it declares, and would drop a repeated
declaration silently, so the read refuses it first. The record-agnostic half
of `readInductive`, which every front end lowers through. -/
def lowerInductive (st : State md) (rb : BlockRead md) : ReadM (Read md) := do
  let r ← lowerInductiveDecls st rb
  if let some k := firstRepeatedKey (r.decls.toList.flatMap (·.names)) then
    declined s!"inductive block {(rb.types[0]?.map (toString ·.1.name)).getD "[anonymous]"} declares {k} twice"
  pure r

/-- An inductive block's bare declaration, without running the in-process modeller:
`lowerInductiveDecls`'s consistency checks and block assembly, emitting only `#[decl]`. -/
def lowerInductiveDeclsBare (rb : BlockRead md) : ReadM (Read md) := do
  let ⟨nPd, types, ctors, ctorNames, recs⟩ := rb
  let nTypes := types.size
  let nCtors := ctors.size
  let numNested := match recs[0]? with
    | some (_, r, _) => r.motives - nTypes
    | none => 0
  let nested := numNested != 0
  let kExpected? : Option Bool :=
    match types.toList, ctorNames.toList, ctors.toList with
    | [(ty, _, _)], [[_]], [(_, _, nF)] =>
      match ty.type.piResult with
      | .sort s => some (nF == 0 && Ix.Kernel.Level.isZero s)
      | _ => none
    | _, _, _ => some false
  if nested then
    for (cv, r, _) in recs do
      if r.k then malformed s!"recursor {cv.name} of a nested block declares k := true"
  else
    for (cv, r, _) in recs do
      unless r.params == nPd do
        malformed s!"recursor {cv.name} declares {r.params} parameters; the block declares {nPd}"
      unless r.motives == nTypes do
        malformed s!"recursor {cv.name} declares {r.motives} motives; the block has {nTypes} types"
      unless r.minors == nCtors do
        malformed s!"recursor {cv.name} declares {r.minors} minor premises; the block has {nCtors} constructors"
      if let some kE := kExpected? then
        unless r.k == kE do
          malformed s!"recursor {cv.name} declares k := {r.k}; the generated recursor is{if kE then "" else " not"} K-like"
      if let some m := r.motive then
        if let some (ty, _, _) := types[m]? then
          if let some n := ty.type.piSortTeleLen? then
            unless nPd + r.indices == n do
              malformed s!"recursor {cv.name} declares {r.indices} indices; {ty.name} has {n - nPd}"
  let typeInfos : List (CInfo md) := types.toList.map fun (cv, _, _) => .indInfo cv {}
  let ctorInfos : List (CInfo md) := ctors.toList.map fun (cv, nP, nF) => .ctorInfo cv nP nF
  let recInfos : List (CInfo md) := recs.toList.map fun (cv, r, rules) =>
    .recInfo cv (r.params + r.motives + r.minors + r.indices) (r.params + r.motives + r.minors) rules
  let block := typeInfos ++ ctorInfos ++ recInfos
  let memberNames := types.toList.map (·.1.name)
  let fieldDoms := ctors.toList.flatMap fun (cv, _, _) =>
    (Ix.Kernel.Frontend.stripPisAll cv.type).1.map (·.1)
  let isRec := fieldDoms.any fun d => memberNames.any (Ix.Kernel.Frontend.occursConstFast · d)
  let isReflexive := fieldDoms.any fun d =>
    let (bs, body) := Ix.Kernel.Frontend.stripPisAll d
    !bs.isEmpty && memberNames.any (Ix.Kernel.Frontend.headIs · body)
  let ownerTypes := types.toList.zip ctorNames.toList |>.map fun ((cv, nP, nIdx), cs) =>
    (cv.name, cv.levelParams, cv.type, nP, nIdx, cs, isRec)
  let ownerCtors := ctors.toList.map fun (cv, _, nF) => (cv.name, nF, cv.type)
  let ownerRecs := recs.toList.map fun (cv, r, _) =>
    (cv.name, cv.levelParams, cv.type, r.motives, r.minors)
  let owners := Ix.Kernel.Frontend.projRecOwners block ownerTypes ownerCtors ownerRecs
  let b : Ix.Kernel.Frontend.InModel.BlockRec md :=
    ⟨types.toList.zip ctorNames.toList |>.map fun ((cv, nP, nIdx), cs) =>
        { cv, nP, nIdx, ctors := cs, isRec, isReflexive, numNested },
     ctors.toList.map fun (cv, nP, nF) => { cv, nP, nF },
     recs.toList.map fun (cv, r, rules) =>
       { cv, nP := r.params, nM := r.motives, nm := r.minors, nI := r.indices, rules }⟩
  let blocks := b.types.map (·.cv.name, b)
  let decl := Ix.Kernel.Declaration.indDecl block nPd
  pure { decls := #[decl], owners, blocks }

/-- `lowerInductive` without running the in-process modeller (`lowerInductiveDeclsBare`). -/
def lowerInductiveBare (rb : BlockRead md) : ReadM (Read md) := do
  let r ← lowerInductiveDeclsBare rb
  if let some k := firstRepeatedKey (r.decls.toList.flatMap (·.names)) then
    declined s!"inductive block {(rb.types[0]?.map (toString ·.1.name)).getD "[anonymous]"} declares {k} twice"
  pure r

/-- **The shape of a block no recursor of the input eliminates**
(`buildIndex` filed none under it): a block of exactly one inductive reads
with that member and no recursor, and lowers to an `indDecl` of the type
former and its constructors. The declaration-level native route without a
recursor record installs it with no recursor stage, so no ι rule exists for
the family; IxCK's executable checker declines it. A block of several types
has no such shape: its modeller needs every recursor of the family. -/
def unindexedShape (ms : Array Ixon.MutConst) : Option BlockShape :=
  match ms.toList with
  | [.indc _] => some ⟨#[0], #[]⟩
  | _ => none

/-- **The shape a block at `owner` reads at**: the one the index files for it,
otherwise `unindexedShape`. -/
def blockShapeOf (index : RecIndex) (owner : Address) (ms : Array Ixon.MutConst) :
    Option BlockShape :=
  match index.blocks[owner]? with
  | some shape => some shape
  | none => unindexedShape ms

/-- One recursor of a block, read from its own record at `ref` against its
index entry `entry` and the block's level parameters `blockLps`. -/
def readRecursor (cx : Ctx md) (blockLps : List LevelParam) (ref : ConstRef Address)
    (entry : RecEntry) : ReadM (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := do
  let .member rOwner j := ref | malformed "recursor reference is a constructor"
  let some rc := cx.store rOwner | malformed "recursor record is missing"
  let some (_, r) := (recursorMembers rc).find? (·.1 == j) | malformed "recursor member is missing"
  if r.isUnsafe then declined "unsafe inductive declaration"
  let key ← cx.memberKey ref
  -- Lean's recursor has the block's level parameters, after one more for a
  -- large eliminator; `buildIndex` reads any other count as small
  unless r.lvls.toNat == blockLps.length || r.lvls.toNat == blockLps.length + 1 do
    declined s!"recursor {key}: {r.lvls.toNat} universe parameters for a block of {blockLps.length}"
  let rself : Nat → Option (ReadM (CName md)) := fun i => match rc.info with
    | .muts rms => if i < rms.size then some (cx.memberKey (.member rOwner i)) else none
    | _ => if i == 0 then some (pure key) else none
  let lps := recLps entry.large blockLps
  let mr := MemberReader.mk' cx rc (recParam lps) rself
  let cv : CVal md := ⟨key, lps, ← mr.read r.typ⟩
  let some major := inductiveAt cx.store entry.major
    | declined s!"recursor {key}: its major premise is not an inductive"
  unless major.ctors.size == r.rules.size do
    malformed s!"recursor {key} has {r.rules.size} rules for {major.ctors.size} constructors"
  let .member mb mi := entry.major | malformed "recursor major is a constructor"
  let mut rules : List (Ix.Kernel.RecRule md) := []
  for (rule, k) in r.rules.zipIdx do
    rules := rules ++ [Ix.Kernel.RecRule.mk (← cx.memberKey (.ctor mb mi k)) rule.fields.toNat 0 .inert
      (← mr.read rule.rhs) false false false]
  pure (cv, ⟨r.params.toNat, r.motives.toNat, r.minors.toNat, r.indices.toNat, r.k,
    some entry.motive⟩, rules)

/-- **A twin recursor record's declarations**: when `buildIndex` filed one or
more recursors of a record in `RecIndex.twins` (each at a block and motive a
prior recursor already covered), read them against their inductive block's
header, run `lowerInductiveDecls`' per-recursor consistency checks against that
block, refuse repeated names, and emit `.indDecl recInfos nPd` with no
generated model declarations and no projection-rewrite owners. -/
def lowerTwin (cx : Ctx md) (twins : Array (ConstRef Address × RecEntry)) : ReadM (Read md) := do
  let some (_, firstEntry) := twins[0]? | pure {}
  let b := firstEntry.block
  unless twins.all (·.2.block == b) do malformed "recursor block eliminates multiple inductive blocks"
  let some shape := cx.index.blocks[b]?
    | declined "recursor whose inductive block is not in the input"
  let some bc := cx.store b | malformed "inductive block is missing"
  let .muts bms := bc.info | malformed "inductive block is not a mutual block"
  let self : Nat → Option (ReadM (CName md)) := fun i =>
    if i < bms.size then some (cx.memberKey (.member b i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (bms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (·.2.isUnsafe) then declined "unsafe inductive declaration"
  let nPd := first.params.toNat
  unless indcs.all (·.2.params.toNat == nPd) do
    declined "inductive block whose type records disagree on numParams"
  let blockLps := List.range first.lvls.toNat
  let mrInd := MemberReader.mk' cx bc id self
  let mut typeExprs : Array (CExpr md) := #[]
  let mut nCtors := 0
  for (_, ind) in indcs do
    if ind.ctors.any (·.isUnsafe) then declined "unsafe inductive declaration"
    typeExprs := typeExprs.push (← mrInd.read ind.typ)
    nCtors := nCtors + ind.ctors.size
  let mut recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := #[]
  for (ref, entry) in twins do
    recs := recs.push (← readRecursor cx blockLps ref entry)
  let nTypes := typeExprs.size
  let numNested := match recs[0]? with
    | some (_, r, _) => r.motives - nTypes
    | none => 0
  let nested := numNested != 0
  let kExpected? : Option Bool :=
    match typeExprs.toList, indcs.toList with
    | [ty], [(_, ind)] =>
      match ind.ctors.toList with
      | [ctor] =>
        match ty.piResult with
        | .sort s => some (ctor.fields.toNat == 0 && Ix.Kernel.Level.isZero s)
        | _ => none
      | _ => some false
    | _, _ => some false
  if nested then
    for (cv, r, _) in recs do
      if r.k then malformed s!"recursor {cv.name} of a nested block declares k := true"
  else
    for (cv, r, _) in recs do
      unless r.params == nPd do
        malformed s!"recursor {cv.name} declares {r.params} parameters; the block declares {nPd}"
      unless r.motives == nTypes do
        malformed s!"recursor {cv.name} declares {r.motives} motives; the block has {nTypes} types"
      unless r.minors == nCtors do
        malformed s!"recursor {cv.name} declares {r.minors} minor premises; the block has {nCtors} constructors"
      if let some kE := kExpected? then
        unless r.k == kE do
          malformed s!"recursor {cv.name} declares k := {r.k}; the generated recursor is{if kE then "" else " not"} K-like"
      if let some m := r.motive then
        if let some ty := typeExprs[m]? then
          if let some n := ty.piSortTeleLen? then
            unless nPd + r.indices == n do
              malformed s!"recursor {cv.name} declares {r.indices} indices; motive {m} has {n - nPd}"
  let recInfos : List (CInfo md) := recs.toList.map fun (cv, r, rules) =>
    .recInfo cv (r.params + r.motives + r.minors + r.indices) (r.params + r.motives + r.minors) rules
  if let some k := firstRepeatedKey (recInfos.map (·.name)) then
    declined s!"recursor block declares {k} twice"
  pure { decls := #[.indDecl recInfos nPd] }

/-- Accumulate each family's references in reverse order, and new families in reverse
first-seen order. Lists keep each update constant-time apart from the hash lookup. -/
def twinGroupStep
    (state : Std.HashMap Address (List (ConstRef Address × RecEntry)) × List Address)
    (entry : ConstRef Address × RecEntry) :
    Std.HashMap Address (List (ConstRef Address × RecEntry)) × List Address :=
  match state.1[entry.2.block]? with
  | none => (state.1.insert entry.2.block [entry], entry.2.block :: state.2)
  | some previous => (state.1.insert entry.2.block (entry :: previous), state.2)

/-- Partition twins in expected linear time: families retain first-seen order and each
family retains its references' original order. No reference is filtered out. -/
def groupTwins (twins : Array (ConstRef Address × RecEntry)) :
    Array (Array (ConstRef Address × RecEntry)) :=
  let state := twins.foldl twinGroupStep ({}, [])
  state.2.reverse.toArray.map fun block => (state.1.getD block []).reverse.toArray

/-- Read twins by their actual family. The common one-family case uses the existing
reader unchanged; a multi-family record emits each family's declarations in order. -/
def lowerTwins (cx : Ctx md) (twins : Array (ConstRef Address × RecEntry)) : ReadM (Read md) := do
  let some (_, first) := twins[0]? | pure {}
  if twins.all (·.2.block == first.block) then lowerTwin cx twins
  else
    let mut decls := #[]
    for family in groupTwins twins do
      let read ← lowerTwin cx family
      decls := decls ++ read.decls
    pure { decls }

/-- An inductive block with its recursors, read from its records and lowered
by `lowerInductive`; a block of one inductive that no recursor of the input
eliminates, without one (`blockShapeOf`). -/
def readInductiveDecls (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let self : Nat → Option (ReadM (CName md)) := fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (ms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (·.2.isUnsafe) then declined "unsafe inductive declaration"
  let nPd := first.params.toNat
  unless indcs.all (·.2.params.toNat == nPd) do
    declined "inductive block whose type records disagree on numParams"
  let blockLps := List.range first.lvls.toNat
  let mrInd := MemberReader.mk' cx c id self
  -- types, in motive order
  let mut types : Array (CVal md × Nat × Nat) := #[]
  for (i, ind) in indcs do
    types := types.push (⟨← cx.memberKey (.member owner i), List.range ind.lvls.toNat,
      ← mrInd.read ind.typ⟩,
      ind.params.toNat, ind.indices.toNat)
  -- constructors, in the block's own order
  let mut ctors : Array (CVal md × Nat × Nat) := #[]
  let mut ctorNames : Array (List (CName md)) := #[]
  for (i, ind) in indcs do
    let mut names : List (CName md) := []
    for (ctor, j) in ind.ctors.zipIdx do
      unless ctor.cidx.toNat == j do malformed "constructor index differs from its position"
      if ctor.isUnsafe then declined "unsafe inductive declaration"
      let cv : CVal md :=
        ⟨← cx.memberKey (.ctor owner i j), List.range ctor.lvls.toNat, ← mrInd.read ctor.typ⟩
      unless nPd + ctor.fields.toNat == piTeleLen cv.type do
        malformed s!"constructor {cv.name} declares {ctor.fields} fields at {nPd} parameters; \
          its type has {piTeleLen cv.type} binders"
      ctors := ctors.push (cv, ctor.params.toNat, ctor.fields.toNat)
      names := names ++ [cv.name]
    ctorNames := ctorNames.push names
  -- recursors, in motive order
  let mut recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := #[]
  for ref in shape.recs do
    let some entry := cx.index.recs[ref]? | malformed "unindexed recursor"
    recs := recs.push (← readRecursor cx blockLps ref entry)
  lowerInductive st ⟨nPd, types, ctors, ctorNames, recs⟩

/-! ## The block's stored records

What the record check (G1) compares with Lean's values: every count and flag of
the block's Ixon `Inductive`, `Constructor` and `Recursor` records, copied from
the decoded records (never from the lowered declaration), in the declaration's
order. -/

/-- The content fields of a decoded `Inductive` record. -/
def indRecordOf (ind : Ixon.Inductive) : Ix.Kernel.Inductives.Gate.IndRecord :=
  ⟨ind.isUnsafe, ind.lvls.toNat, ind.params.toNat, ind.indices.toNat⟩

/-- The content fields of a decoded `Constructor` record, with its type as read. -/
def ctorRecordOf (ctor : Ixon.Constructor) (type : CExpr md) :
    Ix.Kernel.Inductives.Gate.CtorRecord md :=
  ⟨ctor.isUnsafe, ctor.lvls.toNat, ctor.cidx.toNat, ctor.params.toNat, ctor.fields.toNat, type⟩

/-- The content fields of a decoded `Recursor` record and its rules' field counts. -/
def recRecordOf (r : Ixon.Recursor) : Ix.Kernel.Inductives.Gate.RecRecord :=
  ⟨r.isUnsafe, r.k, r.lvls.toNat, r.params.toNat, r.indices.toNat, r.motives.toNat,
    r.minors.toNat, r.rules.toList.map (·.fields.toNat)⟩

/-- The decoded `Recursor` record at `ref`. -/
def storedRecursorAt (cx : Ctx md) : ConstRef Address → ReadM Ixon.Recursor
  | .member rOwner j => do
    let some rc := cx.store rOwner | malformed "recursor record is missing"
    let some (_, r) := (recursorMembers rc).find? (·.1 == j) | malformed "recursor member is missing"
    pure r
  | .ctor .. => malformed "recursor reference is a constructor"

/-- One inductive record's constructor records, each type read by `mr`. -/
def ctorRecordsRead (mr : MemberReader md) (ind : Ixon.Inductive) :
    ReadM (List (Ix.Kernel.Inductives.Gate.CtorRecord md)) :=
  ind.ctors.toList.mapM fun ctor => do pure (ctorRecordOf ctor (← mr.read ctor.typ))

/-- The inductive members of a block in motive order, with their positions. -/
def storedIndcs (shape : BlockShape) (ms : Array Ixon.MutConst) : List (Nat × Ixon.Inductive) :=
  shape.order.toList.filterMap fun i => match (ms[i]? : Option Ixon.MutConst) with
    | some (.indc ind) => some (i, ind)
    | _ => none

/-- The member reader of the block at `owner` (its own members resolve to their keys). -/
def storedReader (cx : Ctx md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    MemberReader md :=
  MemberReader.mk' cx c id fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none

/-- **A block's stored records**, keyed by its first member: the inductive
records in motive order (the order the declaration lists its types), each
one's constructor records in order, and the recursor records of the family in
its order (`BlockShape.recs`, the declaration's), all from the decoded records
of the block at `owner` and of its recursors. -/
def storedBlockRecords (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : ReadM (CName md × Ix.Kernel.BlockRecords md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let indcs := storedIndcs shape ms
  let some (i0, _) := indcs.head? | malformed "empty inductive block"
  if indcs.length != shape.order.size then malformed "recursor motive is not a member of its block"
  let key ← cx.memberKey (.member owner i0)
  let ctors ← indcs.mapM fun x => ctorRecordsRead (storedReader cx owner c ms) x.2
  let rrs ← shape.recs.toList.mapM (storedRecursorAt cx)
  pure (key, { inds := indcs.map (indRecordOf ·.2), ctors, recs := rrs.map recRecordOf })

/-- The block's stored records as `Read.records`: none when they do not all
read (the installer's record check then rejects the block). -/
def storedRecordsList (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : List (CName md × Ix.Kernel.BlockRecords md) :=
  match storedBlockRecords cx owner c ms with
  | .ok kb => [kb]
  | .error _ => []

/-- **An inductive block**: its declarations (`readInductiveDecls`) and its
stored records (`storedRecordsList`).  The records do not change whether the
block reads. -/
def readInductive (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let r ← readInductiveDecls cx st owner c ms
  pure { r with records := storedRecordsList cx owner c ms }

/-- Indexed twins belonging to actual recursor members of this record. An arbitrary index
entry at an inductive or definition position does not describe a recursor payload. -/
def recordTwins (index : RecIndex) (owner : Address) (ms : Array Ixon.MutConst) :
    Array (ConstRef Address × RecEntry) :=
  (ms.toList.zipIdx.filterMap fun (m, j) =>
    match m with
    | .recr _ => (index.twins[ConstRef.member owner j]?).map fun entry =>
        (ConstRef.member owner j, entry)
    | _ => none).toArray

/-- Every actual recursor payload belongs to an indexed family or is a twin of one. -/
def recordRecursorsIndexed (index : RecIndex) (owner : Address) (ms : Array Ixon.MutConst) : Bool :=
  ms.toList.zipIdx.all fun (m, j) =>
    match m with
    | .recr _ => index.recs.contains (.member owner j) || index.twins.contains (.member owner j)
    | _ => true

/-- Check coverage of every recursor payload, then read same-record twins after the family.
Full and bare reading share this step; successful generated prefixes and side data are retained. -/
def finishInductiveRead (cx : Ctx md) (owner : Address) (ms : Array Ixon.MutConst)
    (rInd : Read md) : ReadM (Read md) := do
  if recordRecursorsIndexed cx.index owner ms then
    let twins := recordTwins cx.index owner ms
    if twins.isEmpty then pure rInd
    else
      let rTwin ← lowerTwins cx twins
      pure { rInd with decls := rInd.decls ++ rTwin.decls }
  else
    declined "recursor cannot be assigned to an inductive family"

/-- One primary or projection record: its declarations. The state is read,
not changed; `State.commit` applies what the record taught. -/
def readRecord (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant) : ReadM (Read md) := do
  match c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ =>
    if (resolveSource cx.store owner c).isNone then
      malformed "projection record has invalid tables, owner, kind, or position"
    pure {}
  | .defn d =>
    let self : Nat → Option (ReadM (CName md)) := fun i => if i == 0 then some (cx.memberKey (.member owner 0)) else none
    let (decl, rw) ← readDefinition cx st (st.heights.getD · 0) (.member owner 0)
      (List.range d.lvls.toNat) (.mk' cx c id self) d
    pure { decls := #[decl], projRewrites := if rw then 1 else 0 }
  | .recr _ =>
    if cx.index.recs.contains (.member owner 0) then pure {}
    else if let some entry := cx.index.twins[ConstRef.member owner 0]? then
      lowerTwin cx #[(.member owner 0, entry)]
    else declined "recursor whose inductive block is not in the input"
  | .axio a =>
    if a.isUnsafe then declined "unsafe axiom"
    let mr := MemberReader.mk' cx c id (fun _ => none)
    let cv : CVal md := ⟨← cx.memberKey (.member owner 0), List.range a.lvls.toNat, ← mr.read a.typ⟩
    pure { decls := #[Ix.Kernel.Declaration.axiomDecl cv] }
  | .quot q =>
    let mr := MemberReader.mk' cx c id (fun _ => none)
    let cv : CVal md := ⟨← cx.memberKey (.member owner 0), List.range q.lvls.toNat, ← mr.read q.typ⟩
    let kind : Ix.Kernel.QuotKind := match q.kind with
      | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
    pure { decls := #[Ix.Kernel.Declaration.quotDecl kind cv] }
  | .muts ms =>
    if ms.any (fun | .indc _ => true | _ => false) then
      if ms.any (fun | .defn _ => true | _ => false) then
        malformed "a block mixes inductives and definitions"
      let rInd ← readInductive cx st owner c ms
      finishInductiveRead cx owner ms rInd
    else if ms.all (fun | .recr _ => true | _ => false) then
      if (List.range ms.size).all (fun j => cx.index.recs.contains (.member owner j)) then
        pure {}
      else
        let mut twins : Array (ConstRef Address × RecEntry) := #[]
        for j in (List.range ms.size).toArray do
          let ref : ConstRef Address := .member owner j
          if let some entry := cx.index.twins[ref]? then
            twins := twins.push (ref, entry)
          else unless cx.index.recs.contains ref do
            declined "recursor whose inductive block is not in the input"
        lowerTwins cx twins
    else if ms.all (fun | .defn _ => true | _ => false) then
      let defs : Array Ixon.Definition := ms.filterMap fun | .defn d => some d | _ => none
      -- the safety policy first, member by member: a `partial` block (the
      -- `_unsafe_rec` companions) declines as its members would one by one
      if let some why := defs.findSome? safetyDecline then declined why
      let some order := defOrder (defs.map (recurDeps c))
        | declined "mutually recursive definition block"
      let self : Nat → Option (ReadM (CName md)) := fun i =>
        if i < ms.size then some (cx.memberKey (.member owner i)) else none
      let mr := MemberReader.mk' cx c id self
      let mut blockHeights : Std.HashMap (CName md) Nat := {}
      let mut out : Array (CDecl md) := #[]
      let mut rewrites := 0
      for i in order do
        let heights : CName md → Nat := fun n => blockHeights.getD n (st.heights.getD n 0)
        let (decl, rw) ← readDefinition cx st heights (.member owner i)
          (List.range defs[i]!.lvls.toNat) mr defs[i]!
        if let .defnDecl cv _ h := decl then
          blockHeights := blockHeights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h)
        if rw then rewrites := rewrites + 1
        out := out.push decl
      pure { decls := out, projRewrites := rewrites }
    else malformed "a block mixes recursors and definitions"

/-- `readInductive` lowered through `lowerInductiveBare` (no generated models). -/
def readInductiveBareDecls (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let self : Nat → Option (ReadM (CName md)) := fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (ms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (·.2.isUnsafe) then declined "unsafe inductive declaration"
  let nPd := first.params.toNat
  unless indcs.all (·.2.params.toNat == nPd) do
    declined "inductive block whose type records disagree on numParams"
  let blockLps := List.range first.lvls.toNat
  let mrInd := MemberReader.mk' cx c id self
  let mut types : Array (CVal md × Nat × Nat) := #[]
  for (i, ind) in indcs do
    types := types.push (⟨← cx.memberKey (.member owner i), List.range ind.lvls.toNat,
      ← mrInd.read ind.typ⟩,
      ind.params.toNat, ind.indices.toNat)
  let mut ctors : Array (CVal md × Nat × Nat) := #[]
  let mut ctorNames : Array (List (CName md)) := #[]
  for (i, ind) in indcs do
    let mut names : List (CName md) := []
    for (ctor, j) in ind.ctors.zipIdx do
      unless ctor.cidx.toNat == j do malformed "constructor index differs from its position"
      if ctor.isUnsafe then declined "unsafe inductive declaration"
      let cv : CVal md :=
        ⟨← cx.memberKey (.ctor owner i j), List.range ctor.lvls.toNat, ← mrInd.read ctor.typ⟩
      unless nPd + ctor.fields.toNat == piTeleLen cv.type do
        malformed s!"constructor {cv.name} declares {ctor.fields} fields at {nPd} parameters; \
          its type has {piTeleLen cv.type} binders"
      ctors := ctors.push (cv, ctor.params.toNat, ctor.fields.toNat)
      names := names ++ [cv.name]
    ctorNames := ctorNames.push names
  let mut recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := #[]
  for ref in shape.recs do
    let some entry := cx.index.recs[ref]? | malformed "unindexed recursor"
    recs := recs.push (← readRecursor cx blockLps ref entry)
  lowerInductiveBare ⟨nPd, types, ctors, ctorNames, recs⟩

/-- `readInductive` without running the in-process modeller. -/
def readInductiveBare (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let r ← readInductiveBareDecls cx owner c ms
  pure { r with records := storedRecordsList cx owner c ms }

/-- `readRecord` without running the in-process modeller on inductive blocks. -/
def readRecordBare (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant) : ReadM (Read md) := do
  match c.info with
  | .muts ms =>
    if ms.any (fun | .indc _ => true | _ => false) then
      if ms.any (fun | .defn _ => true | _ => false) then
        malformed "a block mixes inductives and definitions"
      let rInd ← readInductiveBare cx owner c ms
      finishInductiveRead cx owner ms rInd
    else readRecord cx st owner c
  | _ => readRecord cx st owner c

/-! ## The constants a literal references

`Ix.Kernel.Expr.constsResolve` counts a `Nat` literal as a reference to the
`Nat` basis trio (`Nat`, `Nat.zero`, `Nat.succ`) and a `String` literal as a
reference to that trio and the seven string-support constants (`String`,
`String.ofList`, `List`, `List.nil`, `List.cons`, `Char`, `Char.ofNat`), and
the checker declines a string literal while those are not installed. An
Ixon record that only uses a literal names none of them (its `nat`/`str`
nodes point at blobs), so a dependency order over table references alone can
put a literal user before the support: `String.instInhabited`, whose value
is `⟨""⟩`, comes before `String.ofList` and `Char.ofNat` in such an order of
Init, and without these edges blocks 760 records. `literalEdges` adds those implicit references as
dependency edges, as the environment check adds a certified `Nat` operation's certificate
ground (`natOpDeps`). The `Nat` trio is the prelude's `Nat` block, which
every order here puts first, so only the string edges change an order; the
`Nat` edges keep the relation complete for the blocking report. -/

/-- Whether a record's expressions contain a `Nat` literal and a `String`
literal: `(nat, str)`. Every expression is walked once: the top-level
expressions without following `share`, and each sharing entry. -/
def literalKinds (c : Ixon.Constant) : Bool × Bool :=
  let exprs : Array Ixon.Expr := c.sharing ++ match c.info with
    | .defn d => #[d.typ, d.value]
    | .recr r => #[r.typ] ++ r.rules.map (·.rhs)
    | .axio a => #[a.typ]
    | .quot q => #[q.typ]
    | .muts ms => ms.flatMap fun
      | .defn d => #[d.typ, d.value]
      | .indc i => #[i.typ] ++ i.ctors.map (·.typ)
      | .recr r => #[r.typ] ++ r.rules.map (·.rhs)
    | _ => #[]
  exprs.foldl go (false, false)
where
  go (acc : Bool × Bool) : Ixon.Expr → Bool × Bool
    | .nat _ => (true, acc.2)
    | .str _ => (acc.1, true)
    | .prj _ _ v => go acc v
    | .app f a => go (go acc f) a
    | .lam t b => go (go acc t) b
    | .all t b => go (go acc t) b
    | .letE _ _ t v b => go (go (go acc t) v) b
    | _ => acc

/-- The constants a `Nat` literal references (`Expr.constsResolve`). -/
def natLitSupportNames : List (CName md) :=
  [Ix.Kernel.natName, Ix.Kernel.natZeroName, Ix.Kernel.natSuccName]

/-- The constants a `String` literal references (`Expr.constsResolve`). -/
def strLitSupportNames : List (CName md) :=
  natLitSupportNames ++
    [Ix.Kernel.stringName, Ix.Kernel.stringOfListName, Ix.Kernel.listName, Ix.Kernel.listNilName,
     Ix.Kernel.listConsName, Ix.Kernel.charName, Ix.Kernel.charOfNatName]

/-- Dependency edges from every record that contains a literal to the records
(block addresses) of the constants the literal references, under role bindings.
A support constant the table does not bind contributes no edge (the checker
then declines the literal, as it would anyway). -/
def literalEdges (roles : Std.HashMap (ConstRef Address) (CName md))
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (Array Address) := Id.run do
  let byName : Std.HashMap (CName md) Address := roles.fold (fun m r n => m.insert n r.block) {}
  let targets (names : List (CName md)) : Array Address :=
    names.foldl (fun acc n => match byName[n]? with
      | some a => if acc.contains a then acc else acc.push a
      | none => acc) #[]
  let natTargets := targets natLitSupportNames
  let strTargets := targets strLitSupportNames
  let mut out : Std.HashMap Address (Array Address) := {}
  for (a, c) in records do
    let (nat, str) := literalKinds c
    let ts := (if str then strTargets else if nat then natTargets else #[]).filter (· != a)
    unless ts.isEmpty do out := out.insert a ts
  return out

/-! ## Streams -/

/-- The first record under each address. -/
def recordMap (records : Array (Address × Ixon.Constant)) : Std.HashMap Address Ixon.Constant :=
  records.foldl (fun m (a, c) => if m.contains a then m else m.insert a c) {}

/-- The records' store: the supplied records first, then a fallback (the
prelude's records).

The compiler compiles `storeOf` at its full arity, three arguments, so a
partial application `storeOf records` rebuilds the map at every lookup. A
driver that looks records up more than a few times binds `recordMap records`
first and closes over it, as `contextOf` does. -/
def storeOf (records : Array (Address × Ixon.Constant)) (fallback : Store := fun _ => none) :
    Store :=
  let m := recordMap records
  fun a => m[a]? <|> fallback a

/-- Read records in order into declarations (the fold's input before
`preparePrelude`). Duplicate record addresses are rejected, as by Ix's own
reader. The error carries the record's position. -/
def readRecords (cx : Ctx md) (st : State md) (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat) (State md × Array (CDecl md)) := do
  let mut seen : Std.HashSet Address := {}
  let mut st := st
  let mut out : Array (CDecl md) := #[]
  for ((a, c), i) in records.zipIdx do
    if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
    seen := seen.insert a
    match readRecord cx st a c with
    | .ok r =>
      st := st.commit r
      out := out ++ r.decls
    | .error e => throw (e, i)
  return (st, out)

/-- Collect the declarations and stored records in the same pass through the input. -/
def readStoredBy (step : State md → Address → Ixon.Constant → ReadM (Read md))
    (st : State md) (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat)
      (State md × Array (CDecl md) × List (CName md × Ix.Kernel.BlockRecords md)) := do
  let mut seen : Std.HashSet Address := {}
  let mut st := st
  let mut out : Array (CDecl md) := #[]
  let mut stored : Array (CName md × Ix.Kernel.BlockRecords md) := #[]
  for ((a, c), i) in records.zipIdx do
    if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
    seen := seen.insert a
    match step st a c with
    | .ok r =>
      st := st.commit r
      out := out ++ r.decls
      stored := stored ++ r.records.toArray
    | .error e => throw (e, i)
  return (st, out, stored.toList)

/-- `readRecords`, with every inductive block's stored records (`Read.records`) in
stream order. -/
def readRecordsWithStored (cx : Ctx md) (st : State md) (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat)
      (State md × Array (CDecl md) × List (CName md × Ix.Kernel.BlockRecords md)) :=
  readStoredBy (readRecord cx) st records

/-- `readRecordsBare`, with every inductive block's stored records (`Read.records`) in
stream order. -/
def readRecordsBareWithStored (cx : Ctx md) (st : State md) (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat)
      (State md × Array (CDecl md) × List (CName md × Ix.Kernel.BlockRecords md)) :=
  readStoredBy (readRecordBare cx) st records

/-- `readRecords` without running the in-process modeller on inductive blocks. -/
def readRecordsBare (cx : Ctx md) (st : State md) (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat) (State md × Array (CDecl md)) := do
  let mut seen : Std.HashSet Address := {}
  let mut st := st
  let mut out : Array (CDecl md) := #[]
  for ((a, c), i) in records.zipIdx do
    if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
    seen := seen.insert a
    match readRecordBare cx st a c with
    | .ok r =>
      st := st.commit r
      out := out ++ r.decls
    | .error e => throw (e, i)
  return (st, out)

end Ix.Kernel.Reader

namespace Ix.Kernel.Reader

/-! ## Evidence

A role table's evidence names theorems by address (`Evidence Address`). The
fold receives each proof entry as the theorem's key and the reading of its
value (`Ix.Kernel.Evidences`), and checks the operation's certificates with
that value. The reading is the reader's own, under the reading's final state
(projection functions rewritten as everywhere else). -/

/-- The theorem record at `a`, read: its key and its value's reading. `none`
when `a` is not a theorem (a singleton or a definition block's member) in the
store, or does not read. -/
def evidenceValue? (cx : Ctx md) (st : State md) (a : Address) : Option (CName md × CExpr md) := do
  let ref ← resolve cx.store a
  let .member owner i := ref | none
  let c ← cx.store owner
  let (d, self) ← match c.info with
    | .defn d =>
      if i == 0 then
        some (d, fun j => if j == 0 then some (cx.memberKey (.member owner 0)) else none)
      else none
    | .muts ms =>
      match ms[i]? with
      | some (.defn d) => some (d, fun j => if j < ms.size then some (cx.memberKey (.member owner j)) else none)
      | _ => none
    | _ => none
  unless d.kind == .thm do none
  match readDefinition cx st (st.heights.getD · 0) ref (List.range d.lvls.toNat)
      (.mk' cx c id self) d with
  | .ok (.thmDecl cv value, _) => some (cv.name, value)
  | _ => none

/-- **The fold's evidence from a role table**: each operation's entries,
`defeq` as it is and each proof resolved to its theorem's key and value
(`evidenceValue?`). An operation one of whose proofs does not resolve gets no
evidence, which declines it. -/
def evidenceOf (cx : Ctx md) (st : State md) (t : Ix.Kernel.RoleTable) : Ix.Kernel.Evidences md :=
  t.evidence.toList.map fun (r, es) =>
    (r, (es.toList.mapM (fun (e : Ix.Kernel.Evidence Address) =>
      (match e with
        | .defeq => some Ix.Kernel.Evidence.defeq
        | .proof a => (evidenceValue? cx st a).map Ix.Kernel.Evidence.proof :
        Option (Ix.Kernel.Evidence (CName md × CExpr md))))).getD [])

end Ix.Kernel.Reader

namespace Ix.Kernel.Reader

/-! ### Expression leaf interning (`InternCache` & static persistent pools)

Restores cross-declaration pointer sharing for common expression leaves (`Prop`,
`Type 0..2`, `Sort u_i`, `Type u_i`, nullary and unary `Expr.const`, and short
level lists) so `Expr.beq` (`withPtrEq`) and `CState` memo maps hit in `O(1)`
across declarations and parallel `preReadRecord` workers without modifying any
logical definition. -/

def sortZeroAnon : CExpr .anon := .sort .zero
def sortZeroMeta : CExpr .meta := .sort .zero
def sortZeroSource : CExpr .source := .sort .zero

def sortOneAnon : CExpr .anon := .sort (.succ .zero)
def sortOneMeta : CExpr .meta := .sort (.succ .zero)
def sortOneSource : CExpr .source := .sort (.succ .zero)

def sortTwoAnon : CExpr .anon := .sort (.succ (.succ .zero))
def sortTwoMeta : CExpr .meta := .sort (.succ (.succ .zero))
def sortTwoSource : CExpr .source := .sort (.succ (.succ .zero))

def sortThreeAnon : CExpr .anon := .sort (.succ (.succ (.succ .zero)))
def sortThreeMeta : CExpr .meta := .sort (.succ (.succ (.succ .zero)))
def sortThreeSource : CExpr .source := .sort (.succ (.succ (.succ .zero)))

def sortParamsAnon : Array (CExpr .anon) :=
  (Array.range 16).map fun i => .sort (.param i)
def sortParamsMeta : Array (CExpr .meta) :=
  (Array.range 16).map fun i => .sort (.param i)
def sortParamsSource : Array (CExpr .source) :=
  (Array.range 16).map fun i => .sort (.param i)

def sortSuccParamsAnon : Array (CExpr .anon) :=
  (Array.range 16).map fun i => .sort (.succ (.param i))
def sortSuccParamsMeta : Array (CExpr .meta) :=
  (Array.range 16).map fun i => .sort (.succ (.param i))
def sortSuccParamsSource : Array (CExpr .source) :=
  (Array.range 16).map fun i => .sort (.succ (.param i))

@[inline] def internSort {md : Mode} : CLevel → CExpr md
  | .zero => match md with
    | .anon => sortZeroAnon | .meta => sortZeroMeta | .source => sortZeroSource
  | .succ .zero => match md with
    | .anon => sortOneAnon | .meta => sortOneMeta | .source => sortOneSource
  | .succ (.succ .zero) => match md with
    | .anon => sortTwoAnon | .meta => sortTwoMeta | .source => sortTwoSource
  | .succ (.succ (.succ .zero)) => match md with
    | .anon => sortThreeAnon | .meta => sortThreeMeta | .source => sortThreeSource
  | .param i =>
    if h : i < 16 then
      match md with
      | .anon => sortParamsAnon[i]'(by simp [sortParamsAnon]; exact h)
      | .meta => sortParamsMeta[i]'(by simp [sortParamsMeta]; exact h)
      | .source => sortParamsSource[i]'(by simp [sortParamsSource]; exact h)
    else .sort (.param i)
  | .succ (.param i) =>
    if h : i < 16 then
      match md with
      | .anon => sortSuccParamsAnon[i]'(by simp [sortSuccParamsAnon]; exact h)
      | .meta => sortSuccParamsMeta[i]'(by simp [sortSuccParamsMeta]; exact h)
      | .source => sortSuccParamsSource[i]'(by simp [sortSuccParamsSource]; exact h)
    else .sort (.succ (.param i))
  | l => .sort l

private theorem internSort_eq {md : Mode} (l : CLevel) :
    internSort (md := md) l = .sort l := by
  cases l with
  | zero => cases md <;> rfl
  | param i =>
    simp only [internSort]
    split
    · cases md with
      | anon => simp [sortParamsAnon]
      | «meta» => simp [sortParamsMeta]
      | source => simp [sortParamsSource]
    · rfl
  | max _ _ => rfl
  | imax _ _ => rfl
  | succ u =>
    cases u with
    | zero => cases md <;> rfl
    | param i =>
      simp only [internSort]
      split
      · cases md with
        | anon => simp [sortSuccParamsAnon]
        | «meta» => simp [sortSuccParamsMeta]
        | source => simp [sortSuccParamsSource]
      · rfl
    | max _ _ => rfl
    | imax _ _ => rfl
    | succ v =>
      cases v with
      | zero => cases md <;> rfl
      | succ w =>
        cases w with
        | zero => cases md <;> rfl
        | _ => rfl
      | _ => rfl

def lvlListZero : List CLevel := [.zero]
def lvlListOne : List CLevel := [.succ .zero]
def lvlListParams : Array (List CLevel) :=
  (Array.range 16).map fun i => [.param i]
def lvlListSuccParams : Array (List CLevel) :=
  (Array.range 8).map fun i => [.succ (.param i)]
def lvlListParamPairs : Array (List CLevel) :=
  (Array.range 16).map fun k => [.param (k / 4), .param (k % 4)]

private theorem pair_lt {i j : Nat} (hi : i < 4) (hj : j < 4) : i * 4 + j < 16 := by omega
private theorem pair_div {i j : Nat} (hj : j < 4) : (i * 4 + j) / 4 = i := by omega
private theorem pair_mod {i j : Nat} (hj : j < 4) : (i * 4 + j) % 4 = j := by omega

/-- Return a static persistent `List CLevel` equal to `ls` for common universe
parameter lists (`[]`, `[0]`, `[1]`, `[u_i]`, `[u_i+1]`, `[u_i, u_j]`). -/
@[inline] def internLevels : List CLevel → List CLevel
  | [] => []
  | [l] => match l with
    | .zero => lvlListZero
    | .succ .zero => lvlListOne
    | .param i =>
      if h : i < 16 then lvlListParams[i]'(by simp [lvlListParams]; exact h) else [.param i]
    | .succ (.param i) =>
      if h : i < 8 then lvlListSuccParams[i]'(by simp [lvlListSuccParams]; exact h)
      else [.succ (.param i)]
    | l => [l]
  | [l1, l2] => match l1, l2 with
    | .param i, .param j =>
      if hi : i < 4 then
        if hj : j < 4 then
          lvlListParamPairs[i * 4 + j]'(by
            simp only [lvlListParamPairs, Array.size_map, Array.size_range]
            exact pair_lt hi hj)
        else [.param i, .param j]
      else [.param i, .param j]
    | l1, l2 => [l1, l2]
  | ls => ls

private theorem internLevels_eq (ls : List CLevel) : internLevels ls = ls := by
  match ls with
  | [] => rfl
  | [l] =>
    cases l with
    | zero => rfl
    | param i =>
      simp only [internLevels]
      split
      · simp [lvlListParams]
      · rfl
    | max _ _ | imax _ _ => rfl
    | succ u =>
      cases u with
      | zero => rfl
      | param i =>
        simp only [internLevels]
        split
        · simp [lvlListSuccParams]
        · rfl
      | succ _ | max _ _ | imax _ _ => rfl
  | [l1, l2] =>
    cases l1 with
    | param i =>
      cases l2 with
      | param j =>
        simp only [internLevels]
        split
        · split
          · next hj =>
            simp only [lvlListParamPairs, Array.getElem_map, Array.getElem_range]
            rw [pair_div hj, pair_mod hj]
          · rfl
        · rfl
      | zero | succ _ | max _ _ | imax _ _ => rfl
    | zero | succ _ | max _ _ | imax _ _ => rfl
  | _ :: _ :: _ :: _ => rfl

def roleNatAnon : CExpr .anon := .const (.role .nat) []
def roleNatZeroAnon : CExpr .anon := .const (.role .natZero) []
def roleNatSuccAnon : CExpr .anon := .const (.role .natSucc) []
def roleBoolAnon : CExpr .anon := .const (.role .bool) []
def roleBoolFalseAnon : CExpr .anon := .const (.role .boolFalse) []
def roleBoolTrueAnon : CExpr .anon := .const (.role .boolTrue) []
def roleTrueAnon : CExpr .anon := .const (.role .true) []
def roleTrueIntroAnon : CExpr .anon := .const (.role .trueIntro) []
def roleFalseAnon : CExpr .anon := .const (.role .false) []
def roleAndAnon : CExpr .anon := .const (.role .and) []
def roleAndIntroAnon : CExpr .anon := .const (.role .andIntro) []
def roleIffAnon : CExpr .anon := .const (.role .iff) []
def roleIffIntroAnon : CExpr .anon := .const (.role .iffIntro) []
def roleEmptyAnon : CExpr .anon := .const (.role .empty) []
def roleStringAnon : CExpr .anon := .const (.role .string) []
def roleCharAnon : CExpr .anon := .const (.role .char) []
def roleIntAnon : CExpr .anon := .const (.role .int) []
def roleNotPropAnon : CExpr .anon := .const (.role .notProp) []
def roleDecidableAnon : CExpr .anon := .const (.role .decidable) []
def roleNatAddAnon : CExpr .anon := .const (.role .natAdd) []
def roleNatSubAnon : CExpr .anon := .const (.role .natSub) []
def roleNatMulAnon : CExpr .anon := .const (.role .natMul) []
def roleNatLeAnon : CExpr .anon := .const (.role .natLe) []
def rolePropextAnon : CExpr .anon := .const (.role .propext) []

@[inline] def internNullaryConst {md : Mode} (k : CName md) : CExpr md :=
  match md, k with
  | .anon, .role .nat => roleNatAnon
  | .anon, .role .natZero => roleNatZeroAnon
  | .anon, .role .natSucc => roleNatSuccAnon
  | .anon, .role .bool => roleBoolAnon
  | .anon, .role .boolFalse => roleBoolFalseAnon
  | .anon, .role .boolTrue => roleBoolTrueAnon
  | .anon, .role .true => roleTrueAnon
  | .anon, .role .trueIntro => roleTrueIntroAnon
  | .anon, .role .false => roleFalseAnon
  | .anon, .role .and => roleAndAnon
  | .anon, .role .andIntro => roleAndIntroAnon
  | .anon, .role .iff => roleIffAnon
  | .anon, .role .iffIntro => roleIffIntroAnon
  | .anon, .role .empty => roleEmptyAnon
  | .anon, .role .string => roleStringAnon
  | .anon, .role .char => roleCharAnon
  | .anon, .role .int => roleIntAnon
  | .anon, .role .notProp => roleNotPropAnon
  | .anon, .role .decidable => roleDecidableAnon
  | .anon, .role .natAdd => roleNatAddAnon
  | .anon, .role .natSub => roleNatSubAnon
  | .anon, .role .natMul => roleNatMulAnon
  | .anon, .role .natLe => roleNatLeAnon
  | .anon, .role .propext => rolePropextAnon
  | _, k => .const k []

private theorem internNullaryConst_eq {md : Mode} (k : CName md) :
    internNullaryConst k = .const k [] := by
  cases md with
  | «meta» | source => rfl
  | anon =>
    cases k with
    | id _ | aux _ _ => rfl
    | role r => cases r <;> rfl

/-- Soundness-carrying cross-declaration interning cache for `Expr.const` leaves
(`[]`, `[.param 0]`, `[.zero]`). Every entry proves its own value equality so
stream-wide and parallel pre-read interning require zero trust. -/
structure InternCache (md : Mode) where
  nullary : Std.HashMap (CName md) (CExpr md) := {}
  nullary_sound : ∀ (k : CName md) (e : CExpr md), nullary[k]? = some e → e = Ix.Kernel.Expr.const k [] := by simp
  unary0 : Std.HashMap (CName md) (CExpr md) := {}
  unary0_sound : ∀ (k : CName md) (e : CExpr md), unary0[k]? = some e → e = Ix.Kernel.Expr.const k [.param 0] := by simp
  unaryZ : Std.HashMap (CName md) (CExpr md) := {}
  unaryZ_sound : ∀ (k : CName md) (e : CExpr md), unaryZ[k]? = some e → e = Ix.Kernel.Expr.const k [.zero] := by simp

instance : EmptyCollection (InternCache md) := ⟨{}⟩

def InternCache.insertNullary (ic : InternCache md) (k : CName md) : InternCache md :=
  if ic.nullary.contains k then ic else
  { ic with
    nullary := ic.nullary.insert k (internNullaryConst k)
    nullary_sound := fun k' e' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he, internNullaryConst_eq]
      · exact ic.nullary_sound k' e' h' }

def InternCache.insertUnary (ic : InternCache md) (k : CName md) : InternCache md :=
  let ic :=
    if ic.unary0.contains k then ic else
    { ic with
      unary0 := ic.unary0.insert k (.const k (internLevels [.param 0]))
      unary0_sound := fun k' e' h' => by
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · next he => cases h'; rw [← beq_iff_eq.mp he, internLevels_eq]
        · exact ic.unary0_sound k' e' h' }
  if ic.unaryZ.contains k then ic else
  { ic with
    unaryZ := ic.unaryZ.insert k (.const k (internLevels [.zero]))
    unaryZ_sound := fun k' e' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he, internLevels_eq]
      · exact ic.unaryZ_sound k' e' h' }

def InternCache.insertByLvls (ic : InternCache md) (lvls : Nat) (k : CName md) :
    InternCache md :=
  match lvls with
  | 0 => ic.insertNullary k
  | 1 => ic.insertUnary k
  | _ => ic

/-- Seed an `InternCache` with common polymorphic prelude/standard roles so
references to `Eq`, `List`, `Nonempty`, `Quot`, `PUnit`, etc. share pointers
even when supplied by the fallback prelude. -/
def InternCache.seedRoles (md : Mode) : InternCache md :=
  let unaryRoles : Array Role :=
    #[.eq, .eqRefl, .punit, .punitUnit, .list, .listNil, .listCons,
      .nonempty, .nonemptyIntro, .quot, .quotMk]
  unaryRoles.foldl (fun ic r => ic.insertUnary (.role r)) ∅

/-- Intern the keys declared by record `(owner, c)` into `ic` according to each
member's universe parameter count (`0` → `nullary`, `1` → `unary0`/`unaryZ`). -/
def InternCache.addConst (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ic : InternCache md) : InternCache md :=
  let addRef (ic : InternCache md) (ref : ConstRef Address) (lvls : Nat) : InternCache md :=
    if lvls ≤ 1 then
      match cx.memberKey ref with
      | .ok k => ic.insertByLvls lvls k
      | .error _ => ic
    else ic
  match c.info with
  | .defn d => addRef ic (.member owner 0) d.lvls.toNat
  | .axio a => addRef ic (.member owner 0) a.lvls.toNat
  | .quot q => addRef ic (.member owner 0) q.lvls.toNat
  | .recr r => addRef ic (.member owner 0) r.lvls.toNat
  | .muts ms => Id.run do
    let mut acc := ic
    for (m, i) in ms.zipIdx do
      match m with
      | .defn d => acc := addRef acc (.member owner i) d.lvls.toNat
      | .recr r => acc := addRef acc (.member owner i) r.lvls.toNat
      | .indc ind =>
        acc := addRef acc (.member owner i) ind.lvls.toNat
        for (ctor, j) in ind.ctors.zipIdx do
          acc := addRef acc (.ctor owner i j) ctor.lvls.toNat
    return acc
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ => ic

/-- Build a cross-declaration `InternCache` once from a record store (e.g.
skeletons in `CheckIxeStream`) so parallel `preReadRecord` workers share
identical persistent `Expr.const` leaves. -/
def InternCache.ofStore (cx : Ctx md) (store : Std.HashMap Address Ixon.Constant) :
    InternCache md :=
  store.fold (init := InternCache.seedRoles md) fun ic a c => ic.addConst cx a c

/-- Build a cross-declaration `InternCache` once from a record stream. -/
def InternCache.ofRecords (cx : Ctx md) (records : Array (Address × Ixon.Constant)) :
    InternCache md :=
  records.foldl (init := InternCache.seedRoles md) fun ic (a, c) => ic.addConst cx a c

@[inline, specialize md] def InternCache.constExpr (ic : InternCache md) (k : CName md)
    (ls : List CLevel) : CExpr md :=
  match ls with
  | [] => match ic.nullary[k]? with
    | some e => e
    | none => internNullaryConst k
  | [.param 0] => match ic.unary0[k]? with
    | some e => e
    | none => .const k (internLevels [.param 0])
  | [.zero] => match ic.unaryZ[k]? with
    | some e => e
    | none => .const k (internLevels [.zero])
  | _ => .const k (internLevels ls)

private theorem InternCache.constExpr_eq (ic : InternCache md) (k : CName md) (ls : List CLevel) :
    ic.constExpr k ls = Ix.Kernel.Expr.const k ls := by
  unfold InternCache.constExpr
  match ls with
  | [] =>
    cases h : ic.nullary[k]? with
    | some e => exact ic.nullary_sound k e h
    | none => exact internNullaryConst_eq k
  | [.param 0] =>
    cases h : ic.unary0[k]? with
    | some e => exact ic.unary0_sound k e h
    | none => simp [internLevels_eq]
  | [.zero] =>
    cases h : ic.unaryZ[k]? with
    | some e => exact ic.unaryZ_sound k e h
    | none => simp [internLevels_eq]
  | [.succ _] | [.param (_ + 1)] | [.max _ _] | [.imax _ _] | _ :: _ :: _ =>
    simp [internLevels_eq]

/-- Per-member pre-resolved expression context: converts each `univs[i]` to a
shared `Expr.sort` and each `refs[i]` to its key and nullary `Expr.const` once
per member instead of once per reference occurrence. -/
structure FastECx (md : Mode) where
  ecx : ECx md
  ic : InternCache md
  sorts : Array (CExpr md)
  sorts_eq : ∀ (i : Nat), sorts[i]? = ecx.univs[i]?.map Expr.sort
  refKeys : Array (ReadM (CName md))
  refKeys_eq : ∀ (i : Nat), refKeys[i]? = ecx.src.refs[i]?.map ecx.cx.keyAt
  refNullary : Array (ReadM (CExpr md))
  refNullary_eq : ∀ (i : Nat), refNullary[i]? = ecx.src.refs[i]?.map fun a => do
    let k ← ecx.cx.keyAt a; pure (Ix.Kernel.Expr.const k [])

def FastECx.mk' (ecx : ECx md) (ic : InternCache md) : FastECx md :=
  let sorts := ecx.univs.map internSort
  let refKeys := ecx.src.refs.map ecx.cx.keyAt
  let refNullary := refKeys.map fun rk => do
    let k ← rk
    pure (ic.constExpr k [])
  { ecx, ic, sorts, refKeys, refNullary
    sorts_eq := fun i => by
      simp only [sorts, Array.getElem?_map]
      cases ecx.univs[i]? <;> simp [internSort_eq]
    refKeys_eq := fun i => by
      simp only [refKeys, Array.getElem?_map]
    refNullary_eq := fun i => by
      simp only [refNullary, refKeys, Array.getElem?_map]
      cases ecx.src.refs[i]? <;> simp [InternCache.constExpr_eq] }

/-- Expression conversion against a pre-populated literal cache `lits` and
pre-resolved member tables `fcx`. -/
@[specialize md] def convExprFastWith (fcx : FastECx md) (lits : LitCache fcx.ecx.cx.blob)
    (tbl : Array (ReadM (CExpr md))) : Ixon.Expr → ReadM (CExpr md)
  | .var i => pure (Ix.Kernel.Expr.mkBvar i.toNat)
  | .sort i =>
    match fcx.sorts[i.toNat]? with
    | some e => pure e
    | none => malformed "universe table index is out of bounds"
  | .ref i us =>
    if _ : us.size = 0 then
      match fcx.refNullary[i.toNat]? with
      | some r => r
      | none => malformed "reference index is out of bounds"
    else
      match fcx.refKeys[i.toNat]? with
      | some rk => do
        let k ← rk
        pure (fcx.ic.constExpr k (← fcx.ecx.levels us))
      | none => malformed "reference index is out of bounds"
  | .recur i us => do
    let some n := fcx.ecx.self i.toNat | malformed "recursive reference is outside its block"
    pure (fcx.ic.constExpr (← n) (← fcx.ecx.levels us))
  | .prj i field v =>
    match fcx.refKeys[i.toNat]? with
    | some rk => do
      let k ← rk
      pure (.proj k field.toNat (← convExprFastWith fcx lits tbl v))
    | none => malformed "reference index is out of bounds"
  | .str i => do pure (.lit (.strVal (← fcx.ecx.strAtWith lits i)))
  | .nat i => do pure (.lit (.natVal (← fcx.ecx.natAtWith lits i)))
  | .app f a => do pure (.app (← convExprFastWith fcx lits tbl f) (← convExprFastWith fcx lits tbl a))
  | .lam t b => do
    pure (.lam (← convExprFastWith fcx lits tbl t) (← convExprFastWith fcx lits tbl b) BinderMeta.leanNever)
  | .all t b => do
    pure (.forallE (← convExprFastWith fcx lits tbl t) (← convExprFastWith fcx lits tbl b) BinderMeta.leanNever)
  | .letE nonDep _ t v b => do
    pure (.letE (← convExprFastWith fcx lits tbl t) (← convExprFastWith fcx lits tbl v)
      (← convExprFastWith fcx lits tbl b) { nonDep })
  | .share i =>
    match tbl[i.toNat]? with
    | some r => r
    | none => malformed "sharing reference is not to an earlier entry"

private theorem convExprFastWith_eq (fcx : FastECx md) (lits : LitCache fcx.ecx.cx.blob)
    (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) :
    convExprFastWith fcx lits tbl x = convExpr fcx.ecx tbl x := by
  induction x with
  | var _ | share _ => rfl
  | sort i =>
    simp only [convExprFastWith, convExpr, ECx.level, fcx.sorts_eq]
    cases fcx.ecx.univs[i.toNat]? <;> rfl
  | ref i us =>
    simp only [convExprFastWith, convExpr, ECx.keyAt]
    split
    · next hsz =>
      have hnil : us.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
      rw [fcx.refNullary_eq]
      cases fcx.ecx.src.refs[i.toNat]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, ECx.levels, hnil, List.mapM_nil]
        rfl
    · rw [fcx.refKeys_eq]
      cases fcx.ecx.src.refs[i.toNat]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, InternCache.constExpr_eq]
  | recur i us =>
    simp only [convExprFastWith, convExpr, InternCache.constExpr_eq]
  | prj i field v ih =>
    simp only [convExprFastWith, convExpr, ECx.keyAt, fcx.refKeys_eq, ih]
    cases fcx.ecx.src.refs[i.toNat]? <;> rfl
  | str i =>
    simp only [convExprFastWith, convExpr, ECx.strAtWith_eq]
    cases fcx.ecx.blobAt i with
    | error _ => rfl
    | ok bytes =>
      cases h : String.fromUTF8? bytes <;>
        simp [h, bind, Except.bind, pure, Except.pure, malformed, throw, throwThe, MonadExceptOf.throw]
  | nat i => simp only [convExprFastWith, convExpr, ECx.natAtWith_eq]
  | app f a ihf iha => simp only [convExprFastWith, convExpr, ihf, iha]
  | lam t b iht ihb => simp only [convExprFastWith, convExpr, iht, ihb]
  | all t b iht ihb => simp only [convExprFastWith, convExpr, iht, ihb]
  | letE nonDep _ t v b iht ihv ihb => simp only [convExprFastWith, convExpr, iht, ihv, ihb]

/-- Fast member reader holding a pre-resolved `FastECx` alongside the sharing table. -/
structure FastMemberReader (md : Mode) where
  fcx : FastECx md
  tbl : Array (ReadM (CExpr md))

def FastMemberReader.mk' (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) : FastMemberReader md :=
  let ecx : ECx md := ⟨cx, src, src.univs.map (convUniv param), self⟩
  let fcx := FastECx.mk' ecx ic
  ⟨fcx, src.sharing.foldl (fun tbl entry => tbl.push (convExprFastWith fcx lits tbl entry))
    (Array.mkEmpty src.sharing.size)⟩

def FastMemberReader.read (m : FastMemberReader md) (lits : LitCache m.fcx.ecx.cx.blob)
    (e : Ixon.Expr) : ReadM (CExpr md) :=
  convExprFastWith m.fcx lits m.tbl e

private theorem FastMemberReader.mk'_tbl_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) :
    (FastMemberReader.mk' cx lits ic src param self).tbl =
      (MemberReader.mk' cx src param self).tbl := by
  simp only [FastMemberReader.mk', MemberReader.mk', Id.run, bind, pure,
    array_forIn_id_yield_eq_foldl]
  congr 1
  funext tbl entry
  exact congrArg tbl.push (convExprFastWith_eq
    (FastECx.mk' ⟨cx, src, src.univs.map (convUniv param), self⟩ ic) lits tbl entry)

private theorem FastMemberReader.mk'_read_eq (cx : Ctx md) (lits lits' : LitCache cx.blob)
    (ic : InternCache md) (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (e : Ixon.Expr) :
    (FastMemberReader.mk' cx lits ic src param self).read lits' e =
      (MemberReader.mk' cx src param self).read e := by
  have htbl := FastMemberReader.mk'_tbl_eq cx lits ic src param self
  unfold FastMemberReader.read MemberReader.read
  rw [htbl]
  exact convExprFastWith_eq (FastMemberReader.mk' cx lits ic src param self).fcx lits' _ e

/-! ## Memoized record and stream reading (`@[csimp]` replacements)

These helpers share one `LitCache cx.blob` across every expression of a record
and across every record of a stream, so repeated `.nat` and `.str` literal blobs
are converted at most once per distinct blob address (`IX-39`). Each helper is
proved equal to its uncached counterpart on standard axioms only, keeping all
existing logical definitions and theorems unchanged. -/

def readDefinitionWith (cx : Ctx md) (st : State md) (heights : CName md → Nat)
    (ref : ConstRef Address) (lps : List LevelParam) (mr : FastMemberReader md)
    (lits : LitCache mr.fcx.ecx.cx.blob) (d : Ixon.Definition) : ReadM (CDecl md × Bool) := do
  let name ← cx.memberKey ref
  let cv : CVal md := ⟨name, lps, ← mr.read lits d.typ⟩
  let value ← mr.read lits d.value
  lowerDefinition (cx.hint ref) st heights cv value d.kind d.safety

private theorem readDefinitionWith_mk'With_eq (cx : Ctx md) (st : State md)
    (heights : CName md → Nat) (ref : ConstRef Address) (lps : List LevelParam)
    (lits lits' : LitCache cx.blob) (ic : InternCache md) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md))) (d : Ixon.Definition) :
    readDefinitionWith cx st heights ref lps (FastMemberReader.mk' cx lits ic src param self) lits' d =
      readDefinition cx st heights ref lps (MemberReader.mk' cx src param self) d := by
  unfold readDefinitionWith readDefinition
  simp only [FastMemberReader.mk'_read_eq]

def readRecursorWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (blockLps : List LevelParam) (ref : ConstRef Address) (entry : RecEntry) :
    ReadM (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := do
  let .member rOwner j := ref | malformed "recursor reference is a constructor"
  let some rc := cx.store rOwner | malformed "recursor record is missing"
  let some (_, r) := (recursorMembers rc).find? (·.1 == j) | malformed "recursor member is missing"
  if r.isUnsafe then declined "unsafe inductive declaration"
  let key ← cx.memberKey ref
  -- Lean's recursor has the block's level parameters, after one more for a
  -- large eliminator; `buildIndex` reads any other count as small
  unless r.lvls.toNat == blockLps.length || r.lvls.toNat == blockLps.length + 1 do
    declined s!"recursor {key}: {r.lvls.toNat} universe parameters for a block of {blockLps.length}"
  let rself : Nat → Option (ReadM (CName md)) := fun i => match rc.info with
    | .muts rms => if i < rms.size then some (cx.memberKey (.member rOwner i)) else none
    | _ => if i == 0 then some (pure key) else none
  let lps := recLps entry.large blockLps
  let lits := lits.addConst cx.blob rc
  let mr := FastMemberReader.mk' cx lits ic rc (recParam lps) rself
  let cv : CVal md := ⟨key, lps, ← mr.read lits r.typ⟩
  let some major := inductiveAt cx.store entry.major
    | declined s!"recursor {key}: its major premise is not an inductive"
  unless major.ctors.size == r.rules.size do
    malformed s!"recursor {key} has {r.rules.size} rules for {major.ctors.size} constructors"
  let .member mb mi := entry.major | malformed "recursor major is a constructor"
  let mut rules : List (Ix.Kernel.RecRule md) := []
  for (rule, k) in r.rules.zipIdx do
    rules := rules ++ [Ix.Kernel.RecRule.mk (← cx.memberKey (.ctor mb mi k)) rule.fields.toNat 0 .inert
      (← mr.read lits rule.rhs) false false false]
  pure (cv, ⟨r.params.toNat, r.motives.toNat, r.minors.toNat, r.indices.toNat, r.k,
    some entry.motive⟩, rules)

private theorem readRecursorWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (blockLps : List LevelParam) (ref : ConstRef Address) (entry : RecEntry) :
    readRecursorWith cx lits ic blockLps ref entry = readRecursor cx blockLps ref entry := by
  unfold readRecursorWith readRecursor
  simp only [FastMemberReader.mk'_read_eq]

def lowerTwinWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (twins : Array (ConstRef Address × RecEntry)) : ReadM (Read md) := do
  let some (_, firstEntry) := twins[0]? | pure {}
  let b := firstEntry.block
  unless twins.all (·.2.block == b) do malformed "recursor block eliminates multiple inductive blocks"
  let some shape := cx.index.blocks[b]?
    | declined "recursor whose inductive block is not in the input"
  let some bc := cx.store b | malformed "inductive block is missing"
  let .muts bms := bc.info | malformed "inductive block is not a mutual block"
  let self : Nat → Option (ReadM (CName md)) := fun i =>
    if i < bms.size then some (cx.memberKey (.member b i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (bms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (·.2.isUnsafe) then declined "unsafe inductive declaration"
  let nPd := first.params.toNat
  unless indcs.all (·.2.params.toNat == nPd) do
    declined "inductive block whose type records disagree on numParams"
  let blockLps := List.range first.lvls.toNat
  let lits := lits.addConst cx.blob bc
  let mrInd := FastMemberReader.mk' cx lits ic bc id self
  let mut typeExprs : Array (CExpr md) := #[]
  let mut nCtors := 0
  for (_, ind) in indcs do
    if ind.ctors.any (·.isUnsafe) then declined "unsafe inductive declaration"
    typeExprs := typeExprs.push (← mrInd.read lits ind.typ)
    nCtors := nCtors + ind.ctors.size
  let mut recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := #[]
  for (ref, entry) in twins do
    recs := recs.push (← readRecursorWith cx lits ic blockLps ref entry)
  let nTypes := typeExprs.size
  let numNested := match recs[0]? with
    | some (_, r, _) => r.motives - nTypes
    | none => 0
  let nested := numNested != 0
  let kExpected? : Option Bool :=
    match typeExprs.toList, indcs.toList with
    | [ty], [(_, ind)] =>
      match ind.ctors.toList with
      | [ctor] =>
        match ty.piResult with
        | .sort s => some (ctor.fields.toNat == 0 && Ix.Kernel.Level.isZero s)
        | _ => none
      | _ => some false
    | _, _ => some false
  if nested then
    for (cv, r, _) in recs do
      if r.k then malformed s!"recursor {cv.name} of a nested block declares k := true"
  else
    for (cv, r, _) in recs do
      unless r.params == nPd do
        malformed s!"recursor {cv.name} declares {r.params} parameters; the block declares {nPd}"
      unless r.motives == nTypes do
        malformed s!"recursor {cv.name} declares {r.motives} motives; the block has {nTypes} types"
      unless r.minors == nCtors do
        malformed s!"recursor {cv.name} declares {r.minors} minor premises; the block has {nCtors} constructors"
      if let some kE := kExpected? then
        unless r.k == kE do
          malformed s!"recursor {cv.name} declares k := {r.k}; the generated recursor is{if kE then "" else " not"} K-like"
      if let some m := r.motive then
        if let some ty := typeExprs[m]? then
          if let some n := ty.piSortTeleLen? then
            unless nPd + r.indices == n do
              malformed s!"recursor {cv.name} declares {r.indices} indices; motive {m} has {n - nPd}"
  let recInfos : List (CInfo md) := recs.toList.map fun (cv, r, rules) =>
    .recInfo cv (r.params + r.motives + r.minors + r.indices) (r.params + r.motives + r.minors) rules
  if let some k := firstRepeatedKey (recInfos.map (·.name)) then
    declined s!"recursor block declares {k} twice"
  pure { decls := #[.indDecl recInfos nPd] }

private theorem lowerTwinWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (twins : Array (ConstRef Address × RecEntry)) :
    lowerTwinWith cx lits ic twins = lowerTwin cx twins := by
  unfold lowerTwinWith lowerTwin
  simp only [FastMemberReader.mk'_read_eq, readRecursorWith_eq]

def lowerTwinsWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (twins : Array (ConstRef Address × RecEntry)) : ReadM (Read md) := do
  let some (_, first) := twins[0]? | pure {}
  if twins.all (·.2.block == first.block) then lowerTwinWith cx lits ic twins
  else
    let mut decls := #[]
    for family in groupTwins twins do
      let read ← lowerTwinWith cx lits ic family
      decls := decls ++ read.decls
    pure { decls }

private theorem lowerTwinsWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (twins : Array (ConstRef Address × RecEntry)) :
    lowerTwinsWith cx lits ic twins = lowerTwins cx twins := by
  unfold lowerTwinsWith lowerTwins
  simp only [lowerTwinWith_eq]

def readInductiveDeclsWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    ReadM (Read md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let self : Nat → Option (ReadM (CName md)) := fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (ms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (·.2.isUnsafe) then declined "unsafe inductive declaration"
  let nPd := first.params.toNat
  unless indcs.all (·.2.params.toNat == nPd) do
    declined "inductive block whose type records disagree on numParams"
  let blockLps := List.range first.lvls.toNat
  let mrInd := FastMemberReader.mk' cx lits ic c id self
  let mut types : Array (CVal md × Nat × Nat) := #[]
  for (i, ind) in indcs do
    types := types.push (⟨← cx.memberKey (.member owner i), List.range ind.lvls.toNat,
      ← mrInd.read lits ind.typ⟩,
      ind.params.toNat, ind.indices.toNat)
  let mut ctors : Array (CVal md × Nat × Nat) := #[]
  let mut ctorNames : Array (List (CName md)) := #[]
  for (i, ind) in indcs do
    let mut names : List (CName md) := []
    for (ctor, j) in ind.ctors.zipIdx do
      unless ctor.cidx.toNat == j do malformed "constructor index differs from its position"
      if ctor.isUnsafe then declined "unsafe inductive declaration"
      let cv : CVal md :=
        ⟨← cx.memberKey (.ctor owner i j), List.range ctor.lvls.toNat, ← mrInd.read lits ctor.typ⟩
      unless nPd + ctor.fields.toNat == piTeleLen cv.type do
        malformed s!"constructor {cv.name} declares {ctor.fields} fields at {nPd} parameters; \
          its type has {piTeleLen cv.type} binders"
      ctors := ctors.push (cv, ctor.params.toNat, ctor.fields.toNat)
      names := names ++ [cv.name]
    ctorNames := ctorNames.push names
  let mut recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := #[]
  for ref in shape.recs do
    let some entry := cx.index.recs[ref]? | malformed "unindexed recursor"
    recs := recs.push (← readRecursorWith cx lits ic blockLps ref entry)
  lowerInductive st ⟨nPd, types, ctors, ctorNames, recs⟩

private theorem readInductiveDeclsWith_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (st : State md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) :
    readInductiveDeclsWith cx lits ic st owner c ms = readInductiveDecls cx st owner c ms := by
  unfold readInductiveDeclsWith readInductiveDecls
  simp only [FastMemberReader.mk'_read_eq, readRecursorWith_eq]

def readInductiveWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    ReadM (Read md) := do
  let r ← readInductiveDeclsWith cx lits ic st owner c ms
  pure { r with records := storedRecordsList cx owner c ms }

private theorem readInductiveWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    readInductiveWith cx lits ic st owner c ms = readInductive cx st owner c ms := by
  unfold readInductiveWith readInductive
  simp only [readInductiveDeclsWith_eq]

def finishInductiveReadWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (owner : Address) (ms : Array Ixon.MutConst) (rInd : Read md) : ReadM (Read md) := do
  if recordRecursorsIndexed cx.index owner ms then
    let twins := recordTwins cx.index owner ms
    if twins.isEmpty then pure rInd
    else
      let rTwin ← lowerTwinsWith cx lits ic twins
      pure { rInd with decls := rInd.decls ++ rTwin.decls }
  else
    declined "recursor cannot be assigned to an inductive family"

private theorem finishInductiveReadWith_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (owner : Address) (ms : Array Ixon.MutConst) (rInd : Read md) :
    finishInductiveReadWith cx lits ic owner ms rInd = finishInductiveRead cx owner ms rInd := by
  unfold finishInductiveReadWith finishInductiveRead
  simp only [lowerTwinsWith_eq]

def readRecordWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) : ReadM (Read md) := do
  match c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ =>
    if (resolveSource cx.store owner c).isNone then
      malformed "projection record has invalid tables, owner, kind, or position"
    pure {}
  | .defn d =>
    let self : Nat → Option (ReadM (CName md)) := fun i => if i == 0 then some (cx.memberKey (.member owner 0)) else none
    let (decl, rw) ← readDefinitionWith cx st (st.heights.getD · 0) (.member owner 0)
      (List.range d.lvls.toNat) (FastMemberReader.mk' cx lits ic c id self) lits d
    pure { decls := #[decl], projRewrites := if rw then 1 else 0 }
  | .recr _ =>
    if cx.index.recs.contains (.member owner 0) then pure {}
    else if let some entry := cx.index.twins[ConstRef.member owner 0]? then
      lowerTwinWith cx lits ic #[(.member owner 0, entry)]
    else declined "recursor whose inductive block is not in the input"
  | .axio a =>
    if a.isUnsafe then declined "unsafe axiom"
    let mr := FastMemberReader.mk' cx lits ic c id (fun _ => none)
    let cv : CVal md := ⟨← cx.memberKey (.member owner 0), List.range a.lvls.toNat, ← mr.read lits a.typ⟩
    pure { decls := #[Ix.Kernel.Declaration.axiomDecl cv] }
  | .quot q =>
    let mr := FastMemberReader.mk' cx lits ic c id (fun _ => none)
    let cv : CVal md := ⟨← cx.memberKey (.member owner 0), List.range q.lvls.toNat, ← mr.read lits q.typ⟩
    let kind : Ix.Kernel.QuotKind := match q.kind with
      | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
    pure { decls := #[Ix.Kernel.Declaration.quotDecl kind cv] }
  | .muts ms =>
    if ms.any (fun | .indc _ => true | _ => false) then
      if ms.any (fun | .defn _ => true | _ => false) then
        malformed "a block mixes inductives and definitions"
      let rInd ← readInductiveWith cx lits ic st owner c ms
      finishInductiveReadWith cx lits ic owner ms rInd
    else if ms.all (fun | .recr _ => true | _ => false) then
      if (List.range ms.size).all (fun j => cx.index.recs.contains (.member owner j)) then
        pure {}
      else
        let mut twins : Array (ConstRef Address × RecEntry) := #[]
        for j in (List.range ms.size).toArray do
          let ref : ConstRef Address := .member owner j
          if let some entry := cx.index.twins[ref]? then
            twins := twins.push (ref, entry)
          else unless cx.index.recs.contains ref do
            declined "recursor whose inductive block is not in the input"
        lowerTwinsWith cx lits ic twins
    else if ms.all (fun | .defn _ => true | _ => false) then
      let defs : Array Ixon.Definition := ms.filterMap fun | .defn d => some d | _ => none
      if let some why := defs.findSome? safetyDecline then declined why
      let some order := defOrder (defs.map (recurDeps c))
        | declined "mutually recursive definition block"
      let self : Nat → Option (ReadM (CName md)) := fun i =>
        if i < ms.size then some (cx.memberKey (.member owner i)) else none
      let mr := FastMemberReader.mk' cx lits ic c id self
      let mut blockHeights : Std.HashMap (CName md) Nat := {}
      let mut out : Array (CDecl md) := #[]
      let mut rewrites := 0
      for i in order do
        let heights : CName md → Nat := fun n => blockHeights.getD n (st.heights.getD n 0)
        let (decl, rw) ← readDefinitionWith cx st heights (.member owner i)
          (List.range defs[i]!.lvls.toNat) mr lits defs[i]!
        if let .defnDecl cv _ h := decl then
          blockHeights := blockHeights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h)
        if rw then rewrites := rewrites + 1
        out := out.push decl
      pure { decls := out, projRewrites := rewrites }
    else malformed "a block mixes recursors and definitions"

private theorem readRecordWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) :
    readRecordWith cx lits ic st owner c = readRecord cx st owner c := by
  unfold readRecordWith readRecord
  simp only [readDefinitionWith_mk'With_eq, FastMemberReader.mk'_read_eq,
    lowerTwinWith_eq, lowerTwinsWith_eq, readInductiveWith_eq, finishInductiveReadWith_eq]

/-- Read one record against a prebuilt cross-declaration `InternCache` (for
parallel host pre-reading). Proved equal to `readRecord` (`readRecordWithIntern_eq`). -/
def readRecordWithIntern (cx : Ctx md) (ic : InternCache md) (st : State md)
    (owner : Address) (c : Ixon.Constant) : ReadM (Read md) :=
  readRecordWith cx (LitCache.addConst cx.blob c {}) ic st owner c

theorem readRecordWithIntern_eq (cx : Ctx md) (ic : InternCache md) (st : State md)
    (owner : Address) (c : Ixon.Constant) :
    readRecordWithIntern cx ic st owner c = readRecord cx st owner c :=
  readRecordWith_eq cx _ ic st owner c

def readInductiveBareDeclsWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let self : Nat → Option (ReadM (CName md)) := fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none
  let indcs : Array (Nat × Ixon.Inductive) :=
    shape.order.filterMap fun i => match (ms[i]? : Option Ixon.MutConst) with
      | some (.indc ind) => some (i, ind)
      | _ => none
  unless indcs.size == shape.order.size do malformed "recursor motive is not a member of its block"
  let some (_, first) := indcs[0]? | malformed "empty inductive block"
  if indcs.any (·.2.isUnsafe) then declined "unsafe inductive declaration"
  let nPd := first.params.toNat
  unless indcs.all (·.2.params.toNat == nPd) do
    declined "inductive block whose type records disagree on numParams"
  let blockLps := List.range first.lvls.toNat
  let mrInd := FastMemberReader.mk' cx lits ic c id self
  let mut types : Array (CVal md × Nat × Nat) := #[]
  for (i, ind) in indcs do
    types := types.push (⟨← cx.memberKey (.member owner i), List.range ind.lvls.toNat,
      ← mrInd.read lits ind.typ⟩,
      ind.params.toNat, ind.indices.toNat)
  let mut ctors : Array (CVal md × Nat × Nat) := #[]
  let mut ctorNames : Array (List (CName md)) := #[]
  for (i, ind) in indcs do
    let mut names : List (CName md) := []
    for (ctor, j) in ind.ctors.zipIdx do
      unless ctor.cidx.toNat == j do malformed "constructor index differs from its position"
      if ctor.isUnsafe then declined "unsafe inductive declaration"
      let cv : CVal md :=
        ⟨← cx.memberKey (.ctor owner i j), List.range ctor.lvls.toNat, ← mrInd.read lits ctor.typ⟩
      unless nPd + ctor.fields.toNat == piTeleLen cv.type do
        malformed s!"constructor {cv.name} declares {ctor.fields} fields at {nPd} parameters; \
          its type has {piTeleLen cv.type} binders"
      ctors := ctors.push (cv, ctor.params.toNat, ctor.fields.toNat)
      names := names ++ [cv.name]
    ctorNames := ctorNames.push names
  let mut recs : Array (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := #[]
  for ref in shape.recs do
    let some entry := cx.index.recs[ref]? | malformed "unindexed recursor"
    recs := recs.push (← readRecursorWith cx lits ic blockLps ref entry)
  lowerInductiveBare ⟨nPd, types, ctors, ctorNames, recs⟩

private theorem readInductiveBareDeclsWith_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    readInductiveBareDeclsWith cx lits ic owner c ms = readInductiveBareDecls cx owner c ms := by
  unfold readInductiveBareDeclsWith readInductiveBareDecls
  simp only [FastMemberReader.mk'_read_eq, readRecursorWith_eq]

def readInductiveBareWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let r ← readInductiveBareDeclsWith cx lits ic owner c ms
  pure { r with records := storedRecordsList cx owner c ms }

private theorem readInductiveBareWith_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    readInductiveBareWith cx lits ic owner c ms = readInductiveBare cx owner c ms := by
  unfold readInductiveBareWith readInductiveBare
  simp only [readInductiveBareDeclsWith_eq]

def readRecordBareWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) : ReadM (Read md) := do
  match c.info with
  | .muts ms =>
    if ms.any (fun | .indc _ => true | _ => false) then
      if ms.any (fun | .defn _ => true | _ => false) then
        malformed "a block mixes inductives and definitions"
      let rInd ← readInductiveBareWith cx lits ic owner c ms
      finishInductiveReadWith cx lits ic owner ms rInd
    else readRecordWith cx lits ic st owner c
  | _ => readRecordWith cx lits ic st owner c

private theorem readRecordBareWith_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (st : State md) (owner : Address) (c : Ixon.Constant) :
    readRecordBareWith cx lits ic st owner c = readRecordBare cx st owner c := by
  unfold readRecordBareWith readRecordBare
  simp only [readInductiveBareWith_eq, finishInductiveReadWith_eq, readRecordWith_eq]

/-- Bare pre-reading can share a prebuilt intern cache across independent records. -/
def readRecordBareWithIntern (cx : Ctx md) (ic : InternCache md) (st : State md)
    (owner : Address) (c : Ixon.Constant) : ReadM (Read md) :=
  readRecordBareWith cx (LitCache.addConst cx.blob c {}) ic st owner c

theorem readRecordBareWithIntern_eq (cx : Ctx md) (ic : InternCache md) (st : State md)
    (owner : Address) (c : Ixon.Constant) :
    readRecordBareWithIntern cx ic st owner c = readRecordBare cx st owner c :=
  readRecordBareWith_eq cx _ ic st owner c

/-- Compiled replacement for `readRecord` that pre-populates a `LitCache` once for the
record's expressions (`readRecord_eq_fast`). -/
@[noinline] def readRecordFast (cx : Ctx md) (st : State md) (owner : Address)
    (c : Ixon.Constant) : ReadM (Read md) :=
  readRecordWith cx (LitCache.addConst cx.blob c {}) (InternCache.seedRoles md) st owner c

@[csimp] theorem readRecord_eq_fast : @readRecord = @readRecordFast := by
  funext md cx st owner c
  exact (readRecordWith_eq cx _ _ st owner c).symm

/-- Compiled replacement for `readRecordBare` sharing one `LitCache` across the record
(`readRecordBare_eq_fast`). -/
@[noinline] def readRecordBareFast (cx : Ctx md) (st : State md) (owner : Address)
    (c : Ixon.Constant) : ReadM (Read md) :=
  readRecordBareWith cx (LitCache.addConst cx.blob c {}) (InternCache.seedRoles md) st owner c

@[csimp] theorem readRecordBare_eq_fast : @readRecordBare = @readRecordBareFast := by
  funext md cx st owner c
  exact (readRecordBareWith_eq cx _ _ st owner c).symm

/-- Tail-recursive stream-reading loop threading one `LitCache cx.blob` and one
`InternCache md` across all records. -/
@[specialize step append] def readRecordsAccumFastLoop {α : Type} (cx : Ctx md)
    (append : α → Read md → α)
    (step : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md)) :
    List ((Address × Ixon.Constant) × Nat) →
    LitCache cx.blob → InternCache md → Std.HashSet Address → State md → α →
    Except (ReadError × Nat) (State md × α)
  | [], _, _, _, st, out => pure (st, out)
  | ((a, c), i) :: rest, lits, ic, seen, st, out =>
    if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
    else
      let seen := seen.insert a
      let lits := lits.addConst cx.blob c
      let ic := ic.addConst cx a c
      match step lits ic st a c with
      | .ok r => readRecordsAccumFastLoop cx append step rest lits ic seen (st.commit r) (append out r)
      | .error e => throw (e, i)

private theorem readRecordsAccumFastLoop_eq {α : Type} (cx : Ctx md)
    (append : α → Read md → α)
    (stepFast : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md))
    (stepSlow : State md → Address → Ixon.Constant → ReadM (Read md))
    (hstep : ∀ lits ic st a c, stepFast lits ic st a c = stepSlow st a c)
    (l : List ((Address × Ixon.Constant) × Nat)) :
    ∀ (lits : LitCache cx.blob) (ic : InternCache md) (seen : Std.HashSet Address)
      (st : State md) (out : α),
      readRecordsAccumFastLoop cx append stepFast l lits ic seen st out =
        (do
          let mut seen := seen
          let mut st := st
          let mut out := out
          for ((a, c), i) in l do
            if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
            seen := seen.insert a
            match stepSlow st a c with
            | .ok r =>
              st := st.commit r
              out := append out r
            | .error e => throw (e, i)
          return (st, out)) := by
  induction l with
  | nil =>
    intro lits ic seen st out
    rfl
  | cons hd tl ih =>
    intro lits ic seen st out
    rcases hd with ⟨⟨a, c⟩, i⟩
    simp only [readRecordsAccumFastLoop, List.forIn_cons]
    by_cases hseen : seen.contains a
    · simp only [hseen, ↓reduceIte]
      rfl
    · simp only [hseen]
      rw [hstep (lits.addConst cx.blob c) (ic.addConst cx a c) st a c]
      cases hres : stepSlow st a c with
      | error e => rfl
      | ok r =>
        exact ih (lits.addConst cx.blob c) (ic.addConst cx a c) (seen.insert a) (st.commit r) (append out r)

@[inline] def readRecordsFastLoop (cx : Ctx md)
    (step : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md)) :
    List ((Address × Ixon.Constant) × Nat) →
    LitCache cx.blob → InternCache md → Std.HashSet Address → State md → Array (CDecl md) →
    Except (ReadError × Nat) (State md × Array (CDecl md)) :=
  readRecordsAccumFastLoop cx (fun out r => out ++ r.decls) step

private theorem readRecordsFastLoop_eq (cx : Ctx md)
    (stepFast : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md))
    (stepSlow : State md → Address → Ixon.Constant → ReadM (Read md))
    (hstep : ∀ lits ic st a c, stepFast lits ic st a c = stepSlow st a c)
    (l : List ((Address × Ixon.Constant) × Nat)) :
    ∀ (lits : LitCache cx.blob) (ic : InternCache md) (seen : Std.HashSet Address)
      (st : State md) (out : Array (CDecl md)),
      readRecordsFastLoop cx stepFast l lits ic seen st out =
        (do
          let mut seen := seen
          let mut st := st
          let mut out := out
          for ((a, c), i) in l do
            if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
            seen := seen.insert a
            match stepSlow st a c with
            | .ok r =>
              st := st.commit r
              out := out ++ r.decls
            | .error e => throw (e, i)
          return (st, out)) := by
  exact readRecordsAccumFastLoop_eq cx (fun out r => out ++ r.decls) stepFast stepSlow hstep l

/-- Compiled replacement for `readRecords` that threads one stream-wide `LitCache cx.blob`
and `InternCache md` across every record in `records` (`readRecords_eq_fast`). -/
@[noinline] def readRecordsFast (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat) (State md × Array (CDecl md)) :=
  readRecordsFastLoop cx (readRecordWith cx) (records.zipIdx).toList {} (InternCache.seedRoles md) {} st #[]

@[csimp] theorem readRecords_eq_fast : @readRecords = @readRecordsFast := by
  funext md cx st records
  rw [readRecordsFast, readRecordsFastLoop_eq cx (readRecordWith cx) (readRecord cx)
    (fun lits ic st a c => readRecordWith_eq cx lits ic st a c)]
  unfold readRecords
  simp only [Array.forIn_toList]

/-- Compiled replacement for `readRecordsBare` that threads one stream-wide `LitCache cx.blob`
and `InternCache md` across every record (`readRecordsBare_eq_fast`). -/
@[noinline] def readRecordsBareFast (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat) (State md × Array (CDecl md)) :=
  readRecordsFastLoop cx (readRecordBareWith cx) (records.zipIdx).toList {} (InternCache.seedRoles md) {} st #[]

@[csimp] theorem readRecordsBare_eq_fast : @readRecordsBare = @readRecordsBareFast := by
  funext md cx st records
  rw [readRecordsBareFast, readRecordsFastLoop_eq cx (readRecordBareWith cx) (readRecordBare cx)
    (fun lits ic st a c => readRecordBareWith_eq cx lits ic st a c)]
  unfold readRecordsBare
  simp only [Array.forIn_toList]

/-- Keep both caches across the whole stream, including records that emit no declarations. -/
@[specialize step] def readStoredFastBy (cx : Ctx md)
    (step : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md))
    (st : State md) (records : Array (Address × Ixon.Constant)) :
    Except (ReadError × Nat)
      (State md × Array (CDecl md) × List (CName md × Ix.Kernel.BlockRecords md)) := do
  let (st, out, stored) ← readRecordsAccumFastLoop cx
    (fun (acc : Array (CDecl md) × Array (CName md × Ix.Kernel.BlockRecords md)) r =>
      (acc.1 ++ r.decls, acc.2 ++ r.records.toArray))
    step records.zipIdx.toList {} (InternCache.seedRoles md) {} st (#[], #[])
  return (st, out, stored.toList)

private theorem readStoredFastBy_eq (cx : Ctx md)
    (stepFast : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md))
    (stepSlow : State md → Address → Ixon.Constant → ReadM (Read md))
    (hstep : ∀ lits ic st a c, stepFast lits ic st a c = stepSlow st a c)
    (st : State md) (records : Array (Address × Ixon.Constant)) :
    readStoredFastBy cx stepFast st records = readStoredBy stepSlow st records := by
  unfold readStoredFastBy readStoredBy
  rw [readRecordsAccumFastLoop_eq cx _ stepFast stepSlow hstep]
  simp only [Array.forIn_toList, bind_assoc, pure_bind]

@[noinline] def readRecordsWithStoredFast (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :=
  readStoredFastBy cx (readRecordWith cx) st records

@[csimp] theorem readRecordsWithStored_eq_fast : @readRecordsWithStored = @readRecordsWithStoredFast := by
  funext md cx st records
  exact (readStoredFastBy_eq cx _ _ (readRecordWith_eq cx) st records).symm

@[noinline] def readRecordsBareWithStoredFast (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :=
  readStoredFastBy cx (readRecordBareWith cx) st records

@[csimp] theorem readRecordsBareWithStored_eq_fast :
    @readRecordsBareWithStored = @readRecordsBareWithStoredFast := by
  funext md cx st records
  exact (readStoredFastBy_eq cx _ _ (readRecordBareWith_eq cx) st records).symm

end Ix.Kernel.Reader

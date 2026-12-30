module

public import IxCK.Kernel.Frontend.InModel
public import IxCK.Kernel.Frontend.Prepare
public import IxCK.Address.Core
public import IxCK.Ixon.Types
public import IxCK.Kernel.Ref
public import IxCK.Kernel.Ixon.RoleTable
public import IxCK.Kernel.Ixon.Shape
public import IxCK.Kernel.Ingress.Records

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
  let ⟨nats, strs, hn, hs⟩ := c
  { nats := nats.insert a (natOfBlob blob a)
    strs := strs
    nats_sound := fun a' r' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]
      · exact hn a' r' h'
    strs_sound := hs }

def LitCache.insertStr (c : LitCache blob) (a : Address) : LitCache blob :=
  if c.strs.contains a then c else
  let ⟨nats, strs, hn, hs⟩ := c
  { nats := nats
    strs := strs.insert a (strOfBlob blob a)
    nats_sound := hn
    strs_sound := fun a' r' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]
      · exact hs a' r' h' }

def LitCache.getNat (c : LitCache blob) (a : Address) : ReadM Nat × LitCache blob :=
  match hm : c.nats[a]? with
  | some r => (r, c)
  | none =>
    let r := natOfBlob blob a
    let ⟨nats, strs, hn, hs⟩ := c
    let c' : LitCache blob :=
      { nats := nats.insert a r
        strs := strs
        nats_sound := fun a' r' h' => by
          rw [Std.HashMap.getElem?_insert] at h'
          split at h'
          · next he => cases h'; rw [← beq_iff_eq.mp he]
          · exact hn a' r' h'
        strs_sound := hs }
    (r, c')

def LitCache.getStr (c : LitCache blob) (a : Address) : ReadM String × LitCache blob :=
  match hm : c.strs[a]? with
  | some r => (r, c)
  | none =>
    let r := strOfBlob blob a
    let ⟨nats, strs, hn, hs⟩ := c
    let c' : LitCache blob :=
      { nats := nats
        strs := strs.insert a r
        nats_sound := hn
        strs_sound := fun a' r' h' => by
          rw [Std.HashMap.getElem?_insert] at h'
          split at h'
          · next he => cases h'; rw [← beq_iff_eq.mp he]
          · exact hs a' r' h' }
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

/-- Direct borrowed structural walk pre-converting every `.nat` and `.str` literal
blob address referenced in `e` with zero worklist heap allocations. -/
def LitCache.addExprGo (blob : Address → Option ByteArray) (refs : @& Array Address)
    (e : @& Ixon.Expr) (cache : LitCache blob) : LitCache blob :=
  match e with
  | .nat i =>
    match refs[i.toNat]? with
    | some a => cache.insertNat a
    | none => cache
  | .str i =>
    match refs[i.toNat]? with
    | some a => cache.insertStr a
    | none => cache
  | .prj _ _ v => addExprGo blob refs v cache
  | .app f a => addExprGo blob refs a (addExprGo blob refs f cache)
  | .lam t b => addExprGo blob refs b (addExprGo blob refs t cache)
  | .all t b => addExprGo blob refs b (addExprGo blob refs t cache)
  | .letE _ _ t v b =>
    addExprGo blob refs b (addExprGo blob refs v (addExprGo blob refs t cache))
  | _ => cache

/-- Pre-convert every `.nat` and `.str` literal blob address referenced in `work`,
skipping addresses already in `cache`. -/
def LitCache.addExprs (blob : Address → Option ByteArray) (refs : @& Array Address)
    (work : @& List Ixon.Expr) (cache : LitCache blob) : LitCache blob :=
  match work with
  | [] => cache
  | x :: rest => addExprs blob refs rest (addExprGo blob refs x cache)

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

def LitCache.addExprArrayLoop (blob : Address → Option ByteArray)
    (refs : @& Array Address) (arr : @& Array Ixon.Expr) (i : Nat)
    (cache : LitCache blob) : LitCache blob :=
  if h : i < arr.size then
    addExprArrayLoop blob refs arr (i + 1) (addExprGo blob refs arr[i] cache)
  else cache
termination_by arr.size - i

def LitCache.addRulesLoop (blob : Address → Option ByteArray)
    (refs : @& Array Address) (rules : @& Array Ixon.RecursorRule) (i : Nat)
    (cache : LitCache blob) : LitCache blob :=
  if h : i < rules.size then
    addRulesLoop blob refs rules (i + 1) (addExprGo blob refs rules[i].rhs cache)
  else cache
termination_by rules.size - i

def LitCache.addCtorsLoop (blob : Address → Option ByteArray)
    (refs : @& Array Address) (ctors : @& Array Ixon.Constructor) (i : Nat)
    (cache : LitCache blob) : LitCache blob :=
  if h : i < ctors.size then
    addCtorsLoop blob refs ctors (i + 1) (addExprGo blob refs ctors[i].typ cache)
  else cache
termination_by ctors.size - i

def LitCache.addMutsLoop (blob : Address → Option ByteArray)
    (refs : @& Array Address) (ms : @& Array Ixon.MutConst) (i : Nat)
    (cache : LitCache blob) : LitCache blob :=
  if h : i < ms.size then
    let cache := match ms[i] with
      | .defn d => addExprGo blob refs d.value (addExprGo blob refs d.typ cache)
      | .indc ind => addCtorsLoop blob refs ind.ctors 0 (addExprGo blob refs ind.typ cache)
      | .recr r => addRulesLoop blob refs r.rules 0 (addExprGo blob refs r.typ cache)
    addMutsLoop blob refs ms (i + 1) cache
  else cache
termination_by ms.size - i

def LitCache.hasAnyBlobLoop (blob : Address → Option ByteArray)
    (refs : @& Array Address) (i : Nat) : Bool :=
  if h : i < refs.size then
    if (blob refs[i]).isSome then true
    else hasAnyBlobLoop blob refs (i + 1)
  else false
termination_by refs.size - i

/-- Pre-convert every distinct `.nat` and `.str` literal blob referenced by `c`,
skipping any address already cached in `cache`. -/
def LitCache.addConst (blob : Address → Option ByteArray) (c : @& Ixon.Constant)
    (cache : LitCache blob) : LitCache blob :=
  if c.refs.isEmpty then cache
  else if c.sharing.size > c.refs.size * 16 && !hasAnyBlobLoop blob c.refs 0 then cache
  else
    let cache := addExprArrayLoop blob c.refs c.sharing 0 cache
    match c.info with
    | .defn d => addExprGo blob c.refs d.value (addExprGo blob c.refs d.typ cache)
    | .axio a => addExprGo blob c.refs a.typ cache
    | .quot q => addExprGo blob c.refs q.typ cache
    | .recr r => addRulesLoop blob c.refs r.rules 0 (addExprGo blob c.refs r.typ cache)
    | .muts ms => addMutsLoop blob c.refs ms 0 cache
    | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ => cache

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
def readInductive (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant)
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
def readInductiveBare (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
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

def lvlListParam0 : List CLevel := [.param 0]

/-- Return a static persistent singleton `List CLevel` equal to `[l]` without
allocating an intermediate cons cell. -/
@[inline] def internLevel1 (l : CLevel) : List CLevel :=
  match l with
  | .zero => lvlListZero
  | .succ .zero => lvlListOne
  | .param i =>
    if h : i < 16 then lvlListParams[i]'(by simp [lvlListParams]; exact h) else [.param i]
  | .succ (.param i) =>
    if h : i < 8 then lvlListSuccParams[i]'(by simp [lvlListSuccParams]; exact h)
    else [.succ (.param i)]
  | l => [l]

private theorem internLevel1_eq (l : CLevel) : internLevel1 l = [l] := by
  cases l with
  | zero => rfl
  | param i =>
    simp only [internLevel1]
    split
    · simp [lvlListParams]
    · rfl
  | max _ _ | imax _ _ => rfl
  | succ u =>
    cases u with
    | zero => rfl
    | param i =>
      simp only [internLevel1]
      split
      · simp [lvlListSuccParams]
      · rfl
    | succ _ | max _ _ | imax _ _ => rfl

/-- Return a static persistent 2-element `List CLevel` equal to `[l1, l2]` without
allocating intermediate cons cells. -/
@[inline] def internLevel2 (l1 l2 : CLevel) : List CLevel :=
  match l1, l2 with
  | .param i, .param j =>
    if hi : i < 4 then
      if hj : j < 4 then
        lvlListParamPairs[i * 4 + j]'(by
          simp only [lvlListParamPairs, Array.size_map, Array.size_range]
          exact pair_lt hi hj)
      else [.param i, .param j]
    else [.param i, .param j]
  | l1, l2 => [l1, l2]

private theorem internLevel2_eq (l1 l2 : CLevel) : internLevel2 l1 l2 = [l1, l2] := by
  cases l1 with
  | param i =>
    cases l2 with
    | param j =>
      simp only [internLevel2]
      split
      · split
        · next hj =>
          simp only [lvlListParamPairs, Array.getElem_map, Array.getElem_range]
          rw [pair_div hj, pair_mod hj]
        · rfl
      · rfl
    | zero | succ _ | max _ _ | imax _ _ => rfl
  | zero | succ _ | max _ _ | imax _ _ => rfl

def bvarOkAnon : Array (ReadM (CExpr .anon)) :=
  (Array.range 64).map fun i => pure (Ix.Kernel.Expr.mkBvar i)

@[inline] def internBvarOk {md : Mode} (i : Nat) : ReadM (CExpr md) :=
  match md with
  | .anon =>
    if h : i < 64 then bvarOkAnon[i]'(by simp [bvarOkAnon]; exact h)
    else pure (Ix.Kernel.Expr.mkBvar i)
  | _ => pure (Ix.Kernel.Expr.mkBvar i)

private theorem internBvarOk_eq {md : Mode} (i : Nat) :
    internBvarOk (md := md) i = pure (Ix.Kernel.Expr.mkBvar i) := by
  cases md with
  | «meta» | source => rfl
  | anon =>
    simp only [internBvarOk]
    split
    · simp [bvarOkAnon]
    · rfl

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

def roleNatAnonOk : ReadM (CExpr .anon) := pure roleNatAnon
def roleNatZeroAnonOk : ReadM (CExpr .anon) := pure roleNatZeroAnon
def roleNatSuccAnonOk : ReadM (CExpr .anon) := pure roleNatSuccAnon
def roleBoolAnonOk : ReadM (CExpr .anon) := pure roleBoolAnon
def roleBoolFalseAnonOk : ReadM (CExpr .anon) := pure roleBoolFalseAnon
def roleBoolTrueAnonOk : ReadM (CExpr .anon) := pure roleBoolTrueAnon
def roleTrueAnonOk : ReadM (CExpr .anon) := pure roleTrueAnon
def roleTrueIntroAnonOk : ReadM (CExpr .anon) := pure roleTrueIntroAnon
def roleFalseAnonOk : ReadM (CExpr .anon) := pure roleFalseAnon
def roleAndAnonOk : ReadM (CExpr .anon) := pure roleAndAnon
def roleAndIntroAnonOk : ReadM (CExpr .anon) := pure roleAndIntroAnon
def roleIffAnonOk : ReadM (CExpr .anon) := pure roleIffAnon
def roleIffIntroAnonOk : ReadM (CExpr .anon) := pure roleIffIntroAnon
def roleEmptyAnonOk : ReadM (CExpr .anon) := pure roleEmptyAnon
def roleStringAnonOk : ReadM (CExpr .anon) := pure roleStringAnon
def roleCharAnonOk : ReadM (CExpr .anon) := pure roleCharAnon
def roleIntAnonOk : ReadM (CExpr .anon) := pure roleIntAnon
def roleNotPropAnonOk : ReadM (CExpr .anon) := pure roleNotPropAnon
def roleDecidableAnonOk : ReadM (CExpr .anon) := pure roleDecidableAnon
def roleNatAddAnonOk : ReadM (CExpr .anon) := pure roleNatAddAnon
def roleNatSubAnonOk : ReadM (CExpr .anon) := pure roleNatSubAnon
def roleNatMulAnonOk : ReadM (CExpr .anon) := pure roleNatMulAnon
def roleNatLeAnonOk : ReadM (CExpr .anon) := pure roleNatLeAnon
def rolePropextAnonOk : ReadM (CExpr .anon) := pure rolePropextAnon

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

@[inline] def internNullaryConstOk {md : Mode} (k : CName md) : ReadM (CExpr md) :=
  match md, k with
  | .anon, .role .nat => roleNatAnonOk
  | .anon, .role .natZero => roleNatZeroAnonOk
  | .anon, .role .natSucc => roleNatSuccAnonOk
  | .anon, .role .bool => roleBoolAnonOk
  | .anon, .role .boolFalse => roleBoolFalseAnonOk
  | .anon, .role .boolTrue => roleBoolTrueAnonOk
  | .anon, .role .true => roleTrueAnonOk
  | .anon, .role .trueIntro => roleTrueIntroAnonOk
  | .anon, .role .false => roleFalseAnonOk
  | .anon, .role .and => roleAndAnonOk
  | .anon, .role .andIntro => roleAndIntroAnonOk
  | .anon, .role .iff => roleIffAnonOk
  | .anon, .role .iffIntro => roleIffIntroAnonOk
  | .anon, .role .empty => roleEmptyAnonOk
  | .anon, .role .string => roleStringAnonOk
  | .anon, .role .char => roleCharAnonOk
  | .anon, .role .int => roleIntAnonOk
  | .anon, .role .notProp => roleNotPropAnonOk
  | .anon, .role .decidable => roleDecidableAnonOk
  | .anon, .role .natAdd => roleNatAddAnonOk
  | .anon, .role .natSub => roleNatSubAnonOk
  | .anon, .role .natMul => roleNatMulAnonOk
  | .anon, .role .natLe => roleNatLeAnonOk
  | .anon, .role .propext => rolePropextAnonOk
  | _, k => pure (.const k [])

private theorem internNullaryConstOk_eq {md : Mode} (k : CName md) :
    internNullaryConstOk k = pure (.const k []) := by
  cases md with
  | «meta» | source => rfl
  | anon =>
    cases k with
    | id _ | aux _ _ => rfl
    | role r => cases r <;> rfl

/-! Static persistent pools for hot 1-universe roles (`[.param 0]` and `[.zero]`)
in `.anon` mode, replacing hash-table probes in `convExprFastWith` and `FastECx`. -/
def roleEqU0Anon : CExpr .anon := .const (.role .eq) lvlListParam0
def roleEqReflU0Anon : CExpr .anon := .const (.role .eqRefl) lvlListParam0
def rolePunitU0Anon : CExpr .anon := .const (.role .punit) lvlListParam0
def rolePunitUnitU0Anon : CExpr .anon := .const (.role .punitUnit) lvlListParam0
def roleListU0Anon : CExpr .anon := .const (.role .list) lvlListParam0
def roleListNilU0Anon : CExpr .anon := .const (.role .listNil) lvlListParam0
def roleListConsU0Anon : CExpr .anon := .const (.role .listCons) lvlListParam0
def roleNonemptyU0Anon : CExpr .anon := .const (.role .nonempty) lvlListParam0
def roleNonemptyIntroU0Anon : CExpr .anon := .const (.role .nonemptyIntro) lvlListParam0
def roleQuotU0Anon : CExpr .anon := .const (.role .quot) lvlListParam0
def roleQuotMkU0Anon : CExpr .anon := .const (.role .quotMk) lvlListParam0
def roleQuotIndU0Anon : CExpr .anon := .const (.role .quotInd) lvlListParam0
def roleQuotSoundU0Anon : CExpr .anon := .const (.role .quotSound) lvlListParam0
def roleChoiceU0Anon : CExpr .anon := .const (.role .choice) lvlListParam0
def roleSorryAxU0Anon : CExpr .anon := .const (.role .sorryAx) lvlListParam0
def roleIfThenElseU0Anon : CExpr .anon := .const (.role .ifThenElse) lvlListParam0
def roleListAppendU0Anon : CExpr .anon := .const (.role .listAppend) lvlListParam0

def roleEqU0AnonOk : ReadM (CExpr .anon) := pure roleEqU0Anon
def roleEqReflU0AnonOk : ReadM (CExpr .anon) := pure roleEqReflU0Anon
def rolePunitU0AnonOk : ReadM (CExpr .anon) := pure rolePunitU0Anon
def rolePunitUnitU0AnonOk : ReadM (CExpr .anon) := pure rolePunitUnitU0Anon
def roleListU0AnonOk : ReadM (CExpr .anon) := pure roleListU0Anon
def roleListNilU0AnonOk : ReadM (CExpr .anon) := pure roleListNilU0Anon
def roleListConsU0AnonOk : ReadM (CExpr .anon) := pure roleListConsU0Anon
def roleNonemptyU0AnonOk : ReadM (CExpr .anon) := pure roleNonemptyU0Anon
def roleNonemptyIntroU0AnonOk : ReadM (CExpr .anon) := pure roleNonemptyIntroU0Anon
def roleQuotU0AnonOk : ReadM (CExpr .anon) := pure roleQuotU0Anon
def roleQuotMkU0AnonOk : ReadM (CExpr .anon) := pure roleQuotMkU0Anon
def roleQuotIndU0AnonOk : ReadM (CExpr .anon) := pure roleQuotIndU0Anon
def roleQuotSoundU0AnonOk : ReadM (CExpr .anon) := pure roleQuotSoundU0Anon
def roleChoiceU0AnonOk : ReadM (CExpr .anon) := pure roleChoiceU0Anon
def roleSorryAxU0AnonOk : ReadM (CExpr .anon) := pure roleSorryAxU0Anon
def roleIfThenElseU0AnonOk : ReadM (CExpr .anon) := pure roleIfThenElseU0Anon
def roleListAppendU0AnonOk : ReadM (CExpr .anon) := pure roleListAppendU0Anon

def roleEqUZAnon : CExpr .anon := .const (.role .eq) lvlListZero
def roleEqReflUZAnon : CExpr .anon := .const (.role .eqRefl) lvlListZero
def rolePunitUZAnon : CExpr .anon := .const (.role .punit) lvlListZero
def rolePunitUnitUZAnon : CExpr .anon := .const (.role .punitUnit) lvlListZero
def roleListUZAnon : CExpr .anon := .const (.role .list) lvlListZero
def roleListNilUZAnon : CExpr .anon := .const (.role .listNil) lvlListZero
def roleListConsUZAnon : CExpr .anon := .const (.role .listCons) lvlListZero
def roleNonemptyUZAnon : CExpr .anon := .const (.role .nonempty) lvlListZero
def roleNonemptyIntroUZAnon : CExpr .anon := .const (.role .nonemptyIntro) lvlListZero
def roleQuotUZAnon : CExpr .anon := .const (.role .quot) lvlListZero
def roleQuotMkUZAnon : CExpr .anon := .const (.role .quotMk) lvlListZero
def roleQuotIndUZAnon : CExpr .anon := .const (.role .quotInd) lvlListZero
def roleQuotSoundUZAnon : CExpr .anon := .const (.role .quotSound) lvlListZero
def roleChoiceUZAnon : CExpr .anon := .const (.role .choice) lvlListZero
def roleSorryAxUZAnon : CExpr .anon := .const (.role .sorryAx) lvlListZero
def roleIfThenElseUZAnon : CExpr .anon := .const (.role .ifThenElse) lvlListZero
def roleListAppendUZAnon : CExpr .anon := .const (.role .listAppend) lvlListZero

def roleEqUZAnonOk : ReadM (CExpr .anon) := pure roleEqUZAnon
def roleEqReflUZAnonOk : ReadM (CExpr .anon) := pure roleEqReflUZAnon
def rolePunitUZAnonOk : ReadM (CExpr .anon) := pure rolePunitUZAnon
def rolePunitUnitUZAnonOk : ReadM (CExpr .anon) := pure rolePunitUnitUZAnon
def roleListUZAnonOk : ReadM (CExpr .anon) := pure roleListUZAnon
def roleListNilUZAnonOk : ReadM (CExpr .anon) := pure roleListNilUZAnon
def roleListConsUZAnonOk : ReadM (CExpr .anon) := pure roleListConsUZAnon
def roleNonemptyUZAnonOk : ReadM (CExpr .anon) := pure roleNonemptyUZAnon
def roleNonemptyIntroUZAnonOk : ReadM (CExpr .anon) := pure roleNonemptyIntroUZAnon
def roleQuotUZAnonOk : ReadM (CExpr .anon) := pure roleQuotUZAnon
def roleQuotMkUZAnonOk : ReadM (CExpr .anon) := pure roleQuotMkUZAnon
def roleQuotIndUZAnonOk : ReadM (CExpr .anon) := pure roleQuotIndUZAnon
def roleQuotSoundUZAnonOk : ReadM (CExpr .anon) := pure roleQuotSoundUZAnon
def roleChoiceUZAnonOk : ReadM (CExpr .anon) := pure roleChoiceUZAnon
def roleSorryAxUZAnonOk : ReadM (CExpr .anon) := pure roleSorryAxUZAnon
def roleIfThenElseUZAnonOk : ReadM (CExpr .anon) := pure roleIfThenElseUZAnon
def roleListAppendUZAnonOk : ReadM (CExpr .anon) := pure roleListAppendUZAnon

@[inline] def internUnary0Role? {md : Mode} (k : CName md) : Option (CExpr md) :=
  match md, k with
  | .anon, .role .eq => some roleEqU0Anon
  | .anon, .role .eqRefl => some roleEqReflU0Anon
  | .anon, .role .punit => some rolePunitU0Anon
  | .anon, .role .punitUnit => some rolePunitUnitU0Anon
  | .anon, .role .list => some roleListU0Anon
  | .anon, .role .listNil => some roleListNilU0Anon
  | .anon, .role .listCons => some roleListConsU0Anon
  | .anon, .role .nonempty => some roleNonemptyU0Anon
  | .anon, .role .nonemptyIntro => some roleNonemptyIntroU0Anon
  | .anon, .role .quot => some roleQuotU0Anon
  | .anon, .role .quotMk => some roleQuotMkU0Anon
  | .anon, .role .quotInd => some roleQuotIndU0Anon
  | .anon, .role .quotSound => some roleQuotSoundU0Anon
  | .anon, .role .choice => some roleChoiceU0Anon
  | .anon, .role .sorryAx => some roleSorryAxU0Anon
  | .anon, .role .ifThenElse => some roleIfThenElseU0Anon
  | .anon, .role .listAppend => some roleListAppendU0Anon
  | _, _ => none

private theorem internUnary0Role?_sound {md : Mode} (k : CName md) (e : CExpr md)
    (h : internUnary0Role? k = some e) : e = .const k [.param 0] := by
  cases md with
  | «meta» | source => cases h
  | anon =>
    cases k with
    | id _ | aux _ _ => cases h
    | role r => cases r <;> cases h <;> rfl

@[inline] def internUnary0RoleOk? {md : Mode} (k : CName md) : Option (ReadM (CExpr md)) :=
  match md, k with
  | .anon, .role .eq => some roleEqU0AnonOk
  | .anon, .role .eqRefl => some roleEqReflU0AnonOk
  | .anon, .role .punit => some rolePunitU0AnonOk
  | .anon, .role .punitUnit => some rolePunitUnitU0AnonOk
  | .anon, .role .list => some roleListU0AnonOk
  | .anon, .role .listNil => some roleListNilU0AnonOk
  | .anon, .role .listCons => some roleListConsU0AnonOk
  | .anon, .role .nonempty => some roleNonemptyU0AnonOk
  | .anon, .role .nonemptyIntro => some roleNonemptyIntroU0AnonOk
  | .anon, .role .quot => some roleQuotU0AnonOk
  | .anon, .role .quotMk => some roleQuotMkU0AnonOk
  | .anon, .role .quotInd => some roleQuotIndU0AnonOk
  | .anon, .role .quotSound => some roleQuotSoundU0AnonOk
  | .anon, .role .choice => some roleChoiceU0AnonOk
  | .anon, .role .sorryAx => some roleSorryAxU0AnonOk
  | .anon, .role .ifThenElse => some roleIfThenElseU0AnonOk
  | .anon, .role .listAppend => some roleListAppendU0AnonOk
  | _, _ => none

private theorem internUnary0RoleOk?_sound {md : Mode} (k : CName md) (r : ReadM (CExpr md))
    (h : internUnary0RoleOk? k = some r) : r = .ok (.const k [.param 0]) := by
  cases md with
  | «meta» | source => cases h
  | anon =>
    cases k with
    | id _ | aux _ _ => cases h
    | role role => cases role <;> cases h <;> rfl

@[inline] def internUnaryZRole? {md : Mode} (k : CName md) : Option (CExpr md) :=
  match md, k with
  | .anon, .role .eq => some roleEqUZAnon
  | .anon, .role .eqRefl => some roleEqReflUZAnon
  | .anon, .role .punit => some rolePunitUZAnon
  | .anon, .role .punitUnit => some rolePunitUnitUZAnon
  | .anon, .role .list => some roleListUZAnon
  | .anon, .role .listNil => some roleListNilUZAnon
  | .anon, .role .listCons => some roleListConsUZAnon
  | .anon, .role .nonempty => some roleNonemptyUZAnon
  | .anon, .role .nonemptyIntro => some roleNonemptyIntroUZAnon
  | .anon, .role .quot => some roleQuotUZAnon
  | .anon, .role .quotMk => some roleQuotMkUZAnon
  | .anon, .role .quotInd => some roleQuotIndUZAnon
  | .anon, .role .quotSound => some roleQuotSoundUZAnon
  | .anon, .role .choice => some roleChoiceUZAnon
  | .anon, .role .sorryAx => some roleSorryAxUZAnon
  | .anon, .role .ifThenElse => some roleIfThenElseUZAnon
  | .anon, .role .listAppend => some roleListAppendUZAnon
  | _, _ => none

private theorem internUnaryZRole?_sound {md : Mode} (k : CName md) (e : CExpr md)
    (h : internUnaryZRole? k = some e) : e = .const k [.zero] := by
  cases md with
  | «meta» | source => cases h
  | anon =>
    cases k with
    | id _ | aux _ _ => cases h
    | role r => cases r <;> cases h <;> rfl

@[inline] def internUnaryZRoleOk? {md : Mode} (k : CName md) : Option (ReadM (CExpr md)) :=
  match md, k with
  | .anon, .role .eq => some roleEqUZAnonOk
  | .anon, .role .eqRefl => some roleEqReflUZAnonOk
  | .anon, .role .punit => some rolePunitUZAnonOk
  | .anon, .role .punitUnit => some rolePunitUnitUZAnonOk
  | .anon, .role .list => some roleListUZAnonOk
  | .anon, .role .listNil => some roleListNilUZAnonOk
  | .anon, .role .listCons => some roleListConsUZAnonOk
  | .anon, .role .nonempty => some roleNonemptyUZAnonOk
  | .anon, .role .nonemptyIntro => some roleNonemptyIntroUZAnonOk
  | .anon, .role .quot => some roleQuotUZAnonOk
  | .anon, .role .quotMk => some roleQuotMkUZAnonOk
  | .anon, .role .quotInd => some roleQuotIndUZAnonOk
  | .anon, .role .quotSound => some roleQuotSoundUZAnonOk
  | .anon, .role .choice => some roleChoiceUZAnonOk
  | .anon, .role .sorryAx => some roleSorryAxUZAnonOk
  | .anon, .role .ifThenElse => some roleIfThenElseUZAnonOk
  | .anon, .role .listAppend => some roleListAppendUZAnonOk
  | _, _ => none

private theorem internUnaryZRoleOk?_sound {md : Mode} (k : CName md) (r : ReadM (CExpr md))
    (h : internUnaryZRoleOk? k = some r) : r = .ok (.const k [.zero]) := by
  cases md with
  | «meta» | source => cases h
  | anon =>
    cases k with
    | id _ | aux _ _ => cases h
    | role role => cases role <;> cases h <;> rfl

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
  let ⟨nullary, hn, unary0, h0, unaryZ, hz⟩ := ic
  { nullary := nullary.insert k (internNullaryConst k)
    nullary_sound := fun k' e' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he, internNullaryConst_eq]
      · exact hn k' e' h'
    unary0, unary0_sound := h0, unaryZ, unaryZ_sound := hz }

def InternCache.insertUnary (ic : InternCache md) (k : CName md) : InternCache md :=
  let ic :=
    if ic.unary0.contains k then ic else
    let ⟨nullary, hn, unary0, h0, unaryZ, hz⟩ := ic
    { nullary, nullary_sound := hn
      unary0 := unary0.insert k (.const k lvlListParam0)
      unary0_sound := fun k' e' h' => by
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · next he => cases h'; rw [← beq_iff_eq.mp he]; rfl
        · exact h0 k' e' h'
      unaryZ, unaryZ_sound := hz }
  if ic.unaryZ.contains k then ic else
  let ⟨nullary, hn, unary0, h0, unaryZ, hz⟩ := ic
  { nullary, nullary_sound := hn, unary0, unary0_sound := h0
    unaryZ := unaryZ.insert k (.const k lvlListZero)
    unaryZ_sound := fun k' e' h' => by
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he => cases h'; rw [← beq_iff_eq.mp he]; rfl
      · exact hz k' e' h' }

def InternCache.insertByLvls (ic : InternCache md) (lvls : Nat) (k : CName md) :
    InternCache md :=
  match lvls with
  | 0 => ic.insertNullary k
  | 1 => ic.insertUnary k
  | _ => ic

/-- Seed an `InternCache` with common polymorphic prelude/standard roles. In
`.anon` mode hot unary roles are already handled by zero-probe static tables
(`internUnary0Role?`/`internUnaryZRole?`), so the dynamic hash maps start empty. -/
def InternCache.seedRoles (md : Mode) : InternCache md :=
  match md with
  | .anon => ∅
  | _ =>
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

@[inline, specialize md] def InternCache.constExpr0 (ic : @& InternCache md) (k : CName md) :
    CExpr md :=
  if ic.nullary.isEmpty then internNullaryConst k
  else match ic.nullary[k]? with
    | some e => e
    | none => internNullaryConst k

private theorem InternCache.constExpr0_eq (ic : InternCache md) (k : CName md) :
    ic.constExpr0 k = Ix.Kernel.Expr.const k [] := by
  unfold InternCache.constExpr0
  split
  · exact internNullaryConst_eq k
  · cases h : ic.nullary[k]? with
    | some e => exact ic.nullary_sound k e h
    | none => exact internNullaryConst_eq k

@[inline, specialize md] def InternCache.constExpr0Ok (ic : @& InternCache md) (k : CName md) :
    ReadM (CExpr md) :=
  if ic.nullary.isEmpty then internNullaryConstOk k
  else match ic.nullary[k]? with
    | some e => pure e
    | none => internNullaryConstOk k

private theorem InternCache.constExpr0Ok_eq (ic : InternCache md) (k : CName md) :
    ic.constExpr0Ok k = .ok (Ix.Kernel.Expr.const k []) := by
  unfold InternCache.constExpr0Ok
  split
  · exact internNullaryConstOk_eq k
  · cases h : ic.nullary[k]? with
    | some e => exact congrArg Except.ok (ic.nullary_sound k e h)
    | none => exact internNullaryConstOk_eq k

@[inline, specialize md] def InternCache.constExpr1 (ic : @& InternCache md) (k : CName md)
    (l : CLevel) : CExpr md :=
  match l with
  | .param 0 =>
    match internUnary0Role? k with
    | some e => e
    | none =>
      if ic.unary0.isEmpty then .const k lvlListParam0
      else match ic.unary0[k]? with
        | some e => e
        | none => .const k lvlListParam0
  | .zero =>
    match internUnaryZRole? k with
    | some e => e
    | none =>
      if ic.unaryZ.isEmpty then .const k lvlListZero
      else match ic.unaryZ[k]? with
        | some e => e
        | none => .const k lvlListZero
  | _ => .const k (internLevel1 l)

private theorem InternCache.constExpr1_eq (ic : InternCache md) (k : CName md) (l : CLevel) :
    ic.constExpr1 k l = Ix.Kernel.Expr.const k [l] := by
  match l with
  | .param 0 =>
    simp only [InternCache.constExpr1]
    cases hr : internUnary0Role? k with
    | some e => exact internUnary0Role?_sound k e hr
    | none =>
      dsimp only
      split
      · rfl
      · cases h : ic.unary0[k]? with
        | some e => exact ic.unary0_sound k e h
        | none => rfl
  | .zero =>
    simp only [InternCache.constExpr1]
    cases hr : internUnaryZRole? k with
    | some e => exact internUnaryZRole?_sound k e hr
    | none =>
      dsimp only
      split
      · rfl
      · cases h : ic.unaryZ[k]? with
        | some e => exact ic.unaryZ_sound k e h
        | none => rfl
  | .param (_ + 1) | .succ _ | .max _ _ | .imax _ _ =>
    simp [InternCache.constExpr1, internLevel1_eq]

@[inline, specialize md] def InternCache.constExpr (ic : @& InternCache md) (k : CName md)
    (ls : List CLevel) : CExpr md :=
  match ls with
  | [] => ic.constExpr0 k
  | [l] => ic.constExpr1 k l
  | [l1, l2] => .const k (internLevel2 l1 l2)
  | _ => .const k ls

private theorem InternCache.constExpr_eq (ic : InternCache md) (k : CName md) (ls : List CLevel) :
    ic.constExpr k ls = Ix.Kernel.Expr.const k ls := by
  match ls with
  | [] => exact ic.constExpr0_eq k
  | [l] => exact ic.constExpr1_eq k l
  | [l1, l2] => simp [InternCache.constExpr, internLevel2_eq]
  | _ :: _ :: _ :: _ => rfl

/-- Pre-resolved per-reference entry stored in `FastECx.refs`: resolves `cx.keyAt a`,
nullary `Expr.const`, interned unary `[.param 0]`/`[.zero]` `Expr.const` leaves, and
pre-cached `.nat`/`.str` literal expressions ONCE per `src.refs` slot so
`convExprFastWith` performs zero hash-table probes per AST occurrence. -/
inductive RefEntry (md : Mode) where
  | const (k : CName md) (nullary : ReadM (CExpr md))
      (unary0 : Option (ReadM (CExpr md))) (unaryZ : Option (ReadM (CExpr md)))
  | err (e : ReadError)
      (natExpr : Option (ReadM (CExpr md))) (strExpr : Option (ReadM (CExpr md)))

def RefEntry.Sound (ecx : ECx md) (a : Address) : RefEntry md → Prop
  | .const k nullary unary0 unaryZ =>
      ecx.cx.keyAt a = .ok k ∧
      nullary = .ok (.const k []) ∧
      (∀ r, unary0 = some r → r = .ok (.const k [.param 0])) ∧
      (∀ r, unaryZ = some r → r = .ok (.const k [.zero]))
  | .err e natExpr strExpr =>
      ecx.cx.keyAt a = .error e ∧
      (∀ r, natExpr = some r → r = (do pure (.lit (.natVal (← natOfBlob ecx.cx.blob a))))) ∧
      (∀ r, strExpr = some r → r = (do pure (.lit (.strVal (← strOfBlob ecx.cx.blob a)))))

@[specialize md] def mkRefEntry (ecx : @& ECx md) (lits : @& LitCache ecx.cx.blob)
    (ic : @& InternCache md) (a : Address) : RefEntry md :=
  match ecx.cx.keyAt a with
  | .ok k =>
    let nullary := ic.constExpr0Ok k
    let unary0 : Option (ReadM (CExpr md)) :=
      match internUnary0RoleOk? k with
      | some r => some r
      | none =>
        if ic.unary0.isEmpty then none
        else match ic.unary0[k]? with
          | some e => some (pure e)
          | none => none
    let unaryZ : Option (ReadM (CExpr md)) :=
      match internUnaryZRoleOk? k with
      | some r => some r
      | none =>
        if ic.unaryZ.isEmpty then none
        else match ic.unaryZ[k]? with
          | some e => some (pure e)
          | none => none
    .const k nullary unary0 unaryZ
  | .error e =>
    let natExpr : Option (ReadM (CExpr md)) :=
      if lits.nats.isEmpty then none
      else match lits.nats[a]? with
        | some (.ok n) => some (.ok (.lit (.natVal n)))
        | some (.error err) => some (.error err)
        | none => none
    let strExpr : Option (ReadM (CExpr md)) :=
      if lits.strs.isEmpty then none
      else match lits.strs[a]? with
        | some (.ok s) => some (.ok (.lit (.strVal s)))
        | some (.error err) => some (.error err)
        | none => none
    .err e natExpr strExpr

private theorem mkRefEntry_sound (ecx : ECx md) (lits : LitCache ecx.cx.blob)
    (ic : InternCache md) (a : Address) :
    (mkRefEntry ecx lits ic a).Sound ecx a := by
  unfold mkRefEntry
  cases hk : ecx.cx.keyAt a with
  | ok k =>
    refine ⟨hk, ic.constExpr0Ok_eq k, ?_, ?_⟩
    · intro r hr
      cases hrole : internUnary0RoleOk? k with
      | some r0 =>
        rw [hrole] at hr; cases hr
        exact internUnary0RoleOk?_sound k r hrole
      | none =>
        rw [hrole] at hr
        dsimp only at hr
        split at hr
        · cases hr
        · cases hmap : ic.unary0[k]? with
          | some e =>
            rw [hmap] at hr; cases hr
            exact congrArg Except.ok (ic.unary0_sound k e hmap)
          | none => rw [hmap] at hr; cases hr
    · intro r hr
      cases hrole : internUnaryZRoleOk? k with
      | some r0 =>
        rw [hrole] at hr; cases hr
        exact internUnaryZRoleOk?_sound k r hrole
      | none =>
        rw [hrole] at hr
        dsimp only at hr
        split at hr
        · cases hr
        · cases hmap : ic.unaryZ[k]? with
          | some e =>
            rw [hmap] at hr; cases hr
            exact congrArg Except.ok (ic.unaryZ_sound k e hmap)
          | none => rw [hmap] at hr; cases hr
  | error e =>
    refine ⟨hk, ?_, ?_⟩
    · intro r hr
      split at hr
      · cases hr
      · cases hn : lits.nats[a]? with
        | none => rw [hn] at hr; cases hr
        | some rn =>
          have hs := lits.nats_sound a rn hn
          rw [hn] at hr
          cases rn with
          | ok n => cases hr; rw [← hs]; rfl
          | error err => cases hr; rw [← hs]; rfl
    · intro r hr
      split at hr
      · cases hr
      · cases hn : lits.strs[a]? with
        | none => rw [hn] at hr; cases hr
        | some rs =>
          have hs := lits.strs_sound a rs hn
          rw [hn] at hr
          cases rs with
          | ok s => cases hr; rw [← hs]; rfl
          | error err => cases hr; rw [← hs]; rfl

/-- Per-member pre-resolved expression context: converts each `univs[i]` to a
pre-boxed `ReadM (CExpr md)` and each `refs[i]` to a `RefEntry` once per member
instead of once per reference occurrence. -/
structure FastECx (md : Mode) where
  ecx : ECx md
  ic : InternCache md
  sorts : Array (ReadM (CExpr md))
  sorts_eq : ∀ (i : Nat), sorts[i]? = ecx.univs[i]?.map (fun l => pure (.sort l))
  refs : Array (RefEntry md)
  refs_sound : ∀ (i : Nat),
    match ecx.src.refs[i]?, refs[i]? with
    | none, none => True
    | some a, some entry => entry.Sound ecx a
    | _, _ => False

def FastECx.mkWith (ecx : ECx md) (lits : LitCache ecx.cx.blob) (ic : InternCache md) :
    FastECx md :=
  let sorts := ecx.univs.map (fun l => pure (internSort l))
  let refs := ecx.src.refs.map (mkRefEntry ecx lits ic)
  { ecx, ic, sorts, refs
    sorts_eq := fun i => by
      simp only [sorts, Array.getElem?_map]
      cases ecx.univs[i]? <;> simp [internSort_eq]
    refs_sound := fun i => by
      simp only [refs, Array.getElem?_map]
      cases ecx.src.refs[i]? with
      | none => trivial
      | some a => exact mkRefEntry_sound ecx lits ic a }

def FastECx.mk' (ecx : ECx md) (ic : InternCache md) : FastECx md :=
  FastECx.mkWith ecx {} ic

/-- Right-to-left zero-allocation level-array conversion for `us.size ≥ 3`. -/
def levelsArrGo (univs : @& Array CLevel) (us : @& Array UInt64) (i : Nat)
    (acc : List CLevel) : ReadM (List CLevel) :=
  match i with
  | 0 => .ok acc
  | i' + 1 =>
    if h : i' < us.size then
      match univs[us[i'].toNat]? with
      | some l => levelsArrGo univs us i' (l :: acc)
      | none => malformed "universe table index is out of bounds"
    else
      levelsArrGo univs us i' acc

private theorem list_mapM_append_except {α β ε : Type} (f : α → Except ε β)
    (xs ys : List α) :
    (xs ++ ys).mapM f = (do let a ← xs.mapM f; let b ← ys.mapM f; pure (a ++ b)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.mapM_nil, bind, Except.bind, pure, Except.pure]
    cases ys.mapM f <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]
    cases f x with
    | error e => rfl
    | ok a =>
      cases xs.mapM f with
      | error e => rfl
      | ok as =>
        cases ys.mapM f with
        | error e => rfl
        | ok bs => rfl

private theorem list_mapM_level_error (e : ECx md) (xs : List UInt64) :
    ∀ err, xs.mapM e.level = .error err → err = .malformed "universe table index is out of bounds" := by
  induction xs with
  | nil => intro err h; cases h
  | cons u us ih =>
    intro err h
    simp only [List.mapM_cons, bind, Except.bind, ECx.level] at h
    cases hu : e.univs[u.toNat]? with
    | none =>
      rw [hu] at h
      simp only [malformed, throw, throwThe, MonadExceptOf.throw] at h
      cases h; rfl
    | some l =>
      rw [hu] at h
      dsimp only [pure, Except.pure] at h
      cases hm : us.mapM e.level with
      | error err' =>
        rw [hm] at h; cases h; exact ih err hm
      | ok ls =>
        rw [hm] at h; cases h

private theorem levelsArrGo_eq (e : ECx md) (us : Array UInt64) (i : Nat) (hi : i ≤ us.size) :
    ∀ acc, levelsArrGo e.univs us i acc =
      ((us.toList.take i).mapM e.level).map (· ++ acc) := by
  induction i with
  | zero =>
    intro acc
    rfl
  | succ i' ih =>
    intro acc
    have hlt : i' < us.size := Nat.lt_of_succ_le hi
    have htake : us.toList.take (i' + 1) = us.toList.take i' ++ [us[i']] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
      rfl
    rw [htake, list_mapM_append_except]
    simp only [levelsArrGo, hlt, dite_true, List.mapM_cons, List.mapM_nil, ECx.level]
    cases hu : e.univs[us[i'].toNat]? with
    | none =>
      dsimp only
      cases hm : (us.toList.take i').mapM e.level with
      | ok ls =>
        simp [bind, Except.bind, Except.map, malformed, throw, throwThe, MonadExceptOf.throw]
      | error err =>
        have herr := list_mapM_level_error e (us.toList.take i') err hm
        subst herr
        simp [bind, Except.bind, Except.map, malformed, throw, throwThe, MonadExceptOf.throw]
    | some l =>
      dsimp only
      rw [ih (Nat.le_of_lt hlt) (l :: acc)]
      cases (us.toList.take i').mapM e.level with
      | error err => rfl
      | ok ls => simp [bind, Except.bind, pure, Except.pure, Except.map]

private theorem levelsArrGo_full_eq (e : ECx md) (us : Array UInt64) :
    levelsArrGo e.univs us us.size [] = e.levels us := by
  rw [levelsArrGo_eq e us us.size (Nat.le_refl _) []]
  have htake : us.toList.take us.size = us.toList := List.take_of_length_le (by simp)
  rw [htake]
  unfold ECx.levels
  cases us.toList.mapM e.level with
  | error err => rfl
  | ok ls => simp [Except.map]

private theorem array_toList_size_one {α : Type} (xs : Array α) (h : xs.size = 1) :
    xs.toList = [xs[0]'(by omega)] := by
  cases xs with
  | mk l =>
    cases l with
    | nil => simp at h
    | cons a l' =>
      cases l' with
      | nil => rfl
      | cons _ _ => simp at h

private theorem array_toList_size_two {α : Type} (xs : Array α) (h : xs.size = 2) :
    xs.toList = [xs[0]'(by omega), xs[1]'(by omega)] := by
  cases xs with
  | mk l =>
    cases l with
    | nil => simp at h
    | cons a l' =>
      cases l' with
      | nil => simp at h
      | cons b l'' =>
        cases l'' with
        | nil => rfl
        | cons _ _ => simp at h

/-- Borrowed recursive core of expression conversion against pre-resolved member
tables `fcx`, pre-populated literal cache `lits`, and sharing table `tbl`. -/
@[specialize md] def convExprFastGo (fcx : @& FastECx md) (lits : @& LitCache fcx.ecx.cx.blob)
    (tbl : @& Array (ReadM (CExpr md))) : (@& Ixon.Expr) → ReadM (CExpr md)
  | .var i => internBvarOk i.toNat
  | .sort i =>
    match fcx.sorts[i.toNat]? with
    | some r => r
    | none => malformed "universe table index is out of bounds"
  | .ref i us =>
    match fcx.refs[i.toNat]? with
    | none => malformed "reference index is out of bounds"
    | some (.err e _ _) => .error e
    | some (.const k nullary u0 uZ) =>
      let n := us.size
      if h0 : n = 0 then
        nullary
      else if h1 : n = 1 then
        let u := us[0]'(by omega)
        match fcx.ecx.univs[u.toNat]? with
        | none => malformed "universe table index is out of bounds"
        | some l =>
          match l with
          | .param 0 =>
            match u0 with
            | some r => r
            | none => .ok (.const k lvlListParam0)
          | .zero =>
            match uZ with
            | some r => r
            | none => .ok (.const k lvlListZero)
          | _ => .ok (.const k (internLevel1 l))
      else if h2 : n = 2 then
        let u1 := us[0]'(by omega)
        let u2 := us[1]'(by omega)
        match fcx.ecx.univs[u1.toNat]? with
        | none => malformed "universe table index is out of bounds"
        | some l1 =>
          match fcx.ecx.univs[u2.toNat]? with
          | none => malformed "universe table index is out of bounds"
          | some l2 => .ok (.const k (internLevel2 l1 l2))
      else
        match levelsArrGo fcx.ecx.univs us n [] with
        | .error e => .error e
        | .ok ls => .ok (.const k ls)
  | .recur i us =>
    match fcx.ecx.self i.toNat with
    | none => malformed "recursive reference is outside its block"
    | some n =>
      match n with
      | .error e => .error e
      | .ok k =>
        let sz := us.size
        if h0 : sz = 0 then
          fcx.ic.constExpr0Ok k
        else if h1 : sz = 1 then
          let u := us[0]'(by omega)
          match fcx.ecx.univs[u.toNat]? with
          | none => malformed "universe table index is out of bounds"
          | some l => .ok (fcx.ic.constExpr1 k l)
        else if h2 : sz = 2 then
          let u1 := us[0]'(by omega)
          let u2 := us[1]'(by omega)
          match fcx.ecx.univs[u1.toNat]? with
          | none => malformed "universe table index is out of bounds"
          | some l1 =>
            match fcx.ecx.univs[u2.toNat]? with
            | none => malformed "universe table index is out of bounds"
            | some l2 => .ok (.const k (internLevel2 l1 l2))
        else
          match levelsArrGo fcx.ecx.univs us sz [] with
          | .error e => .error e
          | .ok ls => .ok (.const k ls)
  | .prj i field v =>
    match fcx.refs[i.toNat]? with
    | none => malformed "reference index is out of bounds"
    | some (.err e _ _) => .error e
    | some (.const k _ _ _) =>
      match convExprFastGo fcx lits tbl v with
      | .error e => .error e
      | .ok v' => .ok (.proj k field.toNat v')
  | .str i =>
    match fcx.refs[i.toNat]? with
    | some (.err _ _ (some r)) => r
    | _ =>
      match fcx.ecx.strAtWith lits i with
      | .error e => .error e
      | .ok s => .ok (.lit (.strVal s))
  | .nat i =>
    match fcx.refs[i.toNat]? with
    | some (.err _ (some r) _) => r
    | _ =>
      match fcx.ecx.natAtWith lits i with
      | .error e => .error e
      | .ok n => .ok (.lit (.natVal n))
  | .app f a =>
    match convExprFastGo fcx lits tbl f with
    | .error e => .error e
    | .ok f' =>
      match convExprFastGo fcx lits tbl a with
      | .error e => .error e
      | .ok a' => .ok (.app f' a')
  | .lam t b =>
    match convExprFastGo fcx lits tbl t with
    | .error e => .error e
    | .ok t' =>
      match convExprFastGo fcx lits tbl b with
      | .error e => .error e
      | .ok b' => .ok (.lam t' b' BinderMeta.leanNever)
  | .all t b =>
    match convExprFastGo fcx lits tbl t with
    | .error e => .error e
    | .ok t' =>
      match convExprFastGo fcx lits tbl b with
      | .error e => .error e
      | .ok b' => .ok (.forallE t' b' BinderMeta.leanNever)
  | .letE nonDep _ t v b =>
    match convExprFastGo fcx lits tbl t with
    | .error e => .error e
    | .ok t' =>
      match convExprFastGo fcx lits tbl v with
      | .error e => .error e
      | .ok v' =>
        match convExprFastGo fcx lits tbl b with
        | .error e => .error e
        | .ok b' => .ok (.letE t' v' b' { nonDep })
  | .share i =>
    match tbl[i.toNat]? with
    | some r => r
    | none => malformed "sharing reference is not to an earlier entry"

/-- Expression conversion against a pre-populated literal cache `lits` and
pre-resolved member tables `fcx`. -/
@[inline, specialize md] def convExprFastWith (fcx : FastECx md) (lits : LitCache fcx.ecx.cx.blob)
    (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) : ReadM (CExpr md) :=
  convExprFastGo fcx lits tbl x

private theorem convExprFastGo_eq (fcx : FastECx md) (lits : LitCache fcx.ecx.cx.blob)
    (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) :
    convExprFastGo fcx lits tbl x = convExpr fcx.ecx tbl x := by
  induction x with
  | var i => exact internBvarOk_eq i.toNat
  | share _ => rfl
  | sort i =>
    simp only [convExprFastGo, convExpr, ECx.level, fcx.sorts_eq]
    cases fcx.ecx.univs[i.toNat]? <;> rfl
  | ref i us =>
    simp only [convExprFastGo, convExpr, ECx.keyAt]
    have hrf := fcx.refs_sound i.toNat
    cases hr : fcx.ecx.src.refs[i.toNat]? <;> cases hre : fcx.refs[i.toNat]? <;>
      simp only [hr, hre] at hrf
    · rfl
    · next a entry =>
      cases entry with
      | err e natE strE =>
        rcases hrf with ⟨hk, _, _⟩
        simp only [hk, bind, Except.bind]
      | const k nullary u0 uZ =>
        rcases hrf with ⟨hk, hnull, hu0, huZ⟩
        simp only [hk, bind, Except.bind]
        by_cases h0 : us.size = 0
        · simp only [h0, dite_true]
          have hnil : us.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
          simp only [ECx.levels, hnil, List.mapM_nil, hnull]; rfl
        · simp only [h0, dite_false]
          by_cases h1 : us.size = 1
          · simp only [h1, dite_true]
            have hlist := array_toList_size_one us h1
            simp only [ECx.levels, hlist, List.mapM_cons, List.mapM_nil, ECx.level, bind, Except.bind]
            cases hl : fcx.ecx.univs[(us[0]'(by omega)).toNat]? with
            | none => rfl
            | some l =>
              cases l with
              | param n =>
                cases n with
                | zero =>
                  cases h0' : u0 with
                  | some r => exact hu0 r h0'
                  | none => rfl
                | succ m =>
                  simp only [internLevel1_eq]; rfl
              | zero =>
                cases hz' : uZ with
                | some r => exact huZ r hz'
                | none => rfl
              | succ _ | max _ _ | imax _ _ =>
                simp only [internLevel1_eq]; rfl
          · simp only [h1, dite_false]
            by_cases h2 : us.size = 2
            · simp only [h2, dite_true]
              have hlist := array_toList_size_two us h2
              simp only [ECx.levels, hlist, List.mapM_cons, List.mapM_nil, ECx.level, bind, Except.bind]
              cases fcx.ecx.univs[(us[0]'(by omega)).toNat]? with
              | none => rfl
              | some l1 =>
                cases fcx.ecx.univs[(us[1]'(by omega)).toNat]? with
                | none => rfl
                | some l2 =>
                  simp only [internLevel2_eq]; rfl
            · simp only [h2, dite_false]
              rw [levelsArrGo_full_eq]
              cases fcx.ecx.levels us <;> rfl
  | recur i us =>
    simp only [convExprFastGo, convExpr]
    cases fcx.ecx.self i.toNat with
    | none => rfl
    | some rn =>
      cases rn with
      | error e => rfl
      | ok k =>
        dsimp only [bind, Except.bind]
        by_cases h0 : us.size = 0
        · simp only [h0, dite_true]
          have hnil : us.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
          simp only [ECx.levels, hnil, List.mapM_nil, InternCache.constExpr0Ok_eq]; rfl
        · simp only [h0, dite_false]
          by_cases h1 : us.size = 1
          · simp only [h1, dite_true]
            have hlist := array_toList_size_one us h1
            simp only [ECx.levels, hlist, List.mapM_cons, List.mapM_nil, ECx.level, bind, Except.bind]
            cases fcx.ecx.univs[(us[0]'(by omega)).toNat]? with
            | none => rfl
            | some l => simp only [InternCache.constExpr1_eq]; rfl
          · simp only [h1, dite_false]
            by_cases h2 : us.size = 2
            · simp only [h2, dite_true]
              have hlist := array_toList_size_two us h2
              simp only [ECx.levels, hlist, List.mapM_cons, List.mapM_nil, ECx.level, bind, Except.bind]
              cases fcx.ecx.univs[(us[0]'(by omega)).toNat]? with
              | none => rfl
              | some l1 =>
                cases fcx.ecx.univs[(us[1]'(by omega)).toNat]? with
                | none => rfl
                | some l2 => simp only [internLevel2_eq]; rfl
            · simp only [h2, dite_false]
              rw [levelsArrGo_full_eq]
              cases fcx.ecx.levels us <;> rfl
  | prj i field v ih =>
    simp only [convExprFastGo, convExpr, ECx.keyAt, ih]
    have hrf := fcx.refs_sound i.toNat
    cases hr : fcx.ecx.src.refs[i.toNat]? <;> cases hre : fcx.refs[i.toNat]? <;>
      simp only [hr, hre] at hrf
    · rfl
    · next a entry =>
      cases entry with
      | err e _ _ =>
        rcases hrf with ⟨hk, _, _⟩
        simp only [hk, bind, Except.bind]
      | const k _ _ _ =>
        rcases hrf with ⟨hk, _, _, _⟩
        simp only [hk, bind, Except.bind]
        cases convExpr fcx.ecx tbl v <;> rfl
  | str i =>
    simp only [convExprFastGo, convExpr]
    have hfallback :
        ((match fcx.ecx.strAtWith lits i with
          | .error e => .error e
          | .ok s => .ok (.lit (.strVal s))) : ReadM (CExpr md)) =
        (do
          let bytes ← fcx.ecx.blobAt i
          let some s := String.fromUTF8? bytes | malformed "string literal is not valid UTF-8"
          pure (.lit (.strVal s))) := by
      rw [ECx.strAtWith_eq]
      cases fcx.ecx.blobAt i with
      | error _ => rfl
      | ok bytes =>
        cases h : String.fromUTF8? bytes <;>
          simp [h, bind, Except.bind, pure, Except.pure, malformed, throw, throwThe, MonadExceptOf.throw]
    have hrf := fcx.refs_sound i.toNat
    cases hr : fcx.ecx.src.refs[i.toNat]? <;> cases hre : fcx.refs[i.toNat]? <;>
      simp only [hr, hre] at hrf
    · exact hfallback
    · next a entry =>
      cases entry with
      | const _ _ _ _ => exact hfallback
      | err e natE strE =>
        cases hs : strE with
        | none => exact hfallback
        | some r =>
          rcases hrf with ⟨_, _, hstr⟩
          rw [hstr r hs]
          unfold ECx.blobAt strOfBlob
          rw [hr]
          dsimp only
          cases fcx.ecx.cx.blob a with
          | none => rfl
          | some bytes => dsimp only [bind, Except.bind, pure, Except.pure]; cases String.fromUTF8? bytes <;> rfl
  | nat i =>
    simp only [convExprFastGo, convExpr]
    have hfallback :
        ((match fcx.ecx.natAtWith lits i with
          | .error e => .error e
          | .ok n => .ok (.lit (.natVal n))) : ReadM (CExpr md)) =
        (do pure (.lit (.natVal (← fcx.ecx.natAt i)))) := by
      rw [ECx.natAtWith_eq]
      cases fcx.ecx.natAt i <;> rfl
    have hrf := fcx.refs_sound i.toNat
    cases hr : fcx.ecx.src.refs[i.toNat]? <;> cases hre : fcx.refs[i.toNat]? <;>
      simp only [hr, hre] at hrf
    · exact hfallback
    · next a entry =>
      cases entry with
      | const _ _ _ _ => exact hfallback
      | err e natE strE =>
        cases hn : natE with
        | none => exact hfallback
        | some r =>
          rcases hrf with ⟨_, hnat, _⟩
          rw [hnat r hn]
          unfold ECx.natAt ECx.blobAt natOfBlob
          rw [hr]
          dsimp only
          cases fcx.ecx.cx.blob a <;> rfl
  | app f a ihf iha =>
    simp only [convExprFastGo, convExpr, ihf, iha]
    cases convExpr fcx.ecx tbl f with
    | error _ => rfl
    | ok f' => cases convExpr fcx.ecx tbl a <;> rfl
  | lam t b iht ihb =>
    simp only [convExprFastGo, convExpr, iht, ihb]
    cases convExpr fcx.ecx tbl t with
    | error _ => rfl
    | ok t' => cases convExpr fcx.ecx tbl b <;> rfl
  | all t b iht ihb =>
    simp only [convExprFastGo, convExpr, iht, ihb]
    cases convExpr fcx.ecx tbl t with
    | error _ => rfl
    | ok t' => cases convExpr fcx.ecx tbl b <;> rfl
  | letE nonDep _ t v b iht ihv ihb =>
    simp only [convExprFastGo, convExpr, iht, ihv, ihb]
    cases convExpr fcx.ecx tbl t with
    | error _ => rfl
    | ok t' =>
      cases convExpr fcx.ecx tbl v with
      | error _ => rfl
      | ok v' => cases convExpr fcx.ecx tbl b <;> rfl

private theorem convExprFastWith_eq (fcx : FastECx md) (lits : LitCache fcx.ecx.cx.blob)
    (tbl : Array (ReadM (CExpr md))) (x : Ixon.Expr) :
    convExprFastWith fcx lits tbl x = convExpr fcx.ecx tbl x :=
  convExprFastGo_eq fcx lits tbl x

/-- Fast member reader holding a pre-resolved `FastECx` alongside the sharing table. -/
structure FastMemberReader (md : Mode) where
  fcx : FastECx md
  tbl : Array (ReadM (CExpr md))

/-- RC-linear loop building the sharing table without closure allocations or
`tbl` reference-count bumps. -/
@[specialize md] def mkSharingTblLoop (fcx : @& FastECx md) (lits : @& LitCache fcx.ecx.cx.blob)
    (sharing : @& Array Ixon.Expr) (i : Nat) (tbl : Array (ReadM (CExpr md))) :
    Array (ReadM (CExpr md)) :=
  if h : i < sharing.size then
    let r := convExprFastGo fcx lits tbl sharing[i]
    mkSharingTblLoop fcx lits sharing (i + 1) (tbl.push r)
  else tbl
termination_by sharing.size - i

private theorem mkSharingTblLoop_eq (fcx : FastECx md) (lits : LitCache fcx.ecx.cx.blob)
    (sharing : Array Ixon.Expr) (i : Nat) (tbl : Array (ReadM (CExpr md))) :
    mkSharingTblLoop fcx lits sharing i tbl =
      (sharing.toList.drop i).foldl (fun t entry => t.push (convExpr fcx.ecx t entry)) tbl := by
  if h : i < sharing.size then
    rw [mkSharingTblLoop, dif_pos h]
    have hdrop : sharing.toList.drop i = sharing[i] :: sharing.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]
      rfl
    rw [hdrop, List.foldl_cons, convExprFastGo_eq]
    exact mkSharingTblLoop_eq fcx lits sharing (i + 1) (tbl.push (convExpr fcx.ecx tbl sharing[i]))
  else
    rw [mkSharingTblLoop, dif_neg h]
    have hge : sharing.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
termination_by sharing.size - i

@[specialize md] def FastMemberReader.mk' (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) : FastMemberReader md :=
  let ecx : ECx md := ⟨cx, src, src.univs.map (convUniv param), self⟩
  let fcx := FastECx.mkWith ecx lits ic
  ⟨fcx, mkSharingTblLoop fcx lits src.sharing 0 (Array.mkEmpty src.sharing.size)⟩

@[specialize md] def FastMemberReader.read (m : FastMemberReader md) (lits : LitCache m.fcx.ecx.cx.blob)
    (e : Ixon.Expr) : ReadM (CExpr md) :=
  convExprFastGo m.fcx lits m.tbl e

private theorem FastMemberReader.mk'_tbl_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) :
    (FastMemberReader.mk' cx lits ic src param self).tbl =
      (MemberReader.mk' cx src param self).tbl := by
  unfold FastMemberReader.mk' MemberReader.mk'
  dsimp only [Id.run, bind, pure]
  rw [array_forIn_id_yield_eq_foldl]
  have h := mkSharingTblLoop_eq
    (FastECx.mkWith ⟨cx, src, src.univs.map (convUniv param), self⟩ lits ic)
    lits src.sharing 0 (Array.mkEmpty src.sharing.size)
  exact h.trans (by rw [List.drop_zero]; simp [Array.foldl_toList, FastECx.mkWith])

private theorem FastMemberReader.mk'_read_eq (cx : Ctx md) (lits lits' : LitCache cx.blob)
    (ic : InternCache md) (src : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (e : Ixon.Expr) :
    (FastMemberReader.mk' cx lits ic src param self).read lits' e =
      (MemberReader.mk' cx src param self).read e := by
  have htbl := FastMemberReader.mk'_tbl_eq cx lits ic src param self
  unfold FastMemberReader.read MemberReader.read
  rw [htbl]
  exact convExprFastGo_eq (FastMemberReader.mk' cx lits ic src param self).fcx lits' _ e
/-! ## Memoized record and stream reading (`@[csimp]` replacements)

These helpers share one `LitCache cx.blob` across every expression of a record
and across every record of a stream, so repeated `.nat` and `.str` literal blobs
are converted at most once per distinct blob address (`IX-39`). Each helper is
proved equal to its uncached counterpart on standard axioms only, keeping all
existing logical definitions and theorems unchanged. -/

def lvlParamsRange : Array (List LevelParam) :=
  (Array.range 16).map List.range

@[inline] def internLevelParams (n : Nat) : List LevelParam :=
  if h : n < 16 then lvlParamsRange[n]'(by simp [lvlParamsRange]; exact h) else List.range n

private theorem internLevelParams_eq (n : Nat) : internLevelParams n = List.range n := by
  simp only [internLevelParams]
  split
  · simp [lvlParamsRange]
  · rfl

private theorem selfKeys_getElem?_eq (cx : Ctx md) (owner : Address) (n : Nat) :
    (fun i => ((Array.range n).map fun j => cx.memberKey (.member owner j))[i]?) =
    (fun i => if i < n then some (cx.memberKey (.member owner i)) else none) := by
  funext i
  rw [Array.getElem?_map, Array.getElem?_range]
  split <;> rfl

@[inline] def selfKeyAt (keys : @& Array (ReadM (CName md))) (cx : Ctx md)
    (owner : Address) (i : Nat) : ReadM (CName md) :=
  match keys[i]? with
  | some kr => kr
  | none => cx.memberKey (.member owner i)

private theorem selfKeyAt_eq (cx : Ctx md) (owner : Address) (n i : Nat) :
    selfKeyAt ((Array.range n).map fun j => cx.memberKey (.member owner j)) cx owner i =
      cx.memberKey (.member owner i) := by
  unfold selfKeyAt
  rw [Array.getElem?_map, Array.getElem?_range]
  by_cases h : i < n <;> simp [h]

@[specialize md] def readDefinitionWithKey (cx : Ctx md) (st : State md) (heights : CName md → Nat)
    (ref : ConstRef Address) (keyR : ReadM (CName md)) (lps : List LevelParam)
    (mr : FastMemberReader md) (lits : LitCache mr.fcx.ecx.cx.blob) (d : Ixon.Definition) :
    ReadM (CDecl md × Bool) := do
  let name ← keyR
  let cv : CVal md := ⟨name, lps, ← mr.read lits d.typ⟩
  let value ← mr.read lits d.value
  lowerDefinition (cx.hint ref) st heights cv value d.kind d.safety

@[specialize md] def readDefinitionWith (cx : Ctx md) (st : State md) (heights : CName md → Nat)
    (ref : ConstRef Address) (lps : List LevelParam) (mr : FastMemberReader md)
    (lits : LitCache mr.fcx.ecx.cx.blob) (d : Ixon.Definition) : ReadM (CDecl md × Bool) :=
  readDefinitionWithKey cx st heights ref (cx.memberKey ref) lps mr lits d

private theorem readDefinitionWithKey_mk'With_eq (cx : Ctx md) (st : State md)
    (heights : CName md → Nat) (ref : ConstRef Address) (lps : List LevelParam)
    (lits lits' : LitCache cx.blob) (ic : InternCache md) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md))) (d : Ixon.Definition) :
    readDefinitionWithKey cx st heights ref (cx.memberKey ref) lps
        (FastMemberReader.mk' cx lits ic src param self) lits' d =
      readDefinition cx st heights ref lps (MemberReader.mk' cx src param self) d := by
  unfold readDefinitionWithKey readDefinition
  simp only [FastMemberReader.mk'_read_eq]

private theorem readDefinitionWith_mk'With_eq (cx : Ctx md) (st : State md)
    (heights : CName md → Nat) (ref : ConstRef Address) (lps : List LevelParam)
    (lits lits' : LitCache cx.blob) (ic : InternCache md) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md))) (d : Ixon.Definition) :
    readDefinitionWith cx st heights ref lps (FastMemberReader.mk' cx lits ic src param self) lits' d =
      readDefinition cx st heights ref lps (MemberReader.mk' cx src param self) d :=
  readDefinitionWithKey_mk'With_eq cx st heights ref lps lits lits' ic src param self d

@[inline] def recSelfOf (cx : Ctx md) (rOwner : Address) (rc : Ixon.Constant) (key : CName md) :
    Nat → Option (ReadM (CName md)) :=
  match rc.info with
  | .muts rms =>
    let keys := (Array.range rms.size).map fun i => cx.memberKey (.member rOwner i)
    fun i => keys[i]?
  | _ => fun i => if i == 0 then some (pure key) else none

private theorem recSelfOf_eq (cx : Ctx md) (rOwner : Address) (rc : Ixon.Constant) (key : CName md) :
    recSelfOf cx rOwner rc key =
      (fun i => match rc.info with
        | .muts rms => if i < rms.size then some (cx.memberKey (.member rOwner i)) else none
        | _ => if i == 0 then some (pure key) else none) := by
  unfold recSelfOf
  cases rc.info with
  | muts rms => exact selfKeys_getElem?_eq cx rOwner rms.size
  | defn _ | axio _ | quot _ | recr _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => rfl

def readRecursorWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (blockLps : List LevelParam) (ref : ConstRef Address) (entry : RecEntry) :
    ReadM (CVal md × RecCounts × List (Ix.Kernel.RecRule md)) := do
  let .member rOwner j := ref | malformed "recursor reference is a constructor"
  let some rc := cx.store rOwner | malformed "recursor record is missing"
  let some (_, r) := (recursorMembers rc).find? (·.1 == j) | malformed "recursor member is missing"
  if r.isUnsafe then declined "unsafe inductive declaration"
  let key ← cx.memberKey ref
  let rself := recSelfOf cx rOwner rc key
  let lps := recLps entry.large blockLps
  let lits := if lits.nats.isEmpty && lits.strs.isEmpty then lits.addConst cx.blob rc else lits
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
  cases ref with
  | ctor _ _ _ => rfl
  | member rOwner j =>
    dsimp only
    cases cx.store rOwner with
    | none => rfl
    | some rc =>
      dsimp only
      simp only [FastMemberReader.mk'_read_eq, recSelfOf_eq]
      cases rc.info <;> rfl

def lowerTwinWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (twins : Array (ConstRef Address × RecEntry)) : ReadM (Read md) := do
  let some (_, firstEntry) := twins[0]? | pure {}
  let b := firstEntry.block
  unless twins.all (·.2.block == b) do malformed "recursor block eliminates multiple inductive blocks"
  let some shape := cx.index.blocks[b]?
    | declined "recursor whose inductive block is not in the input"
  let some bc := cx.store b | malformed "inductive block is missing"
  let .muts bms := bc.info | malformed "inductive block is not a mutual block"
  let selfKeys := (Array.range bms.size).map fun i => cx.memberKey (.member b i)
  let self : Nat → Option (ReadM (CName md)) := fun i => selfKeys[i]?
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
  let blockLps := internLevelParams first.lvls.toNat
  let lits := if lits.nats.isEmpty && lits.strs.isEmpty then lits.addConst cx.blob bc else lits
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
  simp only [FastMemberReader.mk'_read_eq, readRecursorWith_eq,
    selfKeys_getElem?_eq, internLevelParams_eq]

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

def readInductiveWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    ReadM (Read md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let selfKeys := (Array.range ms.size).map fun i => cx.memberKey (.member owner i)
  let self : Nat → Option (ReadM (CName md)) := fun i => selfKeys[i]?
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
  let blockLps := internLevelParams first.lvls.toNat
  let mrInd := FastMemberReader.mk' cx lits ic c id self
  let mut types : Array (CVal md × Nat × Nat) := #[]
  for (i, ind) in indcs do
    types := types.push (⟨← selfKeyAt selfKeys cx owner i,
      internLevelParams ind.lvls.toNat, ← mrInd.read lits ind.typ⟩,
      ind.params.toNat, ind.indices.toNat)
  let mut ctors : Array (CVal md × Nat × Nat) := #[]
  let mut ctorNames : Array (List (CName md)) := #[]
  for (i, ind) in indcs do
    let mut names : List (CName md) := []
    for (ctor, j) in ind.ctors.zipIdx do
      unless ctor.cidx.toNat == j do malformed "constructor index differs from its position"
      if ctor.isUnsafe then declined "unsafe inductive declaration"
      let cv : CVal md :=
        ⟨← cx.memberKey (.ctor owner i j), internLevelParams ctor.lvls.toNat,
          ← mrInd.read lits ctor.typ⟩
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

private theorem readInductiveWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    readInductiveWith cx lits ic st owner c ms = readInductive cx st owner c ms := by
  unfold readInductiveWith readInductive
  simp only [FastMemberReader.mk'_read_eq, readRecursorWith_eq,
    selfKeys_getElem?_eq, selfKeyAt_eq, internLevelParams_eq]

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

@[specialize md] def readRecordWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) : ReadM (Read md) := do
  match c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ =>
    if (resolveSource cx.store owner c).isNone then
      malformed "projection record has invalid tables, owner, kind, or position"
    pure {}
  | .defn d =>
    let keyR := cx.memberKey (.member owner 0)
    let self : Nat → Option (ReadM (CName md)) := fun i => if i == 0 then some keyR else none
    let (decl, rw) ← readDefinitionWithKey cx st (st.heights.getD · 0) (.member owner 0) keyR
      (internLevelParams d.lvls.toNat) (FastMemberReader.mk' cx lits ic c id self) lits d
    pure { decls := #[decl], projRewrites := if rw then 1 else 0 }
  | .recr _ =>
    if cx.index.recs.contains (.member owner 0) then pure {}
    else if let some entry := cx.index.twins[ConstRef.member owner 0]? then
      lowerTwinWith cx lits ic #[(.member owner 0, entry)]
    else declined "recursor whose inductive block is not in the input"
  | .axio a =>
    if a.isUnsafe then declined "unsafe axiom"
    let mr := FastMemberReader.mk' cx lits ic c id (fun _ => none)
    let cv : CVal md := ⟨← cx.memberKey (.member owner 0), internLevelParams a.lvls.toNat, ← mr.read lits a.typ⟩
    pure { decls := #[Ix.Kernel.Declaration.axiomDecl cv] }
  | .quot q =>
    let mr := FastMemberReader.mk' cx lits ic c id (fun _ => none)
    let cv : CVal md := ⟨← cx.memberKey (.member owner 0), internLevelParams q.lvls.toNat, ← mr.read lits q.typ⟩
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
      let selfKeys := (Array.range ms.size).map fun i => cx.memberKey (.member owner i)
      let self : Nat → Option (ReadM (CName md)) := fun i => selfKeys[i]?
      let mr := FastMemberReader.mk' cx lits ic c id self
      let mut blockHeights : Std.HashMap (CName md) Nat := {}
      let mut out : Array (CDecl md) := #[]
      let mut rewrites := 0
      for i in order do
        let heights : CName md → Nat := fun n => blockHeights.getD n (st.heights.getD n 0)
        let (decl, rw) ← readDefinitionWithKey cx st heights (.member owner i)
          (selfKeyAt selfKeys cx owner i)
          (internLevelParams defs[i]!.lvls.toNat) mr lits defs[i]!
        if let .defnDecl cv _ h := decl then
          blockHeights := blockHeights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h)
        if rw then rewrites := rewrites + 1
        out := out.push decl
      pure { decls := out, projRewrites := rewrites }
    else malformed "a block mixes recursors and definitions"

theorem readRecordWith_eq (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (st : State md) (owner : Address) (c : Ixon.Constant) :
    readRecordWith cx lits ic st owner c = readRecord cx st owner c := by
  unfold readRecordWith readRecord
  simp only [readDefinitionWithKey_mk'With_eq, FastMemberReader.mk'_read_eq,
    lowerTwinWith_eq, lowerTwinsWith_eq, readInductiveWith_eq, finishInductiveReadWith_eq,
    selfKeys_getElem?_eq, selfKeyAt_eq, internLevelParams_eq]

/-- Read one record against a prebuilt cross-declaration `InternCache` (for
parallel host pre-reading). Proved equal to `readRecord` (`readRecordWithIntern_eq`). -/
def readRecordWithIntern (cx : Ctx md) (ic : InternCache md) (st : State md)
    (owner : Address) (c : Ixon.Constant) : ReadM (Read md) :=
  readRecordWith cx (LitCache.addConst cx.blob c {}) ic st owner c

theorem readRecordWithIntern_eq (cx : Ctx md) (ic : InternCache md) (st : State md)
    (owner : Address) (c : Ixon.Constant) :
    readRecordWithIntern cx ic st owner c = readRecord cx st owner c :=
  readRecordWith_eq cx _ ic st owner c

def readInductiveBareWith (cx : Ctx md) (lits : LitCache cx.blob) (ic : InternCache md)
    (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) : ReadM (Read md) := do
  let some shape := blockShapeOf cx.index owner ms
    | declined "inductive block without a recursor in the input"
  let selfKeys := (Array.range ms.size).map fun i => cx.memberKey (.member owner i)
  let self : Nat → Option (ReadM (CName md)) := fun i => selfKeys[i]?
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
  let blockLps := internLevelParams first.lvls.toNat
  let mrInd := FastMemberReader.mk' cx lits ic c id self
  let mut types : Array (CVal md × Nat × Nat) := #[]
  for (i, ind) in indcs do
    types := types.push (⟨← selfKeyAt selfKeys cx owner i,
      internLevelParams ind.lvls.toNat, ← mrInd.read lits ind.typ⟩,
      ind.params.toNat, ind.indices.toNat)
  let mut ctors : Array (CVal md × Nat × Nat) := #[]
  let mut ctorNames : Array (List (CName md)) := #[]
  for (i, ind) in indcs do
    let mut names : List (CName md) := []
    for (ctor, j) in ind.ctors.zipIdx do
      unless ctor.cidx.toNat == j do malformed "constructor index differs from its position"
      if ctor.isUnsafe then declined "unsafe inductive declaration"
      let cv : CVal md :=
        ⟨← cx.memberKey (.ctor owner i j), internLevelParams ctor.lvls.toNat,
          ← mrInd.read lits ctor.typ⟩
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

private theorem readInductiveBareWith_eq (cx : Ctx md) (lits : LitCache cx.blob)
    (ic : InternCache md) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    readInductiveBareWith cx lits ic owner c ms = readInductiveBare cx owner c ms := by
  unfold readInductiveBareWith readInductiveBare
  simp only [FastMemberReader.mk'_read_eq, readRecursorWith_eq,
    selfKeys_getElem?_eq, selfKeyAt_eq, internLevelParams_eq]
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
def readRecordsFastLoop (cx : Ctx md)
    (step : LitCache cx.blob → InternCache md → State md → Address → Ixon.Constant → ReadM (Read md)) :
    List ((Address × Ixon.Constant) × Nat) →
    LitCache cx.blob → InternCache md → Std.HashSet Address → State md → Array (CDecl md) →
    Except (ReadError × Nat) (State md × Array (CDecl md))
  | [], _, _, _, st, out => pure (st, out)
  | ((a, c), i) :: rest, lits, ic, seen, st, out =>
    if seen.contains a then throw (.malformed s!"duplicate record address {a}", i)
    else
      let seen := seen.insert a
      let lits := lits.addConst cx.blob c
      let ic := ic.addConst cx a c
      match step lits ic st a c with
      | .ok r => readRecordsFastLoop cx step rest lits ic seen (st.commit r) (out ++ r.decls)
      | .error e => throw (e, i)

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
  induction l with
  | nil =>
    intro lits ic seen st out
    rfl
  | cons hd tl ih =>
    intro lits ic seen st out
    rcases hd with ⟨⟨a, c⟩, i⟩
    simp only [readRecordsFastLoop, List.forIn_cons]
    by_cases hseen : seen.contains a
    · simp only [hseen, ↓reduceIte]
      rfl
    · simp only [hseen]
      rw [hstep (lits.addConst cx.blob c) (ic.addConst cx a c) st a c]
      cases hres : stepSlow st a c with
      | error e => rfl
      | ok r =>
        exact ih (lits.addConst cx.blob c) (ic.addConst cx a c) (seen.insert a) (st.commit r) (out ++ r.decls)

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

/-! ### Zero-allocation `literalKinds` and slice-parallel `literalEdges` (`@[csimp]`) -/

def litPairFF : Bool × Bool := (false, false)
def litPairTF : Bool × Bool := (true, false)
def litPairFT : Bool × Bool := (false, true)
def litPairTT : Bool × Bool := (true, true)

/-- Convert a 2-bit literal mask (`bit 0` = Nat, `bit 1` = String) to a static
persistent `Bool × Bool` pair without heap allocation. -/
@[inline] def maskToLitPair (m : UInt8) : Bool × Bool :=
  if (m &&& 2) == 0 then
    if (m &&& 1) == 0 then litPairFF else litPairTF
  else
    if (m &&& 1) == 0 then litPairFT else litPairTT

private def ValidMask (m : UInt8) : Prop :=
  m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3

private def maskPair (m : UInt8) : Bool × Bool :=
  ((m &&& 1) != 0, (m &&& 2) != 0)

private theorem maskToLitPair_eq (m : UInt8) : maskToLitPair m = maskPair m := by
  unfold maskToLitPair maskPair litPairFF litPairTF litPairFT litPairTT
  cases h2 : (m &&& 2 == 0) <;> cases h1 : (m &&& 1 == 0) <;> simp [bne, h1, h2]

private theorem validMask_zero : ValidMask 0 := Or.inl rfl
private theorem validMask_three : ValidMask 3 := Or.inr (Or.inr (Or.inr rfl))

private theorem maskPair_zero : maskPair 0 = (false, false) := by decide
private theorem maskPair_one : maskPair 1 = (true, false) := by decide
private theorem maskPair_two : maskPair 2 = (false, true) := by decide
private theorem maskPair_three : maskPair 3 = (true, true) := by decide

private theorem validMask_or1 {m : UInt8} (h : ValidMask m) : ValidMask (m ||| 1) := by
  unfold ValidMask
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem validMask_or2 {m : UInt8} (h : ValidMask m) : ValidMask (m ||| 2) := by
  unfold ValidMask
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem maskPair_or1 {m : UInt8} (h : ValidMask m) :
    maskPair (m ||| 1) = (true, (maskPair m).2) := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem maskPair_or2 {m : UInt8} (h : ValidMask m) :
    maskPair (m ||| 2) = ((maskPair m).1, true) := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem literalKinds_go_tt (e : Ixon.Expr) :
    literalKinds.go (true, true) e = (true, true) := by
  induction e with
  | nat _ | str _ | var _ | sort _ | ref _ _ | recur _ _ | share _ => rfl
  | prj _ _ v ih => exact ih
  | app f a ihf iha => simp only [literalKinds.go, ihf, iha]
  | lam t b iht ihb => simp only [literalKinds.go, iht, ihb]
  | all t b iht ihb => simp only [literalKinds.go, iht, ihb]
  | letE _ _ t v b iht ihv ihb => simp only [literalKinds.go, iht, ihv, ihb]

private theorem literalKinds_go_foldl_tt (xs : List Ixon.Expr) :
    xs.foldl literalKinds.go (true, true) = (true, true) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, literalKinds_go_tt, ih]

/-- Borrowed unboxed `UInt8` bitmask traversal for `literalKinds` that
short-circuits immediately once both Nat (`1`) and String (`2`) literals are seen. -/
def literalKindsMask (acc : UInt8) (e : @& Ixon.Expr) : UInt8 :=
  if acc == 3 then 3
  else match e with
    | .nat _ => acc ||| 1
    | .str _ => acc ||| 2
    | .prj _ _ v => literalKindsMask acc v
    | .app f a =>
      let acc := literalKindsMask acc f
      if acc == 3 then 3 else literalKindsMask acc a
    | .lam t b =>
      let acc := literalKindsMask acc t
      if acc == 3 then 3 else literalKindsMask acc b
    | .all t b =>
      let acc := literalKindsMask acc t
      if acc == 3 then 3 else literalKindsMask acc b
    | .letE _ _ t v b =>
      let acc := literalKindsMask acc t
      if acc == 3 then 3 else
        let acc := literalKindsMask acc v
        if acc == 3 then 3 else literalKindsMask acc b
    | _ => acc

private theorem literalKindsMask_eq (e : Ixon.Expr) :
    ∀ (m : UInt8), ValidMask m →
      ValidMask (literalKindsMask m e) ∧
      maskPair (literalKindsMask m e) = literalKinds.go (maskPair m) e := by
  induction e with
  | nat _ =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, rfl⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact ⟨validMask_or1 hm, maskPair_or1 hm⟩
  | str _ =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, rfl⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact ⟨validMask_or2 hm, maskPair_or2 hm⟩
  | var _ | sort _ | ref _ _ | recur _ _ | share _ =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; exact ⟨validMask_three, rfl⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, rfl⟩
  | prj _ _ v ih =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, (literalKinds_go_tt _).symm⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact ih m hm
  | app f a ihf iha =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, (literalKinds_go_tt _).symm⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      have ⟨hv1, heq1⟩ := ihf m hm
      by_cases h3' : literalKindsMask m f == 3
      · simp only [h3', ↓reduceIte]
        have hf3 : literalKindsMask m f = 3 := beq_iff_eq.mp h3'
        rw [hf3, maskPair_three] at heq1
        exact ⟨validMask_three, by simp only [literalKinds.go, ← heq1, maskPair_three]; exact (literalKinds_go_tt a).symm⟩
      · simp only [h3', Bool.false_eq_true, ↓reduceIte]
        have ⟨hv2, heq2⟩ := iha (literalKindsMask m f) hv1
        exact ⟨hv2, by simp only [literalKinds.go, ← heq1, heq2]⟩
  | lam t b iht ihb =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, (literalKinds_go_tt _).symm⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      have ⟨hv1, heq1⟩ := iht m hm
      by_cases h3' : literalKindsMask m t == 3
      · simp only [h3', ↓reduceIte]
        have ht3 : literalKindsMask m t = 3 := beq_iff_eq.mp h3'
        rw [ht3, maskPair_three] at heq1
        exact ⟨validMask_three, by simp only [literalKinds.go, ← heq1, maskPair_three]; exact (literalKinds_go_tt b).symm⟩
      · simp only [h3', Bool.false_eq_true, ↓reduceIte]
        have ⟨hv2, heq2⟩ := ihb (literalKindsMask m t) hv1
        exact ⟨hv2, by simp only [literalKinds.go, ← heq1, heq2]⟩
  | all t b iht ihb =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, (literalKinds_go_tt _).symm⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      have ⟨hv1, heq1⟩ := iht m hm
      by_cases h3' : literalKindsMask m t == 3
      · simp only [h3', ↓reduceIte]
        have ht3 : literalKindsMask m t = 3 := beq_iff_eq.mp h3'
        rw [ht3, maskPair_three] at heq1
        exact ⟨validMask_three, by simp only [literalKinds.go, ← heq1, maskPair_three]; exact (literalKinds_go_tt b).symm⟩
      · simp only [h3', Bool.false_eq_true, ↓reduceIte]
        have ⟨hv2, heq2⟩ := ihb (literalKindsMask m t) hv1
        exact ⟨hv2, by simp only [literalKinds.go, ← heq1, heq2]⟩
  | letE _ _ t v b iht ihv ihb =>
    intro m hm
    unfold literalKindsMask
    by_cases h3 : m == 3
    · simp only [h3, ↓reduceIte]
      have hm3 : m = 3 := beq_iff_eq.mp h3
      subst hm3; rw [maskPair_three]; exact ⟨validMask_three, (literalKinds_go_tt _).symm⟩
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      have ⟨hv1, heq1⟩ := iht m hm
      by_cases h3' : literalKindsMask m t == 3
      · simp only [h3', ↓reduceIte]
        have ht3 : literalKindsMask m t = 3 := beq_iff_eq.mp h3'
        rw [ht3, maskPair_three] at heq1
        exact ⟨validMask_three, by
          simp only [literalKinds.go, ← heq1, maskPair_three]
          rw [literalKinds_go_tt v, literalKinds_go_tt b]⟩
      · simp only [h3', Bool.false_eq_true, ↓reduceIte]
        have ⟨hv2, heq2⟩ := ihv (literalKindsMask m t) hv1
        by_cases h3'' : literalKindsMask (literalKindsMask m t) v == 3
        · simp only [h3'', ↓reduceIte]
          have hv3 : literalKindsMask (literalKindsMask m t) v = 3 := beq_iff_eq.mp h3''
          rw [hv3, maskPair_three] at heq2
          exact ⟨validMask_three, by
            simp only [literalKinds.go, ← heq1, ← heq2, maskPair_three]
            exact (literalKinds_go_tt b).symm⟩
        · simp only [h3'', Bool.false_eq_true, ↓reduceIte]
          have ⟨hv3, heq3⟩ := ihb (literalKindsMask (literalKindsMask m t) v) hv2
          exact ⟨hv3, by simp only [literalKinds.go, ← heq1, ← heq2, heq3]⟩

def literalKindsArrLoop (arr : @& Array Ixon.Expr) (i : Nat) (acc : UInt8) : UInt8 :=
  if acc == 3 then 3
  else if h : i < arr.size then
    literalKindsArrLoop arr (i + 1) (literalKindsMask acc arr[i])
  else acc
termination_by arr.size - i

private theorem literalKindsArrLoop_eq (arr : Array Ixon.Expr) (i : Nat) (acc : UInt8)
    (hm : ValidMask acc) :
    ValidMask (literalKindsArrLoop arr i acc) ∧
    maskPair (literalKindsArrLoop arr i acc) =
      (arr.toList.drop i).foldl literalKinds.go (maskPair acc) := by
  by_cases h3 : acc == 3
  · rw [literalKindsArrLoop, if_pos h3]
    have hacc3 : acc = 3 := beq_iff_eq.mp h3
    subst hacc3; rw [maskPair_three]
    exact ⟨validMask_three, (literalKinds_go_foldl_tt _).symm⟩
  · rw [literalKindsArrLoop, if_neg h3]
    if hi : i < arr.size then
      rw [dif_pos hi]
      have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        rfl
      rw [hdrop, List.foldl_cons]
      have ⟨hv1, heq1⟩ := literalKindsMask_eq arr[i] acc hm
      have ⟨hv2, heq2⟩ := literalKindsArrLoop_eq arr (i + 1) (literalKindsMask acc arr[i]) hv1
      exact ⟨hv2, by rw [heq2, heq1]⟩
    else
      rw [dif_neg hi]
      have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
      exact ⟨hm, rfl⟩
termination_by arr.size - i

def literalKindsRulesLoop (rules : @& Array Ixon.RecursorRule) (i : Nat) (acc : UInt8) : UInt8 :=
  if acc == 3 then 3
  else if h : i < rules.size then
    literalKindsRulesLoop rules (i + 1) (literalKindsMask acc rules[i].rhs)
  else acc
termination_by rules.size - i

private theorem literalKindsRulesLoop_eq (rules : Array Ixon.RecursorRule) (i : Nat) (acc : UInt8)
    (hm : ValidMask acc) :
    ValidMask (literalKindsRulesLoop rules i acc) ∧
    maskPair (literalKindsRulesLoop rules i acc) =
      ((rules.toList.drop i).map (·.rhs)).foldl literalKinds.go (maskPair acc) := by
  by_cases h3 : acc == 3
  · rw [literalKindsRulesLoop, if_pos h3]
    have hacc3 : acc = 3 := beq_iff_eq.mp h3
    subst hacc3; rw [maskPair_three]
    exact ⟨validMask_three, (literalKinds_go_foldl_tt _).symm⟩
  · rw [literalKindsRulesLoop, if_neg h3]
    if hi : i < rules.size then
      rw [dif_pos hi]
      have hdrop : rules.toList.drop i = rules[i] :: rules.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        rfl
      rw [hdrop, List.map_cons, List.foldl_cons]
      have ⟨hv1, heq1⟩ := literalKindsMask_eq rules[i].rhs acc hm
      have ⟨hv2, heq2⟩ := literalKindsRulesLoop_eq rules (i + 1) (literalKindsMask acc rules[i].rhs) hv1
      exact ⟨hv2, by rw [heq2, heq1]⟩
    else
      rw [dif_neg hi]
      have hge : rules.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hge, List.map_nil, List.foldl_nil]
      exact ⟨hm, rfl⟩
termination_by rules.size - i

def literalKindsCtorsLoop (ctors : @& Array Ixon.Constructor) (i : Nat) (acc : UInt8) : UInt8 :=
  if acc == 3 then 3
  else if h : i < ctors.size then
    literalKindsCtorsLoop ctors (i + 1) (literalKindsMask acc ctors[i].typ)
  else acc
termination_by ctors.size - i

private theorem literalKindsCtorsLoop_eq (ctors : Array Ixon.Constructor) (i : Nat) (acc : UInt8)
    (hm : ValidMask acc) :
    ValidMask (literalKindsCtorsLoop ctors i acc) ∧
    maskPair (literalKindsCtorsLoop ctors i acc) =
      ((ctors.toList.drop i).map (·.typ)).foldl literalKinds.go (maskPair acc) := by
  by_cases h3 : acc == 3
  · rw [literalKindsCtorsLoop, if_pos h3]
    have hacc3 : acc = 3 := beq_iff_eq.mp h3
    subst hacc3; rw [maskPair_three]
    exact ⟨validMask_three, (literalKinds_go_foldl_tt _).symm⟩
  · rw [literalKindsCtorsLoop, if_neg h3]
    if hi : i < ctors.size then
      rw [dif_pos hi]
      have hdrop : ctors.toList.drop i = ctors[i] :: ctors.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        rfl
      rw [hdrop, List.map_cons, List.foldl_cons]
      have ⟨hv1, heq1⟩ := literalKindsMask_eq ctors[i].typ acc hm
      have ⟨hv2, heq2⟩ := literalKindsCtorsLoop_eq ctors (i + 1) (literalKindsMask acc ctors[i].typ) hv1
      exact ⟨hv2, by rw [heq2, heq1]⟩
    else
      rw [dif_neg hi]
      have hge : ctors.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hge, List.map_nil, List.foldl_nil]
      exact ⟨hm, rfl⟩
termination_by ctors.size - i

def literalKindsMutsLoop (ms : @& Array Ixon.MutConst) (i : Nat) (acc : UInt8) : UInt8 :=
  if acc == 3 then 3
  else if h : i < ms.size then
    let acc := match ms[i] with
      | .defn d => literalKindsMask (literalKindsMask acc d.typ) d.value
      | .indc ind => literalKindsCtorsLoop ind.ctors 0 (literalKindsMask acc ind.typ)
      | .recr r => literalKindsRulesLoop r.rules 0 (literalKindsMask acc r.typ)
    literalKindsMutsLoop ms (i + 1) acc
  else acc
termination_by ms.size - i

private def mutLiteralExprs : Ixon.MutConst → Array Ixon.Expr
  | .defn d => #[d.typ, d.value]
  | .indc i => #[i.typ] ++ i.ctors.map (·.typ)
  | .recr r => #[r.typ] ++ r.rules.map (·.rhs)

private theorem literalKindsMutsLoop_eq (ms : Array Ixon.MutConst) (i : Nat) (acc : UInt8)
    (hm : ValidMask acc) :
    ValidMask (literalKindsMutsLoop ms i acc) ∧
    maskPair (literalKindsMutsLoop ms i acc) =
      ((ms.toList.drop i).flatMap fun m => (mutLiteralExprs m).toList).foldl
        literalKinds.go (maskPair acc) := by
  by_cases h3 : acc == 3
  · rw [literalKindsMutsLoop, if_pos h3]
    have hacc3 : acc = 3 := beq_iff_eq.mp h3
    subst hacc3; rw [maskPair_three]
    exact ⟨validMask_three, (literalKinds_go_foldl_tt _).symm⟩
  · rw [literalKindsMutsLoop, if_neg h3]
    if hi : i < ms.size then
      rw [dif_pos hi]
      have hdrop : ms.toList.drop i = ms[i] :: ms.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        rfl
      rw [hdrop, List.flatMap_cons, List.foldl_append]
      cases hmi : ms[i] with
      | defn d =>
        dsimp only [mutLiteralExprs]
        have ⟨hv1, heq1⟩ := literalKindsMask_eq d.typ acc hm
        have ⟨hv2, heq2⟩ := literalKindsMask_eq d.value (literalKindsMask acc d.typ) hv1
        have ⟨hv3, heq3⟩ := literalKindsMutsLoop_eq ms (i + 1) _ hv2
        exact ⟨hv3, by
          rw [heq3, heq2, heq1]
          rfl⟩
      | indc ind =>
        dsimp only [mutLiteralExprs]
        have ⟨hv1, heq1⟩ := literalKindsMask_eq ind.typ acc hm
        have ⟨hv2, heq2⟩ := literalKindsCtorsLoop_eq ind.ctors 0 (literalKindsMask acc ind.typ) hv1
        have ⟨hv3, heq3⟩ := literalKindsMutsLoop_eq ms (i + 1) _ hv2
        exact ⟨hv3, by
          rw [heq3, heq2, heq1, List.drop_zero]
          simp [Array.toList_append, Array.toList_map]
          rfl⟩
      | recr r =>
        dsimp only [mutLiteralExprs]
        have ⟨hv1, heq1⟩ := literalKindsMask_eq r.typ acc hm
        have ⟨hv2, heq2⟩ := literalKindsRulesLoop_eq r.rules 0 (literalKindsMask acc r.typ) hv1
        have ⟨hv3, heq3⟩ := literalKindsMutsLoop_eq ms (i + 1) _ hv2
        exact ⟨hv3, by
          rw [heq3, heq2, heq1, List.drop_zero]
          simp [Array.toList_append, Array.toList_map]
          rfl⟩
    else
      rw [dif_neg hi]
      have hge : ms.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hge, List.flatMap_nil, List.foldl_nil]
      exact ⟨hm, rfl⟩
termination_by ms.size - i

/-- Zero-allocation 2-bit literal mask (`bit 0` = Nat, `bit 1` = String) for a
constant record, walking `c.sharing` and `c.info` in place without copying arrays. -/
def literalKindsMaskConst (c : @& Ixon.Constant) : UInt8 :=
  let acc := literalKindsArrLoop c.sharing 0 0
  if acc == 3 then 3
  else match c.info with
    | .defn d => literalKindsMask (literalKindsMask acc d.typ) d.value
    | .recr r => literalKindsRulesLoop r.rules 0 (literalKindsMask acc r.typ)
    | .axio a => literalKindsMask acc a.typ
    | .quot q => literalKindsMask acc q.typ
    | .muts ms => literalKindsMutsLoop ms 0 acc
    | _ => acc

private theorem literalKindsMaskConst_eq (c : Ixon.Constant) :
    ValidMask (literalKindsMaskConst c) ∧
    maskPair (literalKindsMaskConst c) = literalKinds c := by
  unfold literalKindsMaskConst literalKinds
  have ⟨hv0, heq0⟩ := literalKindsArrLoop_eq c.sharing 0 0 validMask_zero
  rw [List.drop_zero, maskPair_zero] at heq0
  have hfold_append : ∀ (extra : Array Ixon.Expr),
      (c.sharing ++ extra).foldl literalKinds.go (false, false) =
      extra.toList.foldl literalKinds.go (maskPair (literalKindsArrLoop c.sharing 0 0)) := by
    intro extra
    rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, heq0]
  rw [hfold_append]
  by_cases h3 : literalKindsArrLoop c.sharing 0 0 == 3
  · rw [if_pos h3]
    have hacc3 : literalKindsArrLoop c.sharing 0 0 = 3 := beq_iff_eq.mp h3
    rw [hacc3, maskPair_three]
    exact ⟨validMask_three, (literalKinds_go_foldl_tt _).symm⟩
  · rw [if_neg h3]
    cases c.info with
    | defn d =>
      have ⟨hv1, heq1⟩ := literalKindsMask_eq d.typ _ hv0
      have ⟨hv2, heq2⟩ := literalKindsMask_eq d.value _ hv1
      exact ⟨hv2, by rw [heq2, heq1]; rfl⟩
    | recr r =>
      have ⟨hv1, heq1⟩ := literalKindsMask_eq r.typ _ hv0
      have ⟨hv2, heq2⟩ := literalKindsRulesLoop_eq r.rules 0 _ hv1
      exact ⟨hv2, by
        rw [heq2, heq1, List.drop_zero]
        simp [Array.toList_append, Array.toList_map]⟩
    | axio a =>
      have ⟨hv1, heq1⟩ := literalKindsMask_eq a.typ _ hv0
      exact ⟨hv1, by rw [heq1]; rfl⟩
    | quot q =>
      have ⟨hv1, heq1⟩ := literalKindsMask_eq q.typ _ hv0
      exact ⟨hv1, by rw [heq1]; rfl⟩
    | muts ms =>
      have ⟨hv1, heq1⟩ := literalKindsMutsLoop_eq ms 0 _ hv0
      rw [List.drop_zero] at heq1
      have hflat : (ms.flatMap fun
          | .defn d => #[d.typ, d.value]
          | .indc i => #[i.typ] ++ i.ctors.map (·.typ)
          | .recr r => #[r.typ] ++ r.rules.map (·.rhs)).toList =
          ms.toList.flatMap fun m => (mutLiteralExprs m).toList := by
        rw [Array.toList_flatMap]
        rfl
      exact ⟨hv1, by rw [hflat, heq1]⟩
    | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
      exact ⟨hv0, rfl⟩

/-- Compiled replacement for `literalKinds` (`literalKinds_eq_fast`): zero array
copies, unboxed `UInt8` bitmask with early exit at `3`, and static pair return. -/
@[noinline] def literalKindsFast (c : @& Ixon.Constant) : Bool × Bool :=
  maskToLitPair (literalKindsMaskConst c)

@[csimp] theorem literalKinds_eq_fast : @literalKinds = @literalKindsFast := by
  funext c
  unfold literalKindsFast
  rw [maskToLitPair_eq, (literalKindsMaskConst_eq c).2]

def arrayHasEq (xs : @& Array Address) (a : @& Address) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == a then true else arrayHasEq xs a (i + 1)
  else false
termination_by xs.size - i

private theorem arrayHasEq_false_drop (xs : Array Address) (a : Address) (i : Nat)
    (h : arrayHasEq xs a i = false) :
    (xs.toList.drop i).filter (· != a) = xs.toList.drop i := by
  if hi : i < xs.size then
    rw [arrayHasEq, dif_pos hi] at h
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      rfl
    rw [hdrop, List.filter_cons]
    cases heq : (xs[i] == a) with
    | true => rw [heq] at h; simp at h
    | false =>
      rw [heq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [bne, heq, Bool.not_false, ↓reduceIte]
      exact congrArg (xs[i] :: ·) (arrayHasEq_false_drop xs a (i + 1) h)
  else
    have hge : xs.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [List.drop_eq_nil_of_le hge, List.filter_nil]
termination_by xs.size - i

private theorem array_filter_bne_of_not_arrayHasEq (xs : Array Address) (a : Address)
    (h : arrayHasEq xs a 0 = false) :
    xs.filter (· != a) = xs := by
  apply Array.toList_inj.mp
  rw [Array.toList_filter]
  simpa using arrayHasEq_false_drop xs a 0 h

def literalEdgesStep (natTargets strTargets : Array Address)
    (out : Std.HashMap Address (Array Address)) (a : Address) (nat str : Bool) :
    Std.HashMap Address (Array Address) :=
  let ts := (if str then strTargets else if nat then natTargets else #[]).filter (· != a)
  if ts.isEmpty then out else out.insert a ts

def literalEdgesStepMask (natTargets strTargets : @& Array Address)
    (out : Std.HashMap Address (Array Address)) (a : Address) (m : UInt8) :
    Std.HashMap Address (Array Address) :=
  if m == 0 then out
  else
    let raw := if (m &&& 2) != 0 then strTargets else natTargets
    let ts := if arrayHasEq raw a 0 then raw.filter (· != a) else raw
    if ts.isEmpty then out else out.insert a ts

private theorem literalEdgesStepMask_eq (natTargets strTargets : Array Address)
    (out : Std.HashMap Address (Array Address)) (a : Address) (m : UInt8) (hm : ValidMask m) :
    literalEdgesStepMask natTargets strTargets out a m =
      literalEdgesStep natTargets strTargets out a (maskPair m).1 (maskPair m).2 := by
  have hraw : ∀ (raw : Array Address),
      (if arrayHasEq raw a 0 = true then raw.filter (· != a) else raw) = raw.filter (· != a) := by
    intro raw
    cases h : arrayHasEq raw a 0 with
    | true => rfl
    | false => exact (array_filter_bne_of_not_arrayHasEq raw a h).symm
  rcases hm with rfl | rfl | rfl | rfl
  · rw [maskPair_zero]; rfl
  · rw [maskPair_one]; unfold literalEdgesStepMask literalEdgesStep
    have h10 : ((1 : UInt8) == 0) = false := by decide
    have h12 : (((1 : UInt8) &&& 2) != 0) = false := by decide
    simp only [h10, h12, Bool.false_eq_true, ↓reduceIte, hraw]
  · rw [maskPair_two]; unfold literalEdgesStepMask literalEdgesStep
    have h20 : ((2 : UInt8) == 0) = false := by decide
    have h22 : (((2 : UInt8) &&& 2) != 0) = true := by decide
    simp only [h20, h22, Bool.false_eq_true, ↓reduceIte, hraw]
  · rw [maskPair_three]; unfold literalEdgesStepMask literalEdgesStep
    have h30 : ((3 : UInt8) == 0) = false := by decide
    have h32 : (((3 : UInt8) &&& 2) != 0) = true := by decide
    simp only [h30, h32, Bool.false_eq_true, ↓reduceIte, hraw]

def literalEdgesRanges (lo hi chunk : Nat) (hchunk : 0 < chunk) : List (Nat × Nat) :=
  if _ : lo < hi then
    let mid := if lo + chunk < hi then lo + chunk else hi
    (lo, mid) :: literalEdgesRanges mid hi chunk hchunk
  else []
termination_by hi - lo
decreasing_by split <;> omega

def literalEdgesScanSlice (records : @& Array (Address × Ixon.Constant)) (lo hi : Nat)
    (acc : Array (Address × UInt8)) : Array (Address × UInt8) :=
  if hlt : lo < hi then
    if hrec : lo < records.size then
      let p := records[lo]
      let m := literalKindsMaskConst p.2
      let acc := if m == 0 then acc else acc.push (p.1, m)
      literalEdgesScanSlice records (lo + 1) hi acc
    else acc
  else acc
termination_by hi - lo

private def literalEdgesFoldRange (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo hi : Nat)
    (out : Std.HashMap Address (Array Address)) : Std.HashMap Address (Array Address) :=
  if hlt : lo < hi then
    if hrec : lo < records.size then
      let p := records[lo]
      let (nat, str) := literalKinds p.2
      literalEdgesFoldRange natT strT records (lo + 1) hi (literalEdgesStep natT strT out p.1 nat str)
    else out
  else out
termination_by hi - lo

private theorem literalEdgesFoldRange_full (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo : Nat)
    (out : Std.HashMap Address (Array Address)) :
    literalEdgesFoldRange natT strT records lo records.size out =
      (records.toList.drop lo).foldl (fun m p =>
        let (nat, str) := literalKinds p.2
        literalEdgesStep natT strT m p.1 nat str) out := by
  if h : lo < records.size then
    rw [literalEdgesFoldRange, dif_pos h, dif_pos h]
    have hdrop : records.toList.drop lo = records[lo] :: records.toList.drop (lo + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]
      rfl
    rw [hdrop, List.foldl_cons]
    exact literalEdgesFoldRange_full natT strT records (lo + 1) _
  else
    rw [literalEdgesFoldRange, dif_neg h]
    have hge : records.toList.length ≤ lo := by simpa using Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
termination_by records.size - lo

private theorem literalEdgesFoldRange_lt (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo hi : Nat) (hlt : lo < hi)
    (out : Std.HashMap Address (Array Address)) :
    literalEdgesFoldRange natT strT records lo hi out =
      if hrec : lo < records.size then
        let p := records[lo]
        let (nat, str) := literalKinds p.2
        literalEdgesFoldRange natT strT records (lo + 1) hi (literalEdgesStep natT strT out p.1 nat str)
      else out := by
  rw [literalEdgesFoldRange, dif_pos hlt]

private theorem literalEdgesFoldRange_ge (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo hi : Nat) (hge : ¬ lo < hi)
    (out : Std.HashMap Address (Array Address)) :
    literalEdgesFoldRange natT strT records lo hi out = out := by
  rw [literalEdgesFoldRange, dif_neg hge]

private theorem literalEdgesFoldRange_split (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (out : Std.HashMap Address (Array Address)) :
    literalEdgesFoldRange natT strT records mid hi
      (literalEdgesFoldRange natT strT records lo mid out) =
    literalEdgesFoldRange natT strT records lo hi out := by
  if hlt : lo < mid then
    have hlt_hi : lo < hi := Nat.lt_of_lt_of_le hlt h2
    rw [literalEdgesFoldRange_lt natT strT records lo mid hlt out,
        literalEdgesFoldRange_lt natT strT records lo hi hlt_hi out]
    if hrec : lo < records.size then
      rw [dif_pos hrec, dif_pos hrec]
      exact literalEdgesFoldRange_split natT strT records (lo + 1) mid hi hlt h2 _
    else
      rw [dif_neg hrec, dif_neg hrec]
      have hmid : ¬ mid < records.size := by omega
      if hmh : mid < hi then
        rw [literalEdgesFoldRange_lt natT strT records mid hi hmh out, dif_neg hmid]
      else
        rw [literalEdgesFoldRange_ge natT strT records mid hi hmh out]
  else
    have heq : lo = mid := Nat.le_antisymm h1 (Nat.le_of_not_lt hlt)
    subst heq
    rw [literalEdgesFoldRange_ge natT strT records lo lo (Nat.lt_irrefl _) out]
termination_by mid - lo

private theorem literalEdgesScanSlice_fold (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo hi : Nat)
    (acc : Array (Address × UInt8)) (out : Std.HashMap Address (Array Address)) :
    (literalEdgesScanSlice records lo hi acc).foldl
        (fun m (a, mask) => literalEdgesStepMask natT strT m a mask) out =
      literalEdgesFoldRange natT strT records lo hi
        (acc.foldl (fun m (a, mask) => literalEdgesStepMask natT strT m a mask) out) := by
  if hlt : lo < hi then
    rw [literalEdgesScanSlice, dif_pos hlt, literalEdgesFoldRange, dif_pos hlt]
    if hrec : lo < records.size then
      rw [dif_pos hrec, dif_pos hrec]
      have ⟨hvm, hmp⟩ := literalKindsMaskConst_eq records[lo].2
      have hstep : literalEdgesStepMask natT strT
          (acc.foldl (fun m (a, mask) => literalEdgesStepMask natT strT m a mask) out)
          records[lo].1 (literalKindsMaskConst records[lo].2) =
          literalEdgesStep natT strT
            (acc.foldl (fun m (a, mask) => literalEdgesStepMask natT strT m a mask) out)
            records[lo].1 (literalKinds records[lo].2).1 (literalKinds records[lo].2).2 := by
        rw [← hmp]
        exact literalEdgesStepMask_eq natT strT _ records[lo].1 _ hvm
      by_cases hz : literalKindsMaskConst records[lo].2 == 0
      · simp only [hz, ↓reduceIte]
        have h0 : literalKindsMaskConst records[lo].2 = 0 := beq_iff_eq.mp hz
        rw [h0] at hstep
        have hnoop : literalEdgesStepMask natT strT
            (acc.foldl (fun m (a, mask) => literalEdgesStepMask natT strT m a mask) out)
            records[lo].1 0 =
            acc.foldl (fun m (a, mask) => literalEdgesStepMask natT strT m a mask) out := rfl
        rw [hnoop] at hstep
        rw [← hstep]
        exact literalEdgesScanSlice_fold natT strT records (lo + 1) hi acc out
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        rw [literalEdgesScanSlice_fold natT strT records (lo + 1) hi _ out, Array.foldl_push]
        dsimp only
        rw [hstep]
    else
      rw [dif_neg hrec, dif_neg hrec]
  else
    rw [literalEdgesScanSlice, dif_neg hlt, literalEdgesFoldRange, dif_neg hlt]
termination_by hi - lo

private theorem literalEdgesRanges_fold (natT strT : Array Address)
    (records : Array (Address × Ixon.Constant)) (lo hi chunk : Nat) (hchunk : 0 < chunk)
    (out : Std.HashMap Address (Array Address)) :
    (literalEdgesRanges lo hi chunk hchunk).foldl
        (fun acc (a, b) =>
          (literalEdgesScanSlice records a b #[]).foldl
            (fun m (addr, mask) => literalEdgesStepMask natT strT m addr mask) acc) out =
      literalEdgesFoldRange natT strT records lo hi out := by
  if h : lo < hi then
    rw [literalEdgesRanges, dif_pos h, List.foldl_cons]
    dsimp only
    rw [literalEdgesScanSlice_fold]
    simp only [Array.foldl_empty]
    let mid := if lo + chunk < hi then lo + chunk else hi
    have hlt1 : lo ≤ mid := by dsimp only [mid]; split <;> omega
    have hlt2 : mid ≤ hi := by dsimp only [mid]; split <;> omega
    rw [literalEdgesRanges_fold natT strT records mid hi chunk hchunk]
    exact literalEdgesFoldRange_split natT strT records lo mid hi hlt1 hlt2 out
  else
    rw [literalEdgesRanges, dif_neg h, List.foldl_nil, literalEdgesFoldRange, dif_neg h]
termination_by hi - lo
decreasing_by split <;> omega

private theorem literalEdges_task_get {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem literalEdgesFold_empty_targets (natT strT : Array Address)
    (hnat : natT.isEmpty = true) (hstr : strT.isEmpty = true)
    (xs : List (Address × Ixon.Constant)) (out : Std.HashMap Address (Array Address)) :
    xs.foldl (fun m p =>
      let (nat, str) := literalKinds p.2
      literalEdgesStep natT strT m p.1 nat str) out = out := by
  have hn : natT = #[] := Array.isEmpty_iff.mp hnat
  have hs : strT = #[] := Array.isEmpty_iff.mp hstr
  subst hn; subst hs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldl_cons]
    dsimp only
    have hstep : literalEdgesStep #[] #[] out p.1 (literalKinds p.2).1 (literalKinds p.2).2 = out := by
      unfold literalEdgesStep
      cases (literalKinds p.2).2 <;> cases (literalKinds p.2).1 <;> rfl
    rw [hstep]
    exact ih

/-- Task-parallel `literalEdges` (`literalEdges_eq_fast`): scans disjoint array
index slices in parallel via `Task.spawn` using zero-allocation `literalKindsMaskConst`,
emits only literal-bearing `(Address, UInt8)` entries, and reuses `natTargets`/`strTargets`
without per-record `Array.filter` allocations when the record is not a support block. -/
@[noinline] def literalEdgesFast (roles : Std.HashMap (ConstRef Address) (CName md))
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (Array Address) :=
  let byName : Std.HashMap (CName md) Address := roles.fold (fun m r n => m.insert n r.block) {}
  let targets (names : List (CName md)) : Array Address :=
    names.foldl (fun acc n => match byName[n]? with
      | some a => if acc.contains a then acc else acc.push a
      | none => acc) #[]
  let natTargets := targets natLitSupportNames
  let strTargets := targets strLitSupportNames
  if natTargets.isEmpty && strTargets.isEmpty then {}
  else
    let chunk := Nat.max 256 ((records.size + 31) / 32)
    have hchunk : 0 < chunk := Nat.lt_of_lt_of_le (by decide : 0 < 256) (Nat.le_max_left _ _)
    let tasks : List (Task (Array (Address × UInt8))) :=
      (literalEdgesRanges 0 records.size chunk hchunk).map fun (lo, hi) =>
        Task.spawn fun _ => literalEdgesScanSlice records lo hi #[]
    tasks.foldl (fun acc t =>
      t.get.foldl (fun m (a, mask) =>
        literalEdgesStepMask natTargets strTargets m a mask) acc) {}

@[csimp] theorem literalEdges_eq_fast : @literalEdges = @literalEdgesFast := by
  funext md roles records
  unfold literalEdges literalEdgesFast
  dsimp only [Id.run, bind, pure]
  have hstep : ∀ (natT strT : Array Address),
      (fun (x : Address × Ixon.Constant) (__s : Std.HashMap Address (Array Address)) =>
        if (Array.filter (fun x_1 => x_1 != x.1)
              (if (literalKinds x.2).2 = true then strT
               else if (literalKinds x.2).1 = true then natT
               else #[])).isEmpty = true then
          ForInStep.yield __s
        else
          ForInStep.yield (__s.insert x.1
            (Array.filter (fun x_1 => x_1 != x.1)
              (if (literalKinds x.2).2 = true then strT
               else if (literalKinds x.2).1 = true then natT
               else #[])))) =
      (fun (x : Address × Ixon.Constant) (__s : Std.HashMap Address (Array Address)) =>
        ForInStep.yield (literalEdgesStep natT strT __s x.1 (literalKinds x.2).1 (literalKinds x.2).2)) := by
    intro natT strT
    funext x __s
    unfold literalEdgesStep
    dsimp only
    cases (Array.filter (fun x_1 => x_1 != x.1)
      (if (literalKinds x.2).2 = true then strT
       else if (literalKinds x.2).1 = true then natT else #[])).isEmpty <;> simp
  rw [hstep, array_forIn_id_yield_eq_foldl, ← Array.foldl_toList]
  split
  · next hempty =>
    have ⟨hn, hs⟩ := Bool.and_eq_true_iff.mp hempty
    exact literalEdgesFold_empty_targets _ _ hn hs records.toList {}
  · have htasks : ∀ (ranges : List (Nat × Nat))
        (f : (Nat × Nat) → Array (Address × UInt8))
        (g : Std.HashMap Address (Array Address) → (Address × UInt8) → Std.HashMap Address (Array Address))
        (init : Std.HashMap Address (Array Address)),
        (ranges.map fun r => Task.spawn fun _ => f r).foldl (fun acc t => Array.foldl g acc t.get) init =
        ranges.foldl (fun acc r => Array.foldl g acc (f r)) init := by
      intro ranges f g
      induction ranges with
      | nil => intro _; rfl
      | cons r rest ih =>
        intro init
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, literalEdges_task_get]
        exact ih _
    rw [htasks, literalEdgesRanges_fold, literalEdgesFoldRange_full, List.drop_zero]

end Ix.Kernel.Reader

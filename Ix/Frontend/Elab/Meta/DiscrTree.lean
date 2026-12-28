/-
  Ix.Frontend.Elab.Meta.DiscrTree: Pure Lean 4.37 Discrimination Tree for Typeclass Indexing.

  Features:
  - Exact Lean 4.37 `Key` alphabet: `const | fvar | lit | star | other | arrow | proj`.
  - Pre-order flattened key path extraction (`mkPath`) respecting metavariable wildcards,
    bound-variable pattern wildcards, `outParam` / `semiOutParam` wildcards, and non-dependent arrows.
  - Pure persistent trie (`DiscrTree α`) with `insert` and `getUnify`:
    * Trie `.star` branches skip a complete query subterm via `Key.arity`.
    * Query `.star` keys match every child branch and skip `k.arity` trie subtrees.
  - `InstanceDiscrTree` with priority sorting, erased-instance filtering, scoped-instance
    filtering, and hidden-target exclusion (`sawHidden` flag for cross-decl cache soundness!),
    ordered in exact Pollack Defense 3 canonical order:
    `(priority desc, non-default before default, local before imported, instName asc)`.

  100% pure, total, deterministic Lean: zero `sorry`, zero `partial`, zero `unsafe`,
  zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta.Transparency

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.Meta

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Discrimination Tree Keys (`Key`) -/

/-- Lean 4.37 discrimination tree key alphabet. -/
inductive Key where
  | const (declName : Ix.Name) (arity : Nat)
  | fvar (fvarId : Ix.Name) (arity : Nat)
  | lit (l : Lean.Literal)
  | star
  | other
  | arrow
  | proj (typeName : Ix.Name) (idx : Nat) (arity : Nat)
  deriving Repr, Inhabited

namespace Key

/-- Number of immediate child subterms encoded after this key in a flattened pre-order path. -/
@[inline] def arity : Key → Nat
  | .const _ a  => a
  | .fvar _ a   => a
  | .proj _ _ a => 1 + a
  | .arrow      => 2
  | .lit _      => 0
  | .star       => 0
  | .other      => 0

@[inline] def tagRank : Key → Nat
  | .star      => 0
  | .other     => 1
  | .arrow     => 2
  | .lit _     => 3
  | .const _ _ => 4
  | .fvar _ _  => 5
  | .proj ..   => 6

def cmpLit : Lean.Literal → Lean.Literal → Ordering
  | .natVal n1, .natVal n2 => natCmpPure n1 n2
  | .natVal _,  .strVal _  => .lt
  | .strVal _,  .natVal _  => .gt
  | .strVal s1, .strVal s2 => strCmpPure s1 s2

def beq : Key → Key → Bool
  | .star, .star => true
  | .other, .other => true
  | .arrow, .arrow => true
  | .lit l1, .lit l2 => beqLiteralPure l1 l2
  | .const n1 a1, .const n2 a2 => Name.beqStruct n1 n2 && Nat.beq a1 a2
  | .fvar n1 a1, .fvar n2 a2 => Name.beqStruct n1 n2 && Nat.beq a1 a2
  | .proj tn1 i1 a1, .proj tn2 i2 a2 =>
    Name.beqStruct tn1 tn2 && Nat.beq i1 i2 && Nat.beq a1 a2
  | _, _ => false

def cmp (a b : Key) : Ordering :=
  match a, b with
  | .star, .star => .eq
  | .other, .other => .eq
  | .arrow, .arrow => .eq
  | .lit l1, .lit l2 => cmpLit l1 l2
  | .const n1 a1, .const n2 a2 => (Name.cmpStruct n1 n2).then (natCmpPure a1 a2)
  | .fvar n1 a1, .fvar n2 a2 => (Name.cmpStruct n1 n2).then (natCmpPure a1 a2)
  | .proj tn1 i1 a1, .proj tn2 i2 a2 =>
    (Name.cmpStruct tn1 tn2).then ((natCmpPure i1 i2).then (natCmpPure a1 a2))
  | _, _ => natCmpPure a.tagRank b.tagRank

instance : BEq Key where
  beq := Key.beq

instance : Ord Key where
  compare := Key.cmp

def hash64 : Key → UInt64
  | .star => 0xD001
  | .other => 0xD002
  | .arrow => 0xD003
  | .lit (.natVal n) => mixHash64 0xD004 n.toUInt64
  | .lit (.strVal s) => mixHash64 0xD005 (hashString64 s)
  | .const n a => mixHash64 (mixHash64 0xD006 (hashName64 n)) a.toUInt64
  | .fvar n a => mixHash64 (mixHash64 0xD007 (hashName64 n)) a.toUInt64
  | .proj tn i a => mixHash64 (mixHash64 (mixHash64 0xD008 (hashName64 tn)) i.toUInt64) a.toUInt64

instance : Hashable Key where
  hash k := k.hash64

end Key

/-! ## Key Path Extraction (`mkPath`) -/

def natArrayContains (arr : Array Nat) (x : Nat) : Bool :=
  arr.any (fun v => Nat.beq v x)

/-- Encode a list of argument subterms into flattened `Key`s (marking `outParam` positions as `.star`). -/
def mkPathArgsAux (recPath : Ix.Expr → List Key → List Key) (outParams : Array Nat) :
    Nat → List Ix.Expr → List Key → List Key
  | _, [], revAcc => revAcc
  | idx, arg :: rest, revAcc =>
    let revAcc1 :=
      if natArrayContains outParams idx then .star :: revAcc
      else recPath arg revAcc
    mkPathArgsAux recPath outParams (idx + 1) rest revAcc1

/-- Extract a flattened pre-order `Key` path from `e`.
    * `.mvar` and `.bvar` (pattern binder variables) map to `.star` wildcards.
    * Non-dependent `.forallE _ dom body` maps to `.arrow :: path(dom) ++ path(body)`.
    * Dependent `.forallE`, `.lam`, `.sort` map to `.other`.
    * Applications `f a₁ ... aₙ` map to `.const/.fvar/.proj` (with `outParam` positions masked to `.star`
      at the root when `rootOutParams` is provided!). -/
def mkPathAux (rootOutParams : Array Nat) (atRoot : Bool) :
    Nat → Ix.Expr → List Key → List Key
  | 0, _, revAcc => .star :: revAcc
  | fuel + 1, e, revAcc =>
    let e := stripMData e
    match e with
    | .bvar _ _ => .star :: revAcc
    | .mvar _ _ => .star :: revAcc
    | .mdata _ x _ => mkPathAux rootOutParams atRoot fuel x revAcc
    | .lit l _  => .lit l :: revAcc
    | .sort _ _ | .lam .. => .other :: revAcc
    | .letE _ _ v b _ _ =>
      mkPathAux #[] false fuel (instantiate1 b v) revAcc
    | .forallE _ dom body _ _ =>
      if !hasLooseBVars body then
        let acc1 := .arrow :: revAcc
        let acc2 := mkPathAux #[] false fuel dom acc1
        mkPathAux #[] false fuel body acc2
      else
        .other :: revAcc
    | .fvar fv _ => .fvar fv 0 :: revAcc
    | .const nm _ _ => .const nm 0 :: revAcc
    | .proj tn idx s _ =>
      let acc1 := .proj tn idx 0 :: revAcc
      mkPathAux #[] false fuel s acc1
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs e
      let outs := if atRoot then rootOutParams else #[]
      let recChild (sub : Ix.Expr) (acc : List Key) : List Key :=
        mkPathAux #[] false fuel sub acc
      match fn with
      | .mvar _ _ => .star :: revAcc
      | .bvar _ _ => .star :: revAcc
      | .const nm _ _ =>
        let acc1 := .const nm args.size :: revAcc
        mkPathArgsAux recChild outs 0 args.toList acc1
      | .fvar fv _ =>
        let acc1 := .fvar fv args.size :: revAcc
        mkPathArgsAux recChild outs 0 args.toList acc1
      | .proj tn idx s _ =>
        let acc1 := .proj tn idx args.size :: revAcc
        let acc2 := mkPathAux #[] false fuel s acc1
        mkPathArgsAux recChild outs 0 args.toList acc2
      | _ => .other :: revAcc

/-- Extract the canonical discrimination-tree `Array Key` for `e`. -/
def mkPath (e : Ix.Expr) (outParams : Array Nat := #[]) (fuel : Nat := 256) : Array Key :=
  Array.mk (mkPathAux outParams true fuel e []).reverse

/-- Extract the discrimination-tree key path for an instance's return type
    (peeling leading `.forallE` binders so all bound parameters become `.star` wildcards). -/
def mkInstancePath (instType : Ix.Expr) (outParams : Array Nat := #[]) (fuel : Nat := 256) :
    Array Key :=
  let rec peel : Nat → Ix.Expr → Ix.Expr
    | 0, t => t
    | k + 1, t =>
      match stripMData t with
      | .forallE _ _ b _ _ => peel k b
      | other => other
  mkPath (peel 128 instType) outParams fuel

/-! ## Pure Persistent Discrimination Tree (`DiscrTree α`) -/

/-- Pure persistent discrimination tree trie node.
    All operations use explicit structural recursion (zero `WellFounded.fix`, zero `partial`). -/
inductive DiscrTree (α : Type) where
  | node (values : Array α) (star? : Option (DiscrTree α)) (children : List (Key × DiscrTree α))

namespace DiscrTree

variable {α : Type}

def reprAux [Repr α] : Nat → DiscrTree α → Std.Format
  | 0, _ => Std.Format.text "..."
  | fuel + 1, .node vals star? children =>
    let starFmt := match star? with
      | none => Std.Format.text "none"
      | some s => Std.Format.text "(some " ++ reprAux fuel s ++ Std.Format.text ")"
    let rec reprKids : List (Key × DiscrTree α) → Std.Format
      | [] => Std.Format.nil
      | (k, t) :: rest =>
        Std.Format.text "(" ++ repr k ++ Std.Format.text ", " ++ reprAux fuel t ++
          Std.Format.text ")" ++ (if rest.isEmpty then Std.Format.nil else Std.Format.text ", " ++ reprKids rest)
    Std.Format.text "DiscrTree.node " ++ repr vals ++ Std.Format.text " " ++ starFmt ++
      Std.Format.text " [" ++ reprKids children ++ Std.Format.text "]"

instance [Repr α] : Repr (DiscrTree α) where
  reprPrec t _ := reprAux 16 t

def empty : DiscrTree α := .node #[] none []

instance : Inhabited (DiscrTree α) where
  default := empty

/-- Insert or update key `k` in a sorted child association list. -/
def updateChild (k : Key) (upd : DiscrTree α → DiscrTree α) :
    List (Key × DiscrTree α) → List (Key × DiscrTree α)
  | [] => [(k, upd empty)]
  | (k', t) :: rest =>
    match Key.cmp k k' with
    | .lt => (k, upd empty) :: (k', t) :: rest
    | .eq => (k', upd t) :: rest
    | .gt => (k', t) :: updateChild k upd rest

/-- Look up an exact key `k` in a sorted child association list. -/
def findChild? (k : Key) : List (Key × DiscrTree α) → Option (DiscrTree α)
  | [] => none
  | (k', t) :: rest =>
    match Key.cmp k k' with
    | .lt => none
    | .eq => some t
    | .gt => findChild? k rest

/-- Insert `val` along flattened key path `keys` starting at index `pos` (structural on `rem`). -/
def insertAux (keys : Array Key) (val : α) : Nat → Nat → DiscrTree α → DiscrTree α
  | 0, _, .node vals star? children => .node (vals.push val) star? children
  | rem + 1, pos, .node vals star? children =>
    if pos >= keys.size then
      .node (vals.push val) star? children
    else
      let k := keys.getD pos .star
      match k with
      | .star =>
        let starSub := star?.getD empty
        .node vals (some (insertAux keys val rem (pos + 1) starSub)) children
      | _ =>
        let children' := updateChild k (fun sub => insertAux keys val rem (pos + 1) sub) children
        .node vals star? children'

/-- Insert `(keys, val)` into a `DiscrTree`. -/
def insert (t : DiscrTree α) (keys : Array Key) (val : α) : DiscrTree α :=
  insertAux keys val keys.size 0 t

/-- Advance past `todo` complete subterms in `keys` starting at `pos` (structural on `fuel`). -/
def skipSubtermsAux (keys : Array Key) : Nat → Nat → Nat → Nat
  | 0, pos, _ => pos
  | _, pos, 0 => pos
  | fuel + 1, pos, todo + 1 =>
    if pos >= keys.size then pos
    else
      let k := keys.getD pos .star
      skipSubtermsAux keys fuel (pos + 1) (todo + k.arity)

/-- Advance past one complete subterm in `keys` starting at `pos`. -/
def skipOneSubterm (keys : Array Key) (pos : Nat) : Nat :=
  skipSubtermsAux keys (keys.size - pos + 1) pos 1

/-- Collect all trie nodes reached after skipping `toSkip` complete subterms in the trie
    (used when a query key is `.star` — i.e., a metavariable wildcard matching any subtree!). -/
def skipTrieSubterms : Nat → Nat → List (DiscrTree α × Nat) → List (DiscrTree α) → List (DiscrTree α)
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | fuel + 1, maxOut, (t, need) :: rest, acc =>
    if need == 0 then
      skipTrieSubterms fuel maxOut rest (t :: acc)
    else
      match t with
      | .node _ star? children =>
        let rest1 := match star? with
          | some st => (st, need - 1) :: rest
          | none    => rest
        let rec pushChildren : List (Key × DiscrTree α) → List (DiscrTree α × Nat) → List (DiscrTree α × Nat)
          | [], q => q
          | (k, child) :: cs, q =>
            pushChildren cs ((child, need - 1 + k.arity) :: q)
        let rest2 := pushChildren children rest1
        skipTrieSubterms fuel maxOut rest2 acc

/-- Pure worklist-driven `getUnify` matching `queryKeys` against `DiscrTree α`,
    handling BOTH trie `.star` wildcards and query `.star` (metavariable) wildcards! -/
def getUnifyLoop (queryKeys : Array Key) :
    Nat → List (DiscrTree α × Nat) → Array α → Array α
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, (t, pos) :: stack, acc =>
    match t with
    | .node vals star? children =>
      if pos >= queryKeys.size then
        let acc1 := vals.foldl (fun a v => a.push v) acc
        getUnifyLoop queryKeys fuel stack acc1
      else
        let qk := queryKeys.getD pos .star
        -- 1. Trie `.star` branch matches any single subterm at `pos` in `queryKeys`.
        let stack1 := match star? with
          | some st =>
            let nextPos := skipOneSubterm queryKeys pos
            (st, nextPos) :: stack
          | none => stack
        -- 2. Match `qk` against `children`.
        let stack2 :=
          match qk with
          | .star =>
            -- Query wildcard matches EVERY child edge (skipping `k.arity` subtrees inside each child!).
            let rec pushAll : List (Key × DiscrTree α) → List (DiscrTree α × Nat) → List (DiscrTree α × Nat)
              | [], st => st
              | (k, child) :: cs, st =>
                let afterSub := skipTrieSubterms 256 64 [(child, k.arity)] []
                let st' := afterSub.foldl (fun s node => (node, pos + 1) :: s) st
                pushAll cs st'
            pushAll children stack1
          | _ =>
            match findChild? qk children with
            | some child => (child, pos + 1) :: stack1
            | none       => stack1
        getUnifyLoop queryKeys fuel stack2 acc

/-- Retrieve all values in `t` whose indexed paths unify with `queryKeys`. -/
def getUnify (t : DiscrTree α) (queryKeys : Array Key) (fuel : Nat := 4096) : Array α :=
  getUnifyLoop queryKeys fuel [(t, 0)] #[]

/-- Retrieve all values in `t` whose indexed paths unify with expression `queryExpr`. -/
def getUnifyExpr (t : DiscrTree α) (queryExpr : Ix.Expr)
    (outParams : Array Nat := #[]) (fuel : Nat := 4096) : Array α :=
  t.getUnify (mkPath queryExpr outParams) fuel

end DiscrTree

/-! ## Instance Discrimination Tree with Filtering & Pollack Defense 3 Ordering -/

/-- Indexed typeclass instance descriptor stored inside `InstanceDiscrTree`. -/
structure InstEntry where
  instName   : Ix.Name
  className  : Ix.Name
  priority   : Nat             := 1000
  scope?     : Option Ix.Name  := none
  isLocal    : Bool            := false
  isDefault  : Bool            := false
  synthOrder : Array Nat       := #[]
  keys       : Array Key       := #[]
  deriving Repr, Inhabited

/-- Compute `[...]` (`instImplicit`) binder positions in an instance's telescope for `synthOrder`. -/
def computeInstSynthOrder (instType : Ix.Expr) (fuel : Nat := 128) : Array Nat :=
  let rec go : Nat → Nat → Ix.Expr → List Nat → Array Nat
    | 0, _, _, revAcc => Array.mk revAcc.reverse
    | rem + 1, idx, ty, revAcc =>
      match stripMData ty with
      | .forallE _ _ b bi _ =>
        let revAcc' := if bi == .instImplicit then idx :: revAcc else revAcc
        go rem (idx + 1) b revAcc'
      | _ => Array.mk revAcc.reverse
  go fuel 0 instType []

/-- Runtime filter applied on every `InstanceDiscrTree.getUnifyFiltered` call:
    handles erased instances, scoped instances (active namespaces), and hidden targets. -/
structure InstanceFilter where
  erasedInstances  : NameSet := NameSet.empty
  activeNamespaces : NameSet := NameSet.empty
  hiddenTargets    : NameSet := NameSet.empty
  localInstances   : NameSet := NameSet.empty
  includeDefault   : Bool    := true
  deriving Repr, Inhabited

namespace InstanceFilter

def empty : InstanceFilter := {}

def eraseInstance (f : InstanceFilter) (nm : Ix.Name) : InstanceFilter :=
  { f with erasedInstances := f.erasedInstances.insert nm }

def openNamespace (f : InstanceFilter) (ns : Ix.Name) : InstanceFilter :=
  { f with activeNamespaces := f.activeNamespaces.insert ns }

def hideTarget (f : InstanceFilter) (nm : Ix.Name) : InstanceFilter :=
  { f with hiddenTargets := f.hiddenTargets.insert nm }

def markLocal (f : InstanceFilter) (nm : Ix.Name) : InstanceFilter :=
  { f with localInstances := f.localInstances.insert nm }

/-- Deterministic 64-bit signature of the active namespaces & erased set for cross-decl cache keys. -/
def scopeSignature (f : InstanceFilter) : UInt64 :=
  let h1 := f.activeNamespaces.foldl (fun acc n => mixHash64 acc (hashName64 n)) 0xE1
  let h2 := f.erasedInstances.foldl (fun acc n => mixHash64 acc (hashName64 n)) h1
  mixHash64 h2 (if f.includeDefault then 1 else 0)

end InstanceFilter

/-- Canonical Pollack Defense 3 instance ordering:
    1. `priority` descending (higher priority tried first)
    2. `isDefault` ascending (`false` before `true`: normal instances before default instances)
    3. `isLocal` descending (`true` before `false`: local before imported)
    4. `instName` ascending (structural UTF-8 / `Name.cmpStruct`) -/
def instEntryCanonLt (localSet : NameSet) (a b : InstEntry) : Bool :=
  if a.priority > b.priority then true
  else if a.priority < b.priority then false
  else if !a.isDefault && b.isDefault then true
  else if a.isDefault && !b.isDefault then false
  else
    let aLoc := a.isLocal || localSet.contains a.instName
    let bLoc := b.isLocal || localSet.contains b.instName
    if aLoc && !bLoc then true
    else if !aLoc && bLoc then false
    else Name.cmpStruct a.instName b.instName == .lt

/-- Insertion sort on `List InstEntry` using `instEntryCanonLt` (total, zero `WellFounded.fix`). -/
def sortInstEntriesCanonical (localSet : NameSet) (entries : List InstEntry) : List InstEntry :=
  let rec ins (x : InstEntry) : List InstEntry → List InstEntry
    | [] => [x]
    | y :: ys =>
      if instEntryCanonLt localSet y x then y :: ins x ys else x :: y :: ys
  entries.foldr ins []

/-- Global instance discrimination tree combining fast `DiscrTree` indexing with
    canonical ordering, scoped/erased/hidden filtering, and `IxElabEnv` adapter hooks. -/
structure InstanceDiscrTree where
  tree    : DiscrTree InstEntry := DiscrTree.empty
  entries : List InstEntry      := []
  version : Nat                 := 1
  deriving Repr, Inhabited

namespace InstanceDiscrTree

def empty : InstanceDiscrTree := {}

/-- Insert an `InstEntry` with precomputed `keys` into `InstanceDiscrTree`. -/
def insertEntry (idt : InstanceDiscrTree) (entry : InstEntry) : InstanceDiscrTree :=
  { tree    := idt.tree.insert entry.keys entry
    entries := entry :: idt.entries
    version := idt.version + 1 }

/-- Insert a global instance from its `instName`, `className`, and kernel type `instType`. -/
def insertInstance (idt : InstanceDiscrTree) (instName className : Ix.Name) (instType : Ix.Expr)
    (priority : Nat := 1000) (scope? : Option Ix.Name := none)
    (isLocal : Bool := false) (isDefault : Bool := false)
    (outParams : Array Nat := #[]) : InstanceDiscrTree :=
  let keys := mkInstancePath instType outParams
  let synthOrder := computeInstSynthOrder instType
  let entry : InstEntry := {
    instName, className, priority, scope?, isLocal, isDefault, synthOrder, keys
  }
  idt.insertEntry entry

/-- Build an `InstanceDiscrTree` directly from an existing `IxElabEnv` (clean adapter!). -/
def ofElabEnv (env : IxElabEnv) (classOutParams : NameMap (Array Nat) := NameMap.empty) :
    InstanceDiscrTree :=
  env.instances.reverse.foldl (fun acc ie =>
    match env.find? ie.instName with
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      let outs := (classOutParams.get? ie.className).getD #[]
      acc.insertInstance ie.instName ie.className cnst.type ie.prio none false false outs
    | none => acc) empty

/-- Filter & deduplicate raw `DiscrTree` matches, tracking whether any hidden target was excluded. -/
def filterAndSort (filter : InstanceFilter) (raw : Array InstEntry) : Array InstEntry × Bool :=
  let rec go : List InstEntry → NameSet → List InstEntry → Bool → List InstEntry × Bool
    | [], _, acc, sawHidden => (acc, sawHidden)
    | e :: rest, seen, acc, sawHidden =>
      if filter.hiddenTargets.contains e.instName then
        go rest seen acc true
      else if seen.contains e.instName then
        go rest seen acc sawHidden
      else if filter.erasedInstances.contains e.instName then
        go rest seen acc sawHidden
      else if e.isDefault && !filter.includeDefault then
        go rest seen acc sawHidden
      else
        let scopeOk := match e.scope? with
          | none => true
          | some ns => filter.activeNamespaces.contains ns
        if !scopeOk then
          go rest seen acc sawHidden
        else
          go rest (seen.insert e.instName) (e :: acc) sawHidden
  let (kept, sawHidden) := go raw.toList NameSet.empty [] false
  (Array.mk (sortInstEntriesCanonical filter.localInstances kept), sawHidden)

/-- Query unifying global instances for `goalExpr`, applying erased, scoped, and hidden-target
    filters and sorting in canonical Pollack Defense 3 priority order!
    Returns `(sortedCandidates, sawHiddenTarget)`. -/
def getUnifyFiltered (idt : InstanceDiscrTree) (filter : InstanceFilter)
    (goalExpr : Ix.Expr) (outParams : Array Nat := #[]) (fuel : Nat := 4096) :
    Array InstEntry × Bool :=
  let raw := idt.tree.getUnifyExpr goalExpr outParams fuel
  filterAndSort filter raw

end InstanceDiscrTree

end Ix.Frontend.Elab.Meta

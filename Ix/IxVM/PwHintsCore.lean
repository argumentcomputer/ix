module

public import Ix.Ixon
public import IxCK.Kernel.Expr

public section

/-!
# Core binder-data types and Ixon tree helpers

Lightweight data types (`Node`, `Block`) and pure Ixon tree traversals
(`roots`, `valueTypes`, `memberCount`, `looseBound`, `bounds`, `hasBinder`,
`binderful`, `freeSites`) shared by `Ix.IxVM.PwHints`, `Ix.Compile.BinderData`,
`Ix.Compile.BinderRead`, and `Ix.Compile.KernelAnnotate` without pulling in
`Ix.Claim` or the `IxCK` checking engine.
-/

namespace IxVM.PwHints

/-- The datum of one numbered node. -/
inductive Node where
  /-- a `Lam` or `All` node: `none` is `never`, `some ps` is `ifAllZero ps` -/
  | binder (params : Option (Array Nat))
  /-- a `Share` node: the variant its entry is converted with -/
  | share (variant : Nat)
  /-- a `Lam` or `All` node whose datum is not decided: the kernel's datum
  function could not run there, or something under the binder is undecided.
  Written only in tainting mode (`RecCx.taint`, the compiler's). -/
  | undecided
  deriving BEq, Hashable, Repr, Inhabited

/-- One conversion of one entry: the entry, its variant, and the data of its
numbered nodes by ordinal. -/
structure Block where
  ekind : Nat
  eidx : Nat
  variant : Nat
  nodes : Array Node
  deriving BEq, Repr, Inhabited

/-- The datum of a binder from the kernel's `PropWhen`. -/
def Node.ofPw (pw : Ix.Kernel.PropWhen) : Node :=
  .binder (pw.toList?.map List.toArray)

/-! ## Records and their entries -/

/-- A record's root expressions, in the order IxVM numbers them: a
definition's type and value; an axiom's or quotient's type; a recursor's type
and its rules' right-hand sides; an inductive's type and its constructors'
types; a block's members in order, each contributing its roots, numbered
consecutively. Projection records have none (their block is the record). -/
def roots (c : Ixon.Constant) : Array Ixon.Expr :=
  let ofDefn (d : Ixon.Definition) : Array Ixon.Expr := #[d.typ, d.value]
  let ofRecr (r : Ixon.Recursor) : Array Ixon.Expr := #[r.typ] ++ r.rules.map (·.rhs)
  let ofIndc (i : Ixon.Inductive) : Array Ixon.Expr := #[i.typ] ++ i.ctors.map (·.typ)
  let ofMember : Ixon.MutConst → Array Ixon.Expr
    | .defn d => ofDefn d
    | .indc i => ofIndc i
    | .recr r => ofRecr r
  match c.info with
  | .defn d => ofDefn d
  | .axio a => #[a.typ]
  | .quot q => #[q.typ]
  | .recr r => ofRecr r
  | .muts ms => ms.foldl (init := #[]) fun acc m => acc ++ ofMember m
  | _ => #[]

/-- For each root, the root that is its declared type when it is a definition's
value. -/
def valueTypes (c : Ixon.Constant) : Array (Option Nat) :=
  let none' (n : Nat) : Array (Option Nat) := (List.replicate n none).toArray
  let ofMember (base : Nat) : Ixon.MutConst → Array (Option Nat)
    | .defn _ => #[none, some base]
    | .indc i => none' (1 + i.ctors.size)
    | .recr r => none' (1 + r.rules.size)
  match c.info with
  | .defn _ => #[none, some 0]
  | .axio _ | .quot _ => #[none]
  | .recr r => none' (1 + r.rules.size)
  | .muts ms => ms.foldl (init := #[]) fun acc m => acc ++ ofMember acc.size m
  | _ => #[]

/-- The number of members `Rec` may name. -/
def memberCount (c : Ixon.Constant) : Nat :=
  match c.info with
  | .muts ms => ms.size
  | _ => 1

/-- One more than the largest loose variable of `e`, under the bounds
`shared` of the sharing entries before it. -/
def looseBound (shared : Array Nat) : Ixon.Expr → Nat
  | .var i => i.toNat + 1
  | .app f a => max (looseBound shared f) (looseBound shared a)
  | .lam t b => max (looseBound shared t) (looseBound shared b - 1)
  | .all t b => max (looseBound shared t) (looseBound shared b - 1)
  | .letE _ _ t v b =>
    max (max (looseBound shared t) (looseBound shared v)) (looseBound shared b - 1)
  | .prj _ _ v => looseBound shared v
  | .share n => shared[n.toNat]?.getD 0
  | _ => 0

/-- Each sharing entry's loose bound, entry by entry. -/
def bounds (sharing : Array Ixon.Expr) : Array Nat :=
  sharing.foldl (fun out e => out.push (looseBound out e)) #[]

/-- Whether `e` has a binder, through the sharing entries before it (`shared`). -/
def hasBinder (shared : Array Bool) : Ixon.Expr → Bool
  | .lam .. | .all .. => true
  | .app f a => hasBinder shared f || hasBinder shared a
  | .letE _ _ t v b => hasBinder shared t || hasBinder shared v || hasBinder shared b
  | .prj _ _ v => hasBinder shared v
  | .share n => shared[n.toNat]?.getD false
  | _ => false

/-- Whether each sharing entry has a binder. -/
def binderful (sharing : Array Ixon.Expr) : Array Bool :=
  sharing.foldl (fun out e => out.push (hasBinder out e)) #[]

/-- The share sites of a tree (its own numbered nodes) whose entry has no binder. -/
def freeSites (full : Array Bool) : Ixon.Expr → Nat
  | .lam t b => freeSites full t + freeSites full b
  | .all t b => freeSites full t + freeSites full b
  | .app f a => freeSites full f + freeSites full a
  | .letE _ _ t v b => freeSites full t + freeSites full v + freeSites full b
  | .prj _ _ v => freeSites full v
  | .share n => if full[n.toNat]?.getD false then 0 else 1
  | _ => 0

end IxVM.PwHints

end
